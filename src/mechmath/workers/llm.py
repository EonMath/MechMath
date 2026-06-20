"""Base OpenAI-compatible LLM worker with retry and concurrency control."""

from __future__ import annotations

import asyncio
import json
import os
import random

from loguru import logger
from openai import APITimeoutError, AsyncOpenAI, BadRequestError, OpenAI

from mechmath.observability import llm_log


class LLMWorker:
    """Remote model client wrapper.

    This class wraps a remote OpenAI-compatible client (synchronous or asynchronous)
    and exposes convenience methods used by the prover pipeline:
      - `get_response` / `get_response_async`: raw chat completion calls
      - `process_informal_proof`: generate an informal proof from a formal statement
      - `generate_proof_planning`: generate a proof plan from an informal proof
      - `assess_proof`: assess/score a planned proof and return pass/fail plus details

    The class prefers an explicit `api_key` but will fall back to the
    `OPENAI_API_KEY` environment variable.
    """

    def __init__(
        self,
        base_url: str | None = "",
        api_key: str | None = None,
        model_name: str = "",
        async_mode: bool = False,
        seed: int | None = None,
        timeout: int | None = 6000,
        sample_args: dict = {},
        max_retry: int = 3,
        max_request: int = 10,
        weave_log: bool = False,
        api_key_env: str | None = None,
        worker_role: str = "llm",
    ) -> None:
        """Initialize the client wrapper.

        Args:
            base_url: Remote API base URL.
            api_key: API key for the remote endpoint.
            model_name: Model identifier used for chat completions.
            async_mode: If True, use the asynchronous client.
            seed: Optional sampling seed.
            timeout: Request timeout in seconds.
            sample_args: Extra chat completion sampling parameters.
            max_retry: Number of retries per request.
            max_request: Maximum concurrent async requests.
            weave_log: Whether to wrap calls in Weave operations.
        """
        self.base_url = base_url
        self.model_name = model_name
        self.api_key = api_key
        self.seed = seed
        self.timeout = timeout
        self.sample_args = sample_args
        self.max_retry = max_retry
        self.weave_log = weave_log
        self.max_request = max_request
        self.worker_role = worker_role

        if api_key is None:
            env_name = api_key_env or "OPENAI_API_KEY"
            self.api_key = os.getenv(env_name, None)
            assert self.api_key is not None, (
                f"API key must be provided or set in env var {env_name}"
            )

        # Choose sync or async client based on async_mode flag
        if async_mode:
            self.client = AsyncOpenAI(
                api_key=self.api_key, base_url=self.base_url, timeout=self.timeout
            )
            self.async_mode = True
        else:
            self.client = OpenAI(
                api_key=self.api_key, base_url=self.base_url, timeout=self.timeout
            )
            self.async_mode = False

    def __str__(self) -> str:
        """Return a short, human-readable representation of this wrapper."""
        return f"{self.model_name}"

    def _lazy_init_semaphore(self):
        if not hasattr(self, "_sem"):
            self._sem = asyncio.Semaphore(self.max_request)

    async def get_response_async(
        self,
        messages: str | list[dict],
        weave_info: str = "",
        category: str = "unknown",
    ) -> str | None:
        """Asynchronous helper to call the chat completion endpoint.

        Mirrors `get_response` but intended for use with an AsyncOpenAI client.
        """
        if not self.async_mode or not isinstance(self.client, AsyncOpenAI):
            raise RuntimeError("Client was initialized in sync mode; use get_response")

        if isinstance(messages, str):
            messages = [
                {"role": "user", "content": messages},
            ]

        self._lazy_init_semaphore()
        try:
            await self._sem.acquire()
            await asyncio.sleep(
                random.uniform(0, 1.0)
            )  # slight random delay to avoid bursts
            for i in range(self.max_retry):  # Retry up to 3 times
                try:
                    sample_args_filtered = {
                        k: v
                        for k, v in (self.sample_args or {}).items()
                        if v is not None
                    }
                    if not self.weave_log:
                        response = await self.client.chat.completions.create(
                            model=self.model_name,
                            messages=messages,  # type: ignore
                            stream=False,
                            **sample_args_filtered,
                        )
                    else:
                        import weave

                        @weave.op(name=weave_info)
                        async def _get_response_async_weave(
                            messages: list[dict], model_name: str
                        ):
                            sample_args_filtered = {
                                k: v
                                for k, v in (self.sample_args or {}).items()
                                if v is not None
                            }
                            response = await self.client.chat.completions.create(
                                model=model_name,
                                messages=messages,  # type: ignore
                                stream=False,
                                **sample_args_filtered,
                            )
                            return response

                        response = await _get_response_async_weave(
                            messages, self.model_name
                        )
                except asyncio.CancelledError:
                    logger.info("LLM request was cancelled.")
                    raise
                except APITimeoutError:
                    logger.error(
                        f"LLM request timed out; left {self.max_retry - i - 1} retries."
                    )
                    continue
                except BadRequestError as e:
                    logger.error(
                        f"Prover request bad request error: {e}; left {self.max_retry - i - 1} retries."  # noqa: E501
                    )
                    continue
                except json.decoder.JSONDecodeError:
                    logger.error(
                        f"LLM request returned invalid JSON; left {self.max_retry - i - 1} retries."  # noqa: E501
                    )
                    continue
                except Exception as e:
                    logger.error(
                        f"LLM request failed with exception: {e}; left {self.max_retry - i - 1} retries."  # noqa: E501
                    )
                    logger.exception("", exc_info=e)
                    continue

                if response is not None and response.choices is not None:
                    if not self.weave_log:
                        llm_log(
                            f"{weave_info} raw output:\n{response.choices[0].message.content}"  # noqa: E501
                        )
                    content = response.choices[0].message.content
                    try:
                        from mechmath.observability import RunRecorder

                        rec = RunRecorder.instance()
                        if rec is not None:
                            usage_dict: dict = {}
                            usage_obj = getattr(response, "usage", None)
                            if usage_obj is not None:
                                try:
                                    usage_dict = usage_obj.model_dump()  # type: ignore[attr-defined]
                                except Exception:
                                    try:
                                        usage_dict = dict(usage_obj)  # type: ignore[arg-type]
                                    except Exception:
                                        usage_dict = {
                                            "prompt_tokens": getattr(usage_obj, "prompt_tokens", 0),
                                            "completion_tokens": getattr(usage_obj, "completion_tokens", 0),
                                            "total_tokens": getattr(usage_obj, "total_tokens", 0),
                                        }
                            rec.record_llm(
                                worker=self.worker_role,
                                category=category,
                                model=self.model_name,
                                request_messages=messages,
                                response_text=content,
                                usage=usage_dict,
                                weave_info=weave_info,
                            )
                    except Exception as rec_e:  # never let recording break the call
                        logger.debug(f"RunRecorder.record_llm skipped: {rec_e}")
                    return content
                logger.warning(
                    f"LLM request returned none; left {self.max_retry - i - 1} retries."
                )

            logger.error(f"LLM request failed after {self.max_retry} retries.")
            return None
        except asyncio.CancelledError:
            logger.info("LLM request was cancelled.")
            raise
        finally:
            self._sem.release()
