"""Fast prover worker backed by an OpenAI-compatible completion API."""

from __future__ import annotations

import asyncio
from typing import overload

from loguru import logger
from openai import AsyncOpenAI, OpenAI

from mechmath.lean import extract_code_block
from mechmath.models import CandidateFrame, ProofFrame
from mechmath.observability import llm_log
from mechmath.prompt import FAST_PROVE_PROMPT, SYSTEM_PROVER_PROMPT


class ProverWorker:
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
        api_key: str | None = "Empty",
        model_name: str = "",
        async_mode: bool = False,
        seed: int | None = None,
        timeout: int | None = 3000,
        sample_args: dict = {},
        weave_log: bool = False,
    ) -> None:
        """Initialize the client wrapper.

        Args:
            base_url: Remote API base URL.
            api_key: vllm model does not require API key, can be empty.
            model_name: Model identifier used for chat completions.
            async_mode: If True, use the asynchronous client.
            seed: Optional sampling seed.
            timeout: Request timeout in seconds.
            sample_args: Extra chat completion sampling parameters.
            weave_log: Whether to wrap calls in Weave operations.
        """
        self.base_url = base_url
        self.model_name = model_name
        self.api_key = api_key
        self.seed = seed
        self.timeout = timeout
        self.sample_args = sample_args
        self.weave_log = weave_log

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
        return f"Remote Model: {self.model_name}"

    def get_response(self, messages: str | list[dict]) -> str | None:
        """Synchronous helper to call the chat completion endpoint.

        Args:
            messages: Chat messages or a raw user prompt.

        Returns:
            The assistant's textual response, or None on unexpected result.
        """
        if self.async_mode or not isinstance(self.client, OpenAI):
            raise RuntimeError(
                "Client was initialized in async mode; use get_response_async"
            )

        temperature = self.sample_args.get("temperature", 1)
        max_tokens = self.sample_args.get("max_tokens", 10240)
        if isinstance(messages, str):
            messages = [
                {"role": "system", "content": SYSTEM_PROVER_PROMPT},
                {"role": "user", "content": messages},
            ]

        try:
            response = self.client.chat.completions.create(
                model=self.model_name,
                messages=messages,  # type: ignore
                stream=False,
                temperature=temperature,
                max_tokens=max_tokens,
                seed=self.seed,
            )
            return response.choices[0].message.content

        except Exception as e:
            logger.exception(f"Error during synchronous get_response: {e}", exc_info=e)
            return None

    async def get_response_async(
        self, messages: str | list[dict], model_name: str, weave_info: str = ""
    ) -> str | None:
        """Asynchronous helper to call the chat completion endpoint.

        Mirrors `get_response` but intended for use with an AsyncOpenAI client.
        """
        if not self.async_mode or not isinstance(self.client, AsyncOpenAI):
            raise RuntimeError("Client was initialized in sync mode; use get_response")

        if isinstance(messages, str):
            messages = [{"role": "user", "content": messages}]

        try:
            if not self.weave_log:
                response = await self.client.chat.completions.create(
                    model=model_name,
                    messages=messages,  # type: ignore
                    stream=False,
                    **self.sample_args,
                )
            else:
                import weave

                @weave.op(name=weave_info)
                async def _get_response_async_weave(
                    messages: list[dict], model_name: str
                ):
                    response = await self.client.chat.completions.create(
                        model=model_name,
                        messages=messages,  # type: ignore
                        stream=False,
                        **self.sample_args,
                    )
                    return response

                response = await _get_response_async_weave(messages, model_name)
        except asyncio.CancelledError:
            logger.info("LLM request was cancelled.")
            raise

        if not self.weave_log:
            llm_log(f"{weave_info} raw output:\n{response.choices[0].message.content}")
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
                        usage_dict = {
                            "prompt_tokens": getattr(usage_obj, "prompt_tokens", 0),
                            "completion_tokens": getattr(usage_obj, "completion_tokens", 0),
                            "total_tokens": getattr(usage_obj, "total_tokens", 0),
                        }
                rec.record_llm(
                    worker="prover",
                    category="fast_prove_native",
                    model=model_name,
                    request_messages=messages,
                    response_text=content,
                    usage=usage_dict,
                    weave_info=weave_info,
                )
        except Exception as rec_e:
            logger.debug(f"RunRecorder.record_llm skipped: {rec_e}")
        return content

    @overload
    async def generate_proof_async(
        self, pf: CandidateFrame, weave_info: str = ""
    ) -> CandidateFrame: ...
    @overload
    async def generate_proof_async(
        self, pf: ProofFrame, weave_info: str = ""
    ) -> ProofFrame: ...

    async def generate_proof_async(
        self, pf: ProofFrame | CandidateFrame, weave_info: str = ""
    ) -> ProofFrame | CandidateFrame:
        """Asynchronous version of `generate_proof`."""
        messages = [
            {"role": "system", "content": SYSTEM_PROVER_PROMPT},
            {"role": "user", "content": FAST_PROVE_PROMPT.format(pf.fs.code)},
        ]
        raw_proof = await self.get_response_async(
            messages=messages, model_name=self.model_name, weave_info=weave_info
        )
        if raw_proof is None:
            logger.warning("Prover returned no proof.")
            await pf.update_proof_async("", success=False)
        else:
            extracted_proof = extract_code_block(
                text_block=raw_proof,
                formal_statement=pf.fs.code,
                language="lean4",
            )
            if extracted_proof is not None:
                await pf.update_proof_async(extracted_proof, success=False)
            else:
                await pf.update_proof_async("", success=False)
        return pf

    async def error_fix_async(self, pf: CandidateFrame) -> CandidateFrame:
        """Return the candidate unchanged; fast prover error fixing is disabled."""
        return pf
