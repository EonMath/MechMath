"""Utilities for interacting with a Lean 4 server and verifying Lean code.

This module provides a small wrapper class around a `Lean4Client` along with
helpers to extract code blocks and run verification (sync and concurrent).
"""

from __future__ import annotations

import asyncio
import time
from collections.abc import Callable
from typing import Any, overload

from loguru import logger

from mechmath.lean import Lean4Client, verify
from mechmath.models import CandidateFrame, LeanCode, ProofFrame
from mechmath.observability import llm_log


class LeanWorker:
    """Wrapper around a `Lean4Client` providing verification helpers.

    The `LeanWorker` stores a Lean client and a `lean_config` dictionary which
    controls markers for extracting code blocks and verification options such
    as whether `sorry` is accepted, the infotree type, and concurrency.
    """

    def __init__(
        self,
        client: Lean4Client | None,
        base_url: str,
        lean_api_key: str | None = None,
        start_marker: str = "```lean4",
        end_marker: str = "```",
        weave_log: bool = False,
        infotree_type: str | None = None,
        max_workers: int = 8,
        cache_search: bool = False,
    ) -> None:
        """Initialize the wrapper.

        Args:
            client: Optional pre-built Lean client.
            base_url: Lean server URL used when `client` is not supplied.
            lean_api_key: Optional API key for the Lean server.
            start_marker: Start fence for Lean code blocks.
            end_marker: End fence for Lean code blocks.
            weave_log: Whether to wrap calls in Weave operations.
            infotree_type: Optional infotree type forwarded to verification.
            max_workers: Maximum verification worker count.
            cache_search: Whether to cache Lean search results.
        """  # noqa: E501
        if client is not None:
            self.client = client
        else:
            assert base_url is not None, (
                "Lean4Client URL must be provided in lean_config if client is None"
            )
            self.client = Lean4Client(
                url=base_url, api_key=lean_api_key
            )  # default local URL

        self.start_marker = start_marker
        self.end_marker = end_marker
        self.weave_log = weave_log
        self.infotree_type = infotree_type
        self.max_workers = max_workers
        if cache_search:
            self.search_cache: dict[str, str] | None = {}
        else:
            self.search_cache = None  # Cache for search results

    async def _async_run(self, fn: Callable, *args, **kwargs):
        if asyncio.iscoroutinefunction(fn):
            return await fn(*args, **kwargs)
        # fallback: run blocking function in thread pool
        loop = asyncio.get_running_loop()
        return await loop.run_in_executor(None, lambda: fn(*args, **kwargs))

    def _verify_internal(
        self, query: str, accept_sorry: bool = False, weave_info: str = ""
    ) -> tuple[bool, dict[Any, Any]]:
        """Synchronous verification of a Lean code string.

        Args:
            query: The Lean code to verify.
            accept_sorry: Whether to accept `sorry` in the proof.
            weave_info: Optional Weave operation name.

        Returns:
                Tuple[bool, dict[Any, Any]]: A tuple where the first element is True if the code verifies successfully, False otherwise, and the second element contains additional verification information.
        """  # noqa: E501
        assert self.client is not None, "Lean4Client is not initialized"
        if not self.weave_log:
            verified = verify(
                query,
                self.client,
                accept_sorry=accept_sorry,
                infotree_type=self.infotree_type,
            )
            llm_log(f"Lean code verified result: {verified}")
            return verified
        else:
            import weave

            @weave.op(name=weave_info)
            def _verify_internal_weave(messages, model_name="lean_server"):
                query = messages[0]
                accept_sorry = messages[1]
                verified = verify(
                    query,
                    self.client,
                    accept_sorry=accept_sorry,
                    infotree_type=self.infotree_type,
                )
                verified[1]["state"] = verified[0]
                return verified[1]

            messages = [query, accept_sorry]
            response = _verify_internal_weave(messages, "lean_server")
            state = response.pop("state")
            return state, response

    @overload
    async def verify_async(
        self, pf: LeanCode, accept_sorry: bool = False, weave_info: str = ""
    ) -> tuple[bool, dict[Any, Any]]: ...

    @overload
    async def verify_async(
        self, pf: CandidateFrame, accept_sorry: bool = False, weave_info: str = ""
    ) -> CandidateFrame: ...

    @overload
    async def verify_async(
        self, pf: ProofFrame, accept_sorry: bool = False, weave_info: str = ""
    ) -> ProofFrame: ...

    async def verify_async(self, pf, accept_sorry: bool = False, weave_info: str = ""):
        """Verify a LeanCode, CandidateFrame, or ProofFrame asynchronously."""
        if isinstance(pf, LeanCode):
            if not pf.check_empty():
                weave_info = (
                    "Generic LeanCode verification"
                    if len(weave_info) == 0
                    else weave_info
                )
                verified = await self._async_run(
                    self._verify_internal,
                    pf.code,
                    accept_sorry=accept_sorry,
                    weave_info=weave_info,
                )
                return verified
            else:
                return False, {}

        elif isinstance(pf, ProofFrame) or isinstance(pf, CandidateFrame):
            pf.extra_info["lean"] = ""
            weave_info = f"Lean: {pf._uid()}" if len(weave_info) == 0 else weave_info
            if not pf.proof.check_empty():
                verified = await self._async_run(
                    self._verify_internal,
                    pf.proof.code,
                    accept_sorry=accept_sorry,
                    weave_info=weave_info,
                )
                pf.extra_info["lean"] = verified
                if verified[0]:
                    await pf.success()
                    logger.info("Lean check: Lean verification succeeded.")
                else:
                    if isinstance(pf, CandidateFrame):
                        await pf.update_error_messages_async(verified[1])
                    logger.info("Lean check: Lean verification failed.")
            else:
                logger.info("Lean check: no Lean code block found.")
                if isinstance(pf, CandidateFrame):
                    await pf.update_error_messages_async({})

            return pf

    def _sorrifier_internal(
        self,
        pf: ProofFrame,
        n_retries: int | None = None,
    ) -> tuple[LeanCode, dict[Any, Any], bool]:
        from mechmath.lean import sorrifier

        if pf.proof is None:
            logger.error("ProofFrame.proof is None")
            return LeanCode(code=""), {}, False

        try:
            if not self.weave_log:
                processed_code, error_info, is_fixed = sorrifier(
                    pf.proof.code,
                    self.client,
                    n_retries=n_retries,
                )
            else:
                stime = time.time()

                import weave

                @weave.op(name=f"Sorrifier {pf._uid()}")
                def _sorrifier_weave(messages, model_name="sorrifier") -> dict:
                    code = messages[0]
                    n_retries = messages[1]
                    processed_code, error_info, is_fixed = sorrifier(
                        code,
                        self.client,
                        n_retries=n_retries,
                    )
                    return {
                        "response": {
                            "code": processed_code,
                            "messages": error_info,
                            "time": time.time() - stime,
                        },
                        "state": is_fixed,
                    }

                messages = [pf.proof.code, n_retries]
                response = _sorrifier_weave(messages, "sorrifier")
                processed_code = response["response"]["code"]
                error_info = response["response"]["messages"]
                is_fixed = response["state"]
        except Exception as e:
            logger.exception(f"Sorrifier crashed: {e}", exc_info=e)
            return (
                LeanCode(code="", header=pf.proof.header),
                {"error": f"sorrifier exception: {e}"},
                False,
            )
        if "response" not in error_info:
            if "error" in error_info:
                logger.warning("Sorrifier returned errors: " + str(error_info["error"]))
                is_fixed = False
        processed_lean_code = LeanCode(code=processed_code, header=pf.proof.header)
        try:
            from mechmath.observability import RunRecorder

            rec = RunRecorder.instance()
            if rec is not None:
                rec.record_lean(
                    op="sorrifier",
                    code=pf.proof.code,
                    response={
                        "is_fixed": is_fixed,
                        "processed_code": processed_code,
                        "error_info": error_info.get("error"),
                    },
                    meta={"n_retries": n_retries},
                )
        except Exception as rec_e:
            logger.debug(f"RunRecorder.record_lean skipped: {rec_e}")
        return processed_lean_code, error_info, is_fixed

    async def sorrifier(
        self,
        pf: ProofFrame,
        n_retries: int | None = None,
    ) -> tuple[LeanCode, dict[Any, Any], bool]:
        """Run the sorrifier asynchronously for a proof frame."""
        return await self._async_run(
            self._sorrifier_internal,
            pf=pf,
            n_retries=n_retries,
        )

    # -------------------- Lean search utilities -------------------- #
    def _search_internal(
        self,
        query: str,
        num_results: int = 5,
        use_leandex: bool = True,
        use_loogle: bool = True,
        weave_info: str = "Generic search",
    ) -> str:
        if num_results <= 0:
            return "Disable Lean search."

        stime = time.time()
        from mechmath.lean import get_search_result

        if not self.weave_log:
            llm_log(f"{weave_info}: Searching for {query}...")
            search_result = get_search_result(
                query,
                num_results=num_results,
                use_leandex=use_leandex,
                use_loogle=use_loogle,
            )
            llm_log(f"{weave_info}: {search_result}")
            try:
                from mechmath.observability import RunRecorder

                rec = RunRecorder.instance()
                if rec is not None:
                    rec.record_lean(
                        op="search",
                        code=query,
                        response={"snippet": (search_result or "")[:500]},
                        meta={
                            "num_results": num_results,
                            "use_leandex": use_leandex,
                            "use_loogle": use_loogle,
                        },
                    )
            except Exception as rec_e:
                logger.debug(f"RunRecorder.record_lean skipped: {rec_e}")
            return search_result
        else:
            import weave

            @weave.op(name=weave_info)
            def _search_internal_weave(messages, model_name="Search") -> dict:
                query = messages[0]
                num_results = messages[1]
                use_leandex = messages[2]
                use_loogle = messages[3]
                search_result = get_search_result(
                    query,
                    num_results=num_results,
                    use_leandex=use_leandex,
                    use_loogle=use_loogle,
                )
                return {
                    "state": True,
                    "response": {"code": search_result, "time": time.time() - stime},
                }

            search_result = _search_internal_weave(
                [query, num_results, use_leandex, use_loogle], model_name="Search"
            )
            return search_result["response"]["code"]

    def _search_for_error(
        self, error_message: dict, num_results: int = 3, weave_info: str = ""
    ) -> str:
        if "response" in error_message.keys():
            search_query: list[str] = []
            for feedback in error_message["response"]["messages"]:
                if feedback["severity"] == "error":
                    error_tokens = feedback["data"].split()
                    if "Unknown" in error_tokens and "identifier" in error_tokens:
                        identifier = error_tokens[error_tokens.index("identifier") + 1]
                        if identifier.startswith("`") and identifier.endswith("`"):
                            identifier = identifier.replace("`", "")
                            if identifier not in search_query:
                                search_query.append(identifier)
        else:
            logger.warning("No response found in error message for Lean search.")
            return ""

        if len(search_query) > 0:
            search_result = "### Search results: \nAccording to the error message, here are some lemmas, theorems, or definitions from Mathlib that may be useful for fixing the error. You can use them if needed: \n"  # noqa: E501
            for query in search_query:
                if self.search_cache is not None and query in self.search_cache:
                    logger.info(f"Lean search cache hit for query: {query}")
                    search_result += (
                        f"Possible statement to fix {query}:\n"
                        + self.search_cache[query]
                        + "\n"
                    )
                    continue
                try:
                    for i in range(10):
                        tmp_result = self._search_internal(
                            query=query,
                            num_results=num_results,
                            use_leandex=True,
                            use_loogle=True,
                            weave_info=weave_info,
                        )
                        if len(tmp_result) > 0:
                            search_result += (
                                f"Possible statement to fix {query}:\n"
                                + tmp_result
                                + "\n"
                            )
                            logger.info(f"Lean search completed for query: {query}")
                            if self.search_cache is not None:
                                self.search_cache[query] = tmp_result
                            break
                        if i == 9:
                            logger.warning(
                                f"Lean search returned empty result for query: {query}"
                            )
                            search_result = ""
                except Exception as e:
                    logger.error(f"Lean search error: {e}")
                    return ""
        else:
            search_result = ""

        return search_result

    def _search_for_theorem(
        self, pf: ProofFrame, num_results: int = 5, weave_info: str = ""
    ) -> str:
        search_result = ""
        try:
            for i in range(10):
                tmp_result = self._search_internal(
                    query=pf.fs.code_no_header,
                    num_results=num_results,
                    use_leandex=True,
                    use_loogle=False,
                    weave_info=weave_info,
                )
                if len(tmp_result) > 0:
                    search_result = tmp_result
                    logger.info(f"Lean search completed for theorem: {pf._uid()}")
                    break
                if i == 9:
                    logger.warning(
                        f"Lean search returned empty result for query: {pf._uid()}"
                    )
                    search_result = ""
        except Exception as e:
            logger.error(f"Lean search error: {e}")
            return ""

        return search_result

    async def search(
        self,
        pf: ProofFrame | None = None,
        error_message: dict | None = None,
        num_results: int = 5,
        weave_info: str = "",
    ) -> str:
        """Search Mathlib for a theorem statement or Lean error identifier."""
        if error_message is not None:
            logger.info("Search for error...")
            return await self._async_run(
                self._search_for_error,
                error_message=error_message,
                num_results=3,
                weave_info=weave_info,
            )
        elif pf is not None:
            logger.info(f"Search for theorem {pf._uid()}...")
            return await self._async_run(
                self._search_for_theorem,
                pf=pf,
                num_results=num_results,
                weave_info=weave_info,
            )
        else:
            logger.warning("No error message or ProofFrame provided for Lean search.")
            return ""

    def check_similarity_with_statement(self, lc: LeanCode, statement: str) -> bool:
        """Check if the Lean code is similar to the given statement.

        Args:
                lc: The LeanCode object containing the code to check.
                statement: The statement string to compare against.

        Returns:
                bool: True if the code is similar to the statement, False otherwise.
        """
        extracted = lc.code_no_header
        extracted_list = (
            extracted.replace("\ntheorem", "\n\ntheorem")
            .replace("\nlemma", "\n\nlemma")
            .replace("\ndef", "\n\ndef")
            .replace("\ninstance", "\n\ninstance")
            .replace("\nabbrev", "\n\nabbrev")
            .replace("\nnoncomputable", "\n\nnoncomputable")
            .split("\n")
        )

        process_list = []
        for fs in extracted_list:
            if fs.startswith(("import", "set_option", "open")):
                pass
            elif fs.startswith("theorem") or fs.startswith("lemma"):
                # TODO: further process the statement to remove proof part
                pass
            else:
                fs = fs.replace("sorry", "").strip()
                process_list.append(fs)

        if all(
            extr.replace(" ", "").replace("\n", "")
            in statement.replace(" ", "").replace("\n", "")
            for extr in process_list
        ):
            return True
        else:
            return False
