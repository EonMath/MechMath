"""LLM worker for formal proof generation and multi-turn repair."""

from __future__ import annotations

from typing import overload

from loguru import logger

from mechmath.lean import extract_code_block, extract_error
from mechmath.models import CandidateFrame, MessageContext, ProofFrame
from mechmath.prompt import (
    FORMAL_FIX_PROMPT,
    FORMAL_PROVE_FIX_SYSTEM_PROMPT,
    FORMAL_PROVE_PROMPT,
    LLM_FAST_FIX_PROMPT,
    LLM_FAST_PROVE_PROMPT,
)
from mechmath.workers.llm import LLMWorker


class ProverLLMWorker(LLMWorker):
    """Remote model client wrapper specialized for reasoning tasks."""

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
    ) -> None:
        """Create a formal-proving LLM worker."""
        super().__init__(
            base_url=base_url,
            api_key=api_key,
            model_name=model_name,
            async_mode=async_mode,
            seed=seed,
            timeout=timeout,
            sample_args=sample_args,
            max_retry=max_retry,
            max_request=max_request,
            weave_log=weave_log,
            api_key_env=api_key_env,
            worker_role="prover_llm",
        )

    # ------------------ Fast prove step ------------------ #
    @overload
    async def generate_proof_async(
        self, pf: CandidateFrame, search_results: str, weave_info: str = ""
    ) -> CandidateFrame: ...
    @overload
    async def generate_proof_async(
        self, pf: ProofFrame, search_results: str, weave_info: str = ""
    ) -> ProofFrame: ...

    async def generate_proof_async(
        self, pf: ProofFrame | CandidateFrame, search_results: str, weave_info: str = ""
    ) -> ProofFrame | CandidateFrame:
        """Run the prompt to easily generate proof attempt with general model.

        Returns proof attempt.
        """
        proof_attempt_msg = LLM_FAST_PROVE_PROMPT.format(
            formal_statement=pf.fs.code, search_results=search_results
        )
        proof_choices = await self.get_response_async(
            messages=proof_attempt_msg, weave_info=weave_info, category="fast_prove"
        )
        proof_resp = (proof_choices if proof_choices else None) or ""

        if proof_resp is None:
            logger.warning("LLM returned no proof.")
            await pf.update_proof_async("", success=False)
        else:
            extracted_proof = extract_code_block(
                text_block=proof_resp, formal_statement=pf.fs.code, language="lean4"
            )
            if extracted_proof is not None:
                await pf.update_proof_async(extracted_proof, success=False)
            else:
                await pf.update_proof_async("", success=False)
        return pf

    async def error_fix_async(
        self, pf: CandidateFrame, search_results: str
    ) -> CandidateFrame:
        """Try to repair a candidate proof using Lean feedback and search results."""
        if len(pf.error_message) == 0:
            logger.warning("Error fix: no error message found.")
            return pf

        error_str = extract_error(
            code=pf.proof.code_no_header,
            header=pf.proof.header,
            feedbacks=pf.error_message,
        )
        error_fix_content = LLM_FAST_FIX_PROMPT.format(
            formal_code=pf.proof.code,
            error_message=error_str,
            search_results=search_results,
        )

        proof_choices = await self.get_response_async(
            messages=error_fix_content,
            weave_info=f"{pf._uid()} error fix",
            category="fast_prove_fix",
        )
        raw_proof = (proof_choices if proof_choices else None) or ""
        if raw_proof is None:
            logger.warning("Error fix: LLM returned no proof.")
            await pf.update_proof_async("", success=False)
        else:
            extracted_proof = extract_code_block(
                text_block=raw_proof, formal_statement=pf.fs.code, language="lean4"
            )
            if extracted_proof is not None:
                await pf.update_proof_async(extracted_proof, success=False)
            else:
                await pf.update_proof_async("", success=False)
        return pf

    # ------------------ Formal prove fix ------------------ #
    # FIXME: Modified here.
    async def generate_proof_multi_turn_async(
        self,
        pf: ProofFrame,
        informal_solution: str,
        search_results: str,
        weave_info: str = "",
        test=False,
    ) -> tuple[ProofFrame, MessageContext | None]:
        """Generate an initial formal proof and return its message context."""
        proof_attempt_msg = FORMAL_PROVE_PROMPT.format(
            formal_statement=pf.fs.code,
            informal_solution=informal_solution,
            # search_results=search_results
        )
        # message_context.add_user_message(proof_attempt_msg)
        # if test:

        # else:
        proof_choices = await self.get_response_async(
            # messages=message_context.get_messages(),
            messages=proof_attempt_msg,
            weave_info=weave_info,
            category="formal_prove",
        )
        proof_resp = (proof_choices if proof_choices else None) or ""

        if proof_resp is None:
            logger.warning("LLM returned no proof.")
            await pf.update_proof_async("", success=False)
            return pf, None
        else:
            extracted_proof = extract_code_block(
                text_block=proof_resp, formal_statement=pf.fs.code, language="lean4"
            )
            # if test:
            # 	extracted_proof = proof_resp
            if extracted_proof is not None:
                await pf.update_proof_async(extracted_proof, success=False)
                message_context = MessageContext(
                    system_message=FORMAL_PROVE_FIX_SYSTEM_PROMPT
                )
                message_context.add_user_message(proof_attempt_msg)
                message_context.add_assistant_message(proof_resp)
                return pf, message_context
                # return pf, None
            else:
                await pf.update_proof_async("", success=False)
                return pf, None

    async def error_fix_multi_turn_async(
        self,
        pf: ProofFrame,
        message_context: MessageContext,
        llm_comments: str,
        search_results: str,
        logic_error_str: str,
        weave_info: str = "",
    ) -> tuple[ProofFrame, MessageContext | None]:
        """Repair a formal proof while preserving multi-turn message context."""
        if message_context.check_last_message_role() == "assistant":
            try:
                error_message = pf.extra_info["lean"][1]
            except (KeyError, IndexError, TypeError):
                error_message = ""

            if not isinstance(error_message, dict) or len(error_message) == 0:
                logger.error("Error fix: no error message found.")
                return pf, None

            error_str = extract_error(
                code=pf.proof.code_no_header,
                header=pf.proof.header,
                feedbacks=error_message,
            )

            if logic_error_str is not None:
                error_str = logic_error_str + error_str

            error_fix_content = FORMAL_FIX_PROMPT.format(
                error_message=error_str,
                llm_comments=llm_comments,
                search_results=search_results,
            )
            message_context.add_user_message(error_fix_content)
        else:
            logger.info("Error fix retry: using existing messages.")

        proof_choices = await self.get_response_async(
            messages=message_context.get_messages(),
            weave_info=weave_info,
            category="formal_prove_fix",
        )
        raw_proof = (proof_choices if proof_choices else None) or ""

        if raw_proof is None:
            logger.warning("Error fix: LLM returned no proof.")
            return pf, message_context
        else:
            extracted_proof = extract_code_block(
                text_block=raw_proof, formal_statement=pf.fs.code, language="lean4"
            )
            if extracted_proof is not None:
                await pf.update_proof_async(extracted_proof, success=False)
                message_context.add_assistant_message(raw_proof)
                return pf, message_context
            else:
                return pf, message_context
