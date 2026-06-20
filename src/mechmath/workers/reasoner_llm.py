"""LLM worker for informal reasoning and subgoal assessment."""

from __future__ import annotations

from mechmath.lean import extract_code_block
from mechmath.models import ProofFrame
from mechmath.prompt import (
    ASSESS_SUBGOALS_PROMPT,
    COMMENT_PROMPT,
    EXTRACT_SUBGOALS_PROMPT,
    INFORMAL_SOLUTION_PROMPT,
    REFINE_SUBGOALS_PROMPT,
    REFINEMENT_PROMPT,
    VERIFY_PROMPT,
)
from mechmath.utils import extract_content_by_tag, extract_from_box
from mechmath.workers.llm import LLMWorker


class ReasonerLLMWorker(LLMWorker):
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
        """Create an informal-reasoning LLM worker."""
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
            worker_role="reasoner",
        )

    async def informal_proof_async(
        self,
        pf: ProofFrame,
        verification: str | None = None,
        informal_solution: str | None = None,
        weave_info: str = "",
    ) -> str | None:
        """Generate or refine an informal proof for a proof frame."""
        if verification is None:
            message = INFORMAL_SOLUTION_PROMPT.format(problem=pf.fs.code)
        else:
            message = REFINEMENT_PROMPT.format(
                problem=pf.fs.code, solution=informal_solution, feedback=verification
            )
        raw_response = await self.get_response_async(
            message, weave_info=weave_info, category="informal_proof"
        )
        if raw_response is not None:
            response = extract_content_by_tag(raw_response, "informal_solution")
            return response
        else:
            return None

    async def verify_informal_async(
        self, pf: ProofFrame, informal_solution: str, weave_info: str = ""
    ) -> str | None:
        """Ask the model to verify an informal proof."""
        message = VERIFY_PROMPT.format(
            problem=pf.fs.code, student_solution=informal_solution
        )
        raw_response = await self.get_response_async(
            message, weave_info=weave_info, category="verify_informal"
        )
        return raw_response if raw_response is not None else None

    async def assess_formal_proof_async(
        self, pf: ProofFrame, informal_solution: str, weave_info: str = ""
    ) -> str | None:
        """Run the prompt to assess a formal proof.

        Returns assessment comments.
        """
        assess_msg = COMMENT_PROMPT.format(
            lean_code=pf.proof.code, solution=informal_solution
        )
        raw_response = await self.get_response_async(
            assess_msg, weave_info=weave_info, category="assess_formal_proof"
        )
        return raw_response if raw_response is not None else None

    async def extract_subgoals_lemmas_async(
        self,
        tactic_state: str | None,
        header: str,
        statement: str,
        lemma: str | None = None,
        assessment: str | None = None,
        weave_info: str = "",
    ) -> tuple[str, str]:
        """Run the prompt to extract subgoals as lemmas from tactic state.

        Returns extracted lemmas.
        """
        if assessment is None:
            extract_subgoals_msg = EXTRACT_SUBGOALS_PROMPT.format(
                header=header, statement=statement, tactic_state=tactic_state
            )
        else:
            extract_subgoals_msg = REFINE_SUBGOALS_PROMPT.format(
                header=header,
                statement=statement,
                tactic_state=tactic_state,
                lemma=lemma,
                assessment=assessment,
            )
        lemmas_choices = await self.get_response_async(
            extract_subgoals_msg, weave_info=weave_info, category="extract_subgoals"
        )
        lemmas_resp = (lemmas_choices if lemmas_choices else None) or ""

        lemmas = extract_code_block(lemmas_resp, language="lean4")
        if lemmas is None:
            lemmas = lemmas_resp.strip()

        return lemmas, lemmas_resp

    async def assess_subgoals_lemmas_async(
        self,
        tactic_state: str,
        subgoal_lemma: str,
        statement: str,
        weave_info: str = "",
    ) -> tuple[str, str]:
        """Run the prompt to assess the extracted subgoals.

        Returns assessment for extracted subgoals.
        """
        assess_subgoals_msg = ASSESS_SUBGOALS_PROMPT.format(
            subgoal_lemma=subgoal_lemma, tactic_state=tactic_state, statement=statement
        )
        assess_choices = await self.get_response_async(
            assess_subgoals_msg, weave_info=weave_info, category="assess_subgoals"
        )
        assess_resp = (assess_choices if assess_choices else None) or ""

        assessment = extract_from_box(assess_resp)
        if assessment not in ["LOGIC_ERROR", "ACCEPT"]:
            assessment = "EXTRACT_ERROR"
        return assessment, assess_resp
