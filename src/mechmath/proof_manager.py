"""High-level proof orchestration across LLM, prover, and Lean workers."""

from __future__ import annotations

import asyncio
import os
import re
from typing import Any

import openai
from loguru import logger

from mechmath.lean import extract_logic_error
from mechmath.models import CandidateFrame, LeanCode, MessageContext, ProofFrame
from mechmath.proof_runner import ProofRunnerMixin
from mechmath.workers import (
    LeanWorker,
    ProverLLMWorker,
    ProverWorker,
    ReasonerLLMWorker,
)


class ProofManager(ProofRunnerMixin):
    """Asynchronous proof manager that orchestrates proving using workers.

    The manager expects instantiated worker objects to be provided at
    construction. It will attempt to prove a `ProofFrame` by:
    1. Asking the `ProverWorker` to produce candidate formal proofs and
       verifying them via `LeanWorker`.
    2. If proving fails, set the node to `pending`, use `LLMWorker` to
       produce an informal proof / plan and split the goal into subgoals.
    3. Create child `ProofFrame`s for subgoals and recurse on them.

    Concurrency: the manager uses an asyncio.Semaphore to limit concurrent
    proof tasks. All state-updating operations use the async methods on
    `ProofFrame` so that per-node locks (in `ProofFrame`) guard mutations.
    """

    def __init__(
        self,
        prover_worker: ProverWorker | None,
        lean_worker: LeanWorker,
        prover_llm_worker: ProverLLMWorker,
        reasoner_llm_worker: ReasonerLLMWorker,
        root_pf: ProofFrame,
        max_concurrent: int = 10,
        max_retry: int = 3,
        cache_dir: str = "output",
        fast_prove: dict[str, Any] = {
            "use_prover": True,
            "prover_n": 2,
            "llm_n": 2,
            "error_fix": -1,
        },
        informal_prove: dict[str, Any] = {
            "allow_failed": True,
            "assess_n": 2,
        },
        formal_prove_fix: dict[str, Any] = {
            "use_prover_llm": True,
            "search_n": 5,
            "error_fix": -1,
        },
        wandb_logger=None,
    ) -> None:
        """Initialize a proof manager for one root proof frame."""
        self.prover = prover_worker
        self.lean = lean_worker
        self.prover_llm = prover_llm_worker
        self.reasoner_llm = reasoner_llm_worker
        self.root_pf = root_pf
        self.max_concurrent = max_concurrent
        self.max_retry = max_retry
        self.cache_dir = cache_dir
        self.fast_prove = fast_prove
        self.informal_prove = informal_prove
        self.formal_prove_fix = formal_prove_fix
        os.makedirs(self.cache_dir, exist_ok=True)

        self.name = root_pf.name
        if wandb_logger is not None:
            from mechmath.observability import TreeLogger

            self.wandb_logger: TreeLogger | None = wandb_logger
        else:
            self.wandb_logger = None

    # ----------------- utility for calling sync/async worker APIs ----------------- #
    async def _lazy_init(self) -> None:
        """Prepare internal queues, tasks and events before running.

        Sets up the producer/consumer task lists, task and waiting queues, and
        control events (`failed_event`, `all_done`). Puts the root proof frame
        into the task queue so producers can pick it up.
        """
        self._producers: list[asyncio.Task] = []
        self._consumer_task: asyncio.Task | None = None
        self._task_queue = asyncio.Queue[ProofFrame]()
        self._waiting_queue = asyncio.Queue[ProofFrame]()
        self.failed_event = asyncio.Event()
        self.failed_id = None
        self.all_done = asyncio.Event()

        await self._task_queue.put(self.root_pf)
        self.failed_event.clear()
        self.all_done.clear()

    # ----------------- core prove utils ----------------- #
    async def _fast_prove_internal(self, pf: CandidateFrame) -> CandidateFrame:
        """Perform a single prover step on a `CandidateFrame`.

        This method generates proof candidates using either the `ProverWorker`
        or the `LLMWorker` depending on the `pf.use_prover` flag, then verifies
        them using the `LeanWorker`. Any exceptions are logged and the
        (possibly modified) `CandidateFrame` is returned.

        Args:
            pf: CandidateFrame to process.

        Returns:
            The updated `CandidateFrame` (may include proof text or error info).
        """
        if pf.use_prover and self.prover is not None:
            pf = await self.prover.generate_proof_async(
                pf=pf, weave_info=f"{pf._uid()} fast prove"
            )
            logger.info(f"Fast prove: {self.prover.model_name} generated a proof.")
        else:
            # search_results = await self.lean.search(
            #     pf=pf,
            #     num_results=self.search_n,
            #     weave_info=f"{pf._uid()} fast prove search"
            # )
            # FIXME: temporarily disable search results for LLM fast prove
            search_results = ""
            pf = await self.prover_llm.generate_proof_async(
                pf=pf,
                search_results=search_results,
                weave_info=f"{pf._uid()} fast prove",
            )
            logger.info(f"Fast prove: {self.prover_llm} generated a proof.")
        logger.debug(f"ProofFrame generated proof details: {pf.proof.code}")

        pf = await self.lean.verify_async(pf)
        logger.debug(f"ProofFrame checked details: {pf.extra_info['lean']}")
        return pf

    async def _informal_prove_internal(
        self, pf: ProofFrame, trial: int = 0
    ) -> tuple[str, ProofFrame]:
        """Perform a single LLM step on a `ProofFrame`.

        This method generates an informal proof and formal sketch using the
        `LLMWorker`, then verifies the sketch using the `LeanWorker`. Any
        exceptions are logged and the (possibly modified) `ProofFrame` is
        returned.

        Args:
            pf: ProofFrame to process.
            trial: Zero-based proof attempt index for logging.

        Returns:
            The updated `ProofFrame` (may include proof text or error info).
        """
        verification = None
        informal_solution = None
        max_retry = self.informal_prove.get("assess_n", 2)
        allow_failed = self.informal_prove.get("allow_failed", True)

        best_score = -1
        best_informal = None

        for i in range(max_retry):
            informal_solution = await self.reasoner_llm.informal_proof_async(
                pf=pf,
                verification=verification,
                informal_solution=informal_solution,
                weave_info=f"{pf._uid()} informal proof [trial {trial + 1} attempt {i + 1}]",  # noqa: E501
            )
            logger.info(
                f"Trial {trial + 1} Attempt {i + 1}: {self.reasoner_llm} generate informal solution."  # noqa: E501
            )
            if not informal_solution:
                continue

            is_pass = True
            total_score = 0
            for j in range(3):
                verification = await self.reasoner_llm.verify_informal_async(
                    pf=pf,
                    informal_solution=informal_solution,
                    weave_info=f"{pf._uid()} verify informal proof [trial {trial + 1} attempt {i + 1}]",  # noqa: E501
                )
                logger.info(
                    f"Trial {trial + 1} Attempt {i + 1}: {self.reasoner_llm} verificate informal solution."  # noqa: E501
                )
                if not verification:
                    if i == max_retry - 1:
                        if allow_failed:
                            logger.warning(
                                f"Trial {trial + 1} Attempt {i + 1}: {self.reasoner_llm} informal solution verification FAILED due to empty response. But still generate a proof attempt."  # noqa: E501
                            )
                            break
                        else:
                            logger.error(
                                f"Trial {trial + 1} Attempt {i + 1}: {self.reasoner_llm} informal solution verification FAILED due to empty response."  # noqa: E501
                            )
                            return "", pf
                    continue

                pattern = r"\\boxed\{(.*?)\}"
                match = re.search(pattern, verification)

                score_value = None
                if match:
                    score_value = match.group(1).strip()
                    logger.info(
                        f"Trial {trial + 1} Attempt {i + 1}: {self.reasoner_llm} verification score [{j}]: {score_value}"  # noqa: E501
                    )
                    total_score += float(score_value)
                    if score_value != "1":
                        is_pass = False
                        break
                else:
                    logger.warning(
                        f"Trial {trial + 1} Attempt {i + 1}: Could not parse verification score from \\boxed{{...}}"  # noqa: E501
                    )

            if total_score > best_score:
                best_score = total_score
                best_informal = informal_solution

            if is_pass:
                break
            if i == max_retry - 1:
                if allow_failed:
                    logger.warning(
                        f"Trial {trial + 1} Attempt {i + 1}: {self.reasoner_llm} informal solution verification NOT PASSED after {max_retry} attempts. But still generate a proof attempt."  # noqa: E501
                    )
                else:
                    logger.error(
                        f"Trial {trial + 1} Attempt {i + 1}: {self.reasoner_llm} informal solution verification NOT PASSED after {max_retry} attempts."  # noqa: E501
                    )
                    return "", pf

        if informal_solution is None or len(informal_solution) == 0:
            logger.error(
                f"Trial {trial + 1}: {self.reasoner_llm} produced no informal solution after {max_retry} attempts."  # noqa: E501
            )
            return "", pf

        return best_informal, pf

    async def _formal_prove_fix_internal(
        self,
        pf: ProofFrame,
        informal_solution: str,
        trial: int = 0,
        message_context: MessageContext | None = None,
        logic_error_str: str = None,
    ) -> tuple[ProofFrame, MessageContext | None]:
        """Perform a single prover step on a `ProofFrame`.

        This method generates proof candidates using either the `ProverWorker`
        or the `LLMWorker` depending on the `pf.use_prover` flag, then verifies
        them using the `LeanWorker`. Any exceptions are logged and the
        (possibly modified) `ProofFrame` is returned.

        Args:
            pf: ProofFrame to process.
            informal_solution: Informal proof used as guidance.
            trial: Zero-based proof attempt index for logging.
            message_context: Previous formal repair conversation, if any.
            logic_error_str: Optional logic-error guidance from subgoal assessment.

        Returns:
            The updated frame and updated message context, if one exists.
        """
        llm_comments = ""
        error_fix_retry = max(self.formal_prove_fix.get("error_fix", -1), 1)
        search_n = self.formal_prove_fix.get("search_n", 5)
        if trial != 0:
            if message_context is None:
                logger.warning(
                    f"Trial {trial + 1}: No message context provided for formal prove fix retry. Starting fresh without context."  # noqa: E501
                )
            else:
                logger.info(
                    f"Trial {trial + 1}: Starting formal prove fix retry with message context from previous attempt."  # noqa: E501
                )
                error_fix_retry = 1

        for idx in range(error_fix_retry):
            if message_context is None:
                # if search_n > 0:
                #     search_results = await self.lean.search(
                #         pf=pf,
                #         num_results=search_n,
                #         weave_info=f"{pf._uid()} formal prove search [trial {trial+1}]"  # noqa: E501
                #     )
                # else:
                #     search_results = ""

                (
                    pf,
                    message_context,
                ) = await self.prover_llm.generate_proof_multi_turn_async(
                    pf,
                    informal_solution=informal_solution,
                    search_results="",
                    weave_info=f"{pf._uid()} formal prove [trial {trial + 1}]",
                )
                if message_context is None:
                    logger.info(
                        f"Trial {trial + 1}: {self.prover_llm} failed to generate a formal proof."  # noqa: E501
                    )
                    continue
                logger.info(
                    f"Trial {trial + 1}: {self.prover_llm} generated a formal proof."
                )
                logger.debug(f"Proof details: {pf.proof.code}")

            else:
                # if pf.use_prover and self.prover is not None:
                if (
                    message_context.check_last_message_role() == "assistant"
                    and search_n > 0
                ):
                    search_results = await self.lean.search(
                        error_message=pf.extra_info["lean"][1],
                        num_results=3,
                        weave_info=f"{pf._uid()} error fix search [{idx}] [trial {trial + 1}]",  # noqa: E501
                    )
                else:
                    search_results = ""

                pf, message_context = await self.prover_llm.error_fix_multi_turn_async(
                    pf=pf,
                    message_context=message_context,
                    llm_comments=llm_comments,
                    search_results=search_results,
                    logic_error_str=logic_error_str,
                    weave_info=f"{pf._uid()} error fix [{idx}] [trial {trial + 1}]",
                )
                if message_context is None:
                    continue
                if message_context.check_last_message_role() == "user":
                    continue
                logger.info(
                    f"Trial {trial + 1} Error fix {idx}: {self.prover_llm} fixed error and generated a new proof."  # noqa: E501
                )
                logger.debug(f"Error fix details: {pf.proof.code}")

            pf = await self.lean.verify_async(pf)
            logger.debug(
                f"Trial {trial + 1}: Lean checked details: {pf.extra_info['lean']}"
            )
            if pf.check_success():
                break

            if idx < error_fix_retry - 1:
                llm_comments = await self.reasoner_llm.assess_formal_proof_async(
                    pf=pf,
                    informal_solution=informal_solution,
                    weave_info=f"{pf._uid()} assess error fix [{idx}] [trial {trial + 1}]",  # noqa: E501
                )
                llm_comments = llm_comments if llm_comments is not None else ""
                if len(llm_comments) > 0:
                    llm_comments = "### Comments on the formal proof: \n" + llm_comments
                    logger.info(
                        f"Trial {trial + 1} Error fix {idx}: {self.reasoner_llm} assessed formal proof with comments."  # noqa: E501
                    )

        return pf, message_context

    async def _split_into_subgoals(
        self, pf: ProofFrame, by_llm: bool = False, max_retry: int = 10, trial: int = 0
    ) -> set[ProofFrame] | None:
        """Split a (completed) formal proof into subgoal `ProofFrame`s.

        This method runs the `LeanWorker.sorrifier` to normalize and attempt to
        fix the proof so that lemma extraction can succeed. It then converts
        the resulting sorry goals into child lemma statements attached to `pf`.

        Args:
            pf: Parent ProofFrame whose proof will be split.
            by_llm: Whether to use the LLM-based extraction fallback.
            max_retry: Maximum number of retries when calling external extractors.
            trial: Zero-based proof attempt index for logging.

        Returns:
            A set of child `ProofFrame`s on success, or `None` on failure.
        """
        if pf.proof.check_empty():
            logger.error("Cannot split into subgoals: formal_proof is empty.")
            return None, None

        try:
            processed_code, error_info, is_fixed = await self.lean.sorrifier(
                pf, n_retries=None
            )
        except asyncio.CancelledError:
            raise
        except Exception as e:
            logger.exception(
                f"LeanWorker sorrifier failed with exception: {e}", exc_info=e
            )
            return None, None

        if not is_fixed:
            logger.error("Sorrifier could not fix the proof for subgoal splitting.")
            return None, None

        await pf.update_proof_async(processed_code.code, success=False)
        logger.debug(f"Trial {trial + 1}: Sorrifier fixed proof:\n{pf.proof.code}")

        sorries = error_info.get("response", {}).get("sorries", [])
        if len(sorries) == 0:
            if "error" in error_info:
                logger.error(f"Sorrifier error: {error_info['error']}")
                return None, None
            else:
                logger.warning("No subgoals found by sorrifier for splitting.")
                pf = await self.lean.verify_async(pf)
                if pf.check_success():
                    logger.info(
                        "Proof is actually correct without subgoals after sorrifier processing."  # noqa: E501
                    )
                    return set(), None

        goals = [(idx, sorry["goal"]) for idx, sorry in enumerate(sorries)]
        sublemmas_noheader = []

        if not by_llm:
            from mechmath.lean import convert_goal_lemma

            for _, goal in goals:
                sublemmas_noheader.append(convert_goal_lemma(goal))

        else:
            subgoal_failed = asyncio.Event()

            async def query_model(
                goal: str,
                header: str,
                statement: str,
                subgoal_failed: asyncio.Event,
                max_retry: int = 3,
                idx: int = 0,
            ) -> tuple[str | None, int]:
                assess_resp = None
                subgoal_lemma = None
                if goal is None or len(goal) == 0:
                    logger.error("No tactic state provided for subgoal extraction.")
                try:
                    for attempt in range(max_retry):
                        if subgoal_failed.is_set():
                            logger.info(
                                f"Subgoal extraction for subgoal [{idx}] backtracked due to existing logic error."  # noqa: E501
                            )
                            return None, idx, None
                        (
                            code,
                            resp,
                        ) = await self.reasoner_llm.extract_subgoals_lemmas_async(
                            tactic_state=goal,
                            header=header,
                            statement=statement,
                            lemma=subgoal_lemma,
                            assessment=assess_resp,
                            weave_info=f"{pf._uid()} subgoal [{idx}] extraction [attempt {attempt + 1}]",  # noqa: E501
                        )
                        # llm_log(f"LLM response for subgoal [{idx}] extraction attempt {attempt+1}:\n{resp}")  # noqa: E501

                        lc = LeanCode(code=code, header=header)
                        success, lean_feedback = await self.lean.verify_async(
                            pf=lc,
                            accept_sorry=True,
                            weave_info=f"Lean check: {pf._uid()} subgoal [{idx}] extraction [attempt {attempt + 1}]",  # noqa: E501
                        )
                        if success:
                            is_same = self.lean.check_similarity_with_statement(
                                lc=lc,
                                statement=statement,
                            )
                            if is_same:
                                logger.warning(
                                    f"Extracted subgoal [{idx}] is identical to the original statement. Backtracking to proof attempt."  # noqa: E501
                                )
                                return None, idx, None

                            subgoal_lemma = lc.code
                            (
                                assessment,
                                assess_resp,
                            ) = await self.reasoner_llm.assess_subgoals_lemmas_async(
                                tactic_state=goal,
                                subgoal_lemma=subgoal_lemma,
                                statement=header + "\n\n" + statement,
                                weave_info=f"{pf._uid()} subgoal [{idx}] extraction assess [attempt {attempt + 1}]",  # noqa: E501
                            )
                            if assessment == "ACCEPT":
                                return code, idx, None
                            elif assessment == "LOGIC_ERROR":
                                logger.warning(
                                    f"Existing logic error in subgoal [{idx}] extraction, backtracking to proof attempt"  # noqa: E501
                                )
                                subgoal_failed.set()
                                return None, idx, assess_resp
                            else:
                                # EXTRACT_ERROR
                                logger.warning(
                                    f"Subgoal extraction attempt {attempt + 1} for subgoal [{idx}] failed: assessment NOT PASSED"  # noqa: E501
                                )
                        else:
                            logger.warning(
                                f"Subgoal extraction attempt {attempt + 1} for subgoal [{idx}] failed: Lean verification FAILED"  # noqa: E501
                            )
                            from mechmath.lean import extract_error

                            assess_resp = extract_error(
                                code=lc.code_no_header,
                                header=lc.header,
                                feedbacks=lean_feedback,
                                accept_sorry=True,
                            )

                except asyncio.CancelledError:
                    raise
                except Exception as e:
                    logger.exception(
                        f"Error querying model to extract subgoal [{idx}]: {e}",
                        exc_info=e,
                    )
                logger.warning(
                    f"Failed to get correct LLM response of subgoal [{idx}] after {max_retry} retries."  # noqa: E501
                )
                return None, idx, None

            try:
                checked_list = await asyncio.gather(
                    *(
                        query_model(
                            goal=candi,
                            header=pf.fs.header,
                            statement=pf.fs.code_no_header,
                            subgoal_failed=subgoal_failed,
                            idx=idx,
                            max_retry=max_retry,
                        )
                        for (idx, candi) in goals
                    ),
                    return_exceptions=True,
                )

                for c in checked_list:
                    if isinstance(c, BaseException):
                        logger.exception(
                            f"Error during subgoal extraction: {c}", exc_info=c
                        )
                    else:
                        sublemma, idx, logic_errors = c
                        if sublemma is None:
                            if logic_errors is not None:
                                logic_error_str = extract_logic_error(
                                    code=pf.proof.code,
                                    logic_errors=logic_errors,
                                    idx=idx,
                                    sorries=sorries,
                                )
                                return None, logic_error_str
                            else:
                                return None, None
                        elif len(sublemma) == 0:
                            logger.error(
                                f"Failed to extract lemmas from subgoal [{idx}]: Empty."
                            )
                            return None, None
                        else:
                            sublemmas_noheader.append(sublemma)
            except openai.APITimeoutError:
                logger.error("LLM request timed out when splitting into subgoals.")
                return None, None
            except asyncio.CancelledError:
                raise
            except Exception as e:
                logger.exception(
                    f"Split into subgoals failed with exception: {e}", exc_info=e
                )
                return None, None

        for i, sublemma in enumerate(sublemmas_noheader):
            child = ProofFrame(
                fs=LeanCode(code=sublemma, header=pf.fs.header),
                name=pf.name,
                id=f"{pf._uid()}--{i}",
                # extra_info={"header": sublemmas_header},
                extra_info={"header": pf.fs.header},
            )
            child._ensure_lock()
            logger.debug(f"Extracted child proof frame: {child.to_dict()}")

            try:
                await pf.add_child_async(child)
            except Exception as e:
                logger.exception(f"Failed to create/attach child: {e}", exc_info=e)

        return pf.children, None

    # ----------------- core prove loop ----------------- #
    async def _prove_internal(self, pf: ProofFrame) -> None:
        """Core proving loop for a single `ProofFrame`.

        The method attempts multiple strategies in sequence:
        1. Use the configured `ProverWorker` and verify candidates with `LeanWorker`.
        2. Use the `LLMWorker` to plan, assess and attempt a proof; verify with Lean.
        3. If LLM produces a completed proof, try to split it into subgoals and
           enqueue child `ProofFrame`s for recursive proving.

        This function mutates and updates `pf` (calling its async APIs) and
        enqueues results or children onto the manager's internal queues.
        """
        # 1) Prove via ProverWorker + LeanWorker
        if self.fast_prove.get("use_prover", True):
            prover_n = self.fast_prove.get("prover_n", 2)
            llm_n = self.fast_prove.get("llm_n", 2)
        else:
            prover_n = 0
            llm_n = self.fast_prove.get("llm_n", 4)

        if pf == self.root_pf:
            logger.info("Skip the pass@k prover step for the root proof frame.")
        elif prover_n + llm_n == 0:
            logger.info(
                "Skip the pass@k prover step as configured (prover_n + llm_n == 0)."
            )
        else:
            candidate_list: list[CandidateFrame] = []

            for i in range(prover_n + llm_n):
                candi = await pf.fork_async(new_id=f"{pf._uid()}-[candi_{i}]")
                candi.use_prover = i < prover_n
                candidate_list.append(candi)
            logger.info(f"Generated {len(candidate_list)} CandidateFrames")
            # logger.debug(f"CandidateFrames: {candidate_list}")

            async def prover_generate(pf: CandidateFrame) -> CandidateFrame:
                """Wrapper to generate proof candidates and return failure flag and raw list."""  # noqa: E501
                with logger.contextualize(pf=pf._uid()):
                    # error_fix_retry = max(self.prover_step.get("error_fix", -1), 1)
                    try:
                        pf = await self._fast_prove_internal(pf)
                    except asyncio.CancelledError:
                        logger.debug("Prover step internal cancelled.")
                        raise
                    except Exception as e:
                        logger.exception(
                            f"Prover step internal raised exception: {e}", exc_info=e
                        )
                return pf

            try:
                checked_list = await asyncio.gather(
                    *(prover_generate(candi) for candi in candidate_list),
                    return_exceptions=True,
                )
                for c in checked_list:
                    if isinstance(c, BaseException):
                        logger.exception(
                            f"Prover generate raised exception: {c}", exc_info=c
                        )
                        continue
                    if_success = await pf.merge_async(c)
                    if if_success:
                        if self.wandb_logger is not None:
                            self.wandb_logger.log_final_proof(self.root_pf, pf)
                            self.wandb_logger.log_tree_snapshot(self.root_pf)
                        self._waiting_queue.put_nowait(pf)
                        return
            except asyncio.CancelledError:
                logger.debug("Prover generate pipeline cancelled.")
                await pf.cancelled()
                raise
            except Exception as e:
                logger.exception(
                    f"Prover generate pipeline raised with exception: {e}", exc_info=e
                )
            finally:
                for c in candidate_list:
                    await c.cleanup_async()
                    del c

            logger.info("Prover failed to prove the goal; proceeding to LLM step.")

        # 2) Prove via exteral LLM + LeanWorker
        # if pf != self.root_pf:
        # jump here
        if pf.fs is None:
            logger.exception("The formal statement is None: cannot invoke LLM.")
            await pf.failed(
                fail_info="The formal statement is None: cannot invoke LLM."
            )
            self._waiting_queue.put_nowait(pf)
            return

        subgoals: set[ProofFrame] | None = None
        # if pf != self.root_pf:
        try:
            informal_solution, pf = await self._informal_prove_internal(pf=pf)
        except asyncio.CancelledError:
            logger.debug("Informal prove internal cancelled.")
            await pf.cancelled()
            raise

        message_context = None
        logic_error_str = None
        for i in range(self.max_retry):
            # if pf!=self.root_pf:
            try:
                pf, message_context = await self._formal_prove_fix_internal(
                    pf=pf,
                    informal_solution=informal_solution,
                    trial=i,
                    message_context=message_context,
                    logic_error_str=logic_error_str,
                )
            except asyncio.CancelledError:
                logger.debug("Formal prove fix internal cancelled.")
                await pf.cancelled()
                raise

            if pf.check_success():
                logger.info(
                    f"Trial {i + 1}: LLM successfully generated a correct proof."
                )
                if self.wandb_logger is not None:
                    self.wandb_logger.log_final_proof(self.root_pf, pf)
                    self.wandb_logger.log_tree_snapshot(self.root_pf)
                self._waiting_queue.put_nowait(pf)
                return

            by_llm = self.formal_prove_fix.get("use_llm", True)
            max_retry = self.formal_prove_fix.get("max_retry", 3)
            extr_info = "LLM" if by_llm else "Function"
            logger.info(
                f"Trial {i + 1}: LLM failed to generate a correct proof. Trying to split into subgoals use {extr_info}."  # noqa: E501
            )

            tmp_proof = pf.proof.code_no_header
            try:
                subgoals, logic_error_str = await self._split_into_subgoals(
                    pf=pf, by_llm=by_llm, max_retry=max_retry
                )
            except asyncio.CancelledError:
                logger.debug("Subgoal extraction cancelled.")
                await pf.cancelled()
                raise
            if subgoals is not None:
                if len(subgoals) == 0 and pf.check_success():
                    logger.info(
                        f"Trial {i + 1}: No subgoals extracted, but the proof is correct. Marking as success."  # noqa: E501
                    )
                    if self.wandb_logger is not None:
                        self.wandb_logger.log_final_proof(self.root_pf, pf)
                        self.wandb_logger.log_tree_snapshot(self.root_pf)
                    self._waiting_queue.put_nowait(pf)
                    return
                if len(subgoals) > 0:
                    logger.info(
                        f"Extracted {len(subgoals)} sub-goals. Processing sub-goals..."
                    )
                    break
            logger.info(
                f"Trial {i + 1}: Failed to extract sub-goals from completed proof."
            )
            await pf.update_proof_async(tmp_proof)

        if subgoals is None:
            # cannot split — mark global failure (propagate to ancestors and then to all descendants of the root).  # noqa: E501
            logger.error("LLM failed to produce subgoals.")
            try:
                await pf.failed(fail_info="LLM failed to produce subgoals.")
                logger.warning(
                    f"Marked ProofFrame {pf._uid()} and related nodes as FAILED."
                )
                try:
                    self.failed_id = pf._uid()
                    self.failed_event.set()
                    logger.warning(
                        f"Global failed_event set by {self.failed_id}; cancelling other tasks."  # noqa: E501
                    )
                except Exception as e:
                    logger.exception(
                        f"Error while setting global failed_event: {e}", exc_info=e
                    )
                finally:
                    self._waiting_queue.put_nowait(pf)
            except Exception:
                logger.exception("Error while marking as failed", exc_info=True)
            finally:
                return

        # 3) Recurse on subgoals
        if self.failed_event.is_set():
            logger.warning("Not launching child proves: marked FAILED")
            return

        # enqueue children for background workers
        for child in subgoals:
            await self._task_queue.put(child)

        # mark this parent as WAITING and enqueue to waiting_queue for monitoring
        await pf.waiting()
        if self.wandb_logger is not None:
            self.wandb_logger.log_final_proof(self.root_pf, pf)
            self.wandb_logger.log_tree_snapshot(self.root_pf)
        await self._waiting_queue.put(pf)

        return
