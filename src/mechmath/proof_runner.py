"""Producer and consumer loop mixin for proof managers."""

from __future__ import annotations

import asyncio

from loguru import logger

from mechmath.models import ProofFrame


class ProofRunnerMixin:
    """Provide asynchronous queue runners for proof processing."""

    # ----------------- main event loop ----------------- #
    async def _producer(self, worker_id: int) -> None:
        """Background producer task that pulls ProofFrames and proves them.

        Each producer waits on the `_task_queue` for new `ProofFrame`s, runs
        the `_prove_internal` routine on them, and respects the `failed_event`
        and `all_done` signals to finish.

        Args:
                worker_id: Integer id used for logging.
        """
        logger.debug(f"Producer-{worker_id} initialized.")

        try:
            while not self.failed_event.is_set():
                if self._task_queue.empty():
                    if self.all_done.is_set():
                        break
                    else:
                        await asyncio.sleep(10.0)
                        continue

                pf = None
                try:
                    pf = await self._task_queue.get()
                    with logger.contextualize(pf=pf._uid()):
                        try:
                            await self._prove_internal(pf)
                        except asyncio.CancelledError:
                            raise
                        except Exception as e:
                            logger.exception(
                                f"_prove_internal crashed on {pf._uid()}: {e}",
                                exc_info=e,
                            )
                            try:
                                await pf.failed(
                                    fail_info=f"_prove_internal crashed: {e}"
                                )
                            except Exception:
                                logger.exception(
                                    "Failed to mark frame as failed", exc_info=True
                                )
                            try:
                                self._waiting_queue.put_nowait(pf)
                            except Exception:
                                logger.exception(
                                    "Failed to enqueue failed frame", exc_info=True
                                )
                except asyncio.CancelledError:
                    logger.debug(f"Producer-{worker_id} cancelled during task.")
                    break
                finally:
                    if pf is not None:
                        self._task_queue.task_done()

            logger.debug(f"Producer-{worker_id} finished tasks.")

        except asyncio.CancelledError:
            logger.debug(f"Producer-{worker_id} cancelled.")
        except KeyboardInterrupt:
            logger.warning(f"Producer-{worker_id} interrupted by user. Exiting.")
        except Exception as e:
            logger.exception(f"Producer-{worker_id} encountered an error.", exc_info=e)

    async def _consumer(self) -> None:
        """Background consumer task monitoring waiting proofs.

        The consumer inspects the `_waiting_queue` for proofs that are in a
        waiting state; it detects global failure or completion and triggers
        shutdown or marks `all_done` accordingly.
        """
        logger.debug("Consumer initialized.")
        start_process = False

        try:
            while not self.failed_event.is_set():
                try:
                    if self._waiting_queue.empty():
                        if start_process:
                            self.all_done.set()
                            return
                        else:
                            await asyncio.sleep(20.0)
                            continue

                    if not start_process:
                        start_process = True
                        logger.debug("Consumer start checking waiting queue...")

                    need_retry_pfs: list[ProofFrame] = []
                    while not self._waiting_queue.empty():
                        try:
                            pf = self._waiting_queue.get_nowait()
                            if pf.check_success():
                                self._waiting_queue.task_done()
                                continue
                            elif pf.check_failed():
                                self._waiting_queue.task_done()
                                if not self.failed_event.is_set():
                                    self.failed_event.set()
                                    self.failed_id = pf._uid()
                                try:
                                    logger.info(
                                        f"Consumer detected FAILED ProofFrame {pf._uid()}; cancelling all tasks."  # noqa: E501
                                    )
                                    await self.shutdown(
                                        excluding=asyncio.current_task()
                                    )
                                except Exception as e:
                                    logger.exception(
                                        "Error while shutting down tasks.", exc_info=e
                                    )
                                finally:
                                    return
                            else:
                                self._waiting_queue.task_done()
                                need_retry_pfs.append(pf)
                        except asyncio.QueueEmpty:
                            break

                    for pf in need_retry_pfs:
                        self._waiting_queue.put_nowait(pf)
                    await asyncio.sleep(20.0)

                except TimeoutError:
                    logger.debug("Consumer timeout while checking waiting queue.")
                    if self._waiting_queue.empty() and self.all_done.is_set():
                        break
                    else:
                        continue
            logger.debug("Consumer finished checking waiting queue.")

        except asyncio.CancelledError:
            logger.debug("Consumer cancelled.")
        except KeyboardInterrupt:
            logger.warning("Consumer interrupted by user. Exiting.")
        except Exception as e:
            logger.exception("Consumer encountered an error.", exc_info=e)

    async def run(self):
        """Start the manager: spawn producers and the consumer and run them.

        This coroutine initializes internal structures and launches `max_concurrent`
        producer tasks plus a single consumer task. It awaits their completion and
        ensures the root `ProofFrame` is saved on finish.
        """
        with logger.contextualize(pf=f"Worker: {self.name}"):
            await self._lazy_init()
            logger.info(f"Registering task for proof name: {self.name}")

            for i in range(self.max_concurrent):
                worker_task = asyncio.create_task(self._producer(i))
                self._producers.append(worker_task)

            self._consumer_task = asyncio.create_task(self._consumer())

            try:
                await asyncio.gather(
                    *self._producers, self._consumer_task, return_exceptions=True
                )
            except asyncio.CancelledError:
                logger.debug("ProofManager run cancelled.")
            except KeyboardInterrupt:
                logger.warning("Interrupted by user. Exiting.")
            finally:
                if self.failed_event.is_set():
                    logger.info(
                        f"ProofManager ended with FAILURE signaled by {self.failed_id}."
                    )
                    await self.root_pf.cancelled()
                elif self.all_done.is_set():
                    logger.info("ProofManager completed all tasks successfully.")
                else:
                    logger.info(
                        "ProofManager ended unexpectedly without completing all tasks."
                    )
                if self.wandb_logger is not None:
                    try:
                        self.wandb_logger.log_tree_snapshot(self.root_pf)
                    except Exception as e:
                        logger.exception(
                            f"Error logging tree snapshot: {e}", exc_info=e
                        )
                self.save()

    async def shutdown(self, excluding: asyncio.Task | None = None) -> None:
        """Cancel and wait for producer/consumer tasks to finish.

        If `excluding` is provided the corresponding task will not be cancelled
        (allowing the caller to remain running). This waits for cancelled tasks
        with `asyncio.gather` and handles exceptions gracefully.

        Args:
                excluding: Optional asyncio.Task to exclude from cancellation.
        """
        for worker in self._producers:
            if excluding is not None and worker is excluding:
                continue
            try:
                if not worker.done():
                    worker.cancel()
            except Exception as e:
                logger.exception("Error cancelling producer.", exc_info=e)
        await asyncio.gather(*self._producers, return_exceptions=True)

        if (
            self._consumer_task
            and excluding is not None
            and self._consumer_task is not excluding
        ):
            self._consumer_task.cancel()
            await asyncio.gather(self._consumer_task, return_exceptions=True)

    def save(self) -> None:
        """Persist the `root_pf` to disk under the cache directory.

        The filename indicates whether the root finished as 'success', 'failed'
        or 'incomplete'. Any exceptions during saving are logged.
        """
        try:
            if self.root_pf.check_failed():
                info = "failed"
            elif self.root_pf.check_success():
                info = "success"
            else:
                info = "incomplete"
            self.root_pf.save(file_path=f"{self.cache_dir}/{self.name}_{info}.jsonl")
            logger.info(
                f"Saved root ProofFrame to {self.cache_dir}/{self.name}_{info}.jsonl"
            )
        except Exception as e:
            logger.exception("Error while saving root ProofFrame", exc_info=e)
