"""Proof-frame graph node models and state transitions."""

from __future__ import annotations

import asyncio
import copy
from collections.abc import Iterable
from dataclasses import dataclass, field
from enum import Enum
from typing import TYPE_CHECKING, Any

from loguru import logger

from mechmath.models.lean_code import LeanCode

if TYPE_CHECKING:
    from mechmath.models.candidate_frame import CandidateFrame


class State(Enum):
    """Enumeration of possible node states in a proof graph.

    Values:
    - PENDING: proof attempt is ongoing / undecided
    - WAITING: proof is waiting for subproofs to complete
    - SUCCESS: proof (and all required subproofs) succeeded
    - FAILED: proof failed (or a required subproof failed)
    - CANCELLED: proof attempt was cancelled (due to a failure propagation)
    """

    PENDING = "pending"
    WAITING = "waiting"
    SUCCESS = "success"
    FAILED = "failed"
    CANCELLED = "cancelled"


@dataclass
class ProofFrame:
    """A node representing a proposition and its proof state.

    Fields:
    - ns: natural-language statement (optional)
    - fs: formal statement (optional)
    - proof: proof script or serialized proof (optional)
    - name: human-readable name for the theorem/lemma
    - id: optional unique identifier
    - state: current node state (one of `State`)
    - parent: a single parent node (optional)
    - children: set of child `ProofFrame` nodes derived from this proposition
    - extra_info: arbitrary attached metadata (always a dict)

    This class supports both synchronous convenience methods and async
    counterparts that use per-node `asyncio.Lock` instances to ensure
    correct concurrent updates. Async methods acquire locks in a
    deterministic global order (based on `id` or `id`-derived uid)
    to avoid deadlocks when multiple coroutines operate on the graph.
    """

    ns: str | None = None
    fs: LeanCode = field(default_factory=LeanCode)
    proof: LeanCode = field(default_factory=LeanCode)
    name: str | None = None
    id: str | None = None

    # Lazy-created asyncio lock for guarding concurrent updates.
    # Use a per-instance optional lock created on demand to avoid
    # sharing the same Lock across all instances (which caused deadlocks).
    _lock: asyncio.Lock | None = field(default=None, compare=False, repr=False)

    state: State = State.PENDING
    parent: ProofFrame | None = field(default=None, compare=False, repr=False)
    children: set[ProofFrame] = field(default_factory=set, compare=False, repr=False)
    extra_info: dict[str, Any] = field(default_factory=dict, compare=False, repr=False)

    def __hash__(self) -> int:
        """Identity-based hash so instances can be stored in sets."""
        return id(self)

    def _uid(self) -> str:
        """Stable uid used for ordering and serialization."""
        return self.id if self.id is not None else f"mem_{id(self)}"

    def _ensure_lock(self) -> None:
        """Ensure that the per-node asyncio lock exists (lazy creation)."""
        if self._lock is None:
            self._lock = asyncio.Lock()

    async def _acquire_locks_in_order(
        self, nodes: Iterable[ProofFrame]
    ) -> list[ProofFrame]:
        """Acquire locks for the given nodes in deterministic order.

        Returns the list of nodes whose locks have been acquired (in the
        acquisition order). Caller must release them in reverse order.
        """
        uniq = {n for n in nodes}
        ordered = sorted(uniq, key=lambda n: n._uid())
        for n in ordered:
            n._ensure_lock()
        acquired: list[ProofFrame] = []
        for n in ordered:
            assert n._lock is not None
            await n._lock.acquire()
            acquired.append(n)
        return acquired

    # ----------------- Info update functions ----------------- #
    async def update_proof_async(self, proof: str, success: bool = False) -> None:
        """Asynchronously update `proof` and set state to SUCCESS or PENDING.

        Locks the node during the update to ensure thread safety.
        """
        self._ensure_lock()
        assert self._lock is not None
        async with self._lock:
            self.proof.header = self.extra_info.get("header", "")
            self.proof.code = proof

        if success:
            await self.success()

    async def add_child_async(
        self, child: ProofFrame, external_locks: list[ProofFrame] | None = None
    ) -> None:
        """Attach `child` as a child with async lock protection.

        Args:
                child: The child node to add
                external_locks: Nodes whose locks are already acquired externally
        """
        if child is self:
            raise ValueError("cannot add node as its own child")

        nodes: list[ProofFrame] = [self, child]
        acquired = []

        try:
            for node in nodes:
                if external_locks and node in external_locks:
                    continue
                node._ensure_lock()
                assert node._lock is not None
                await node._lock.acquire()
                acquired.append(node)

            if child.name is None:
                child.name = self.name
            elif child.name != self.name:
                raise ValueError("adding child with different name")

            if child not in self.children:
                self.children.add(child)
                child.parent = self
        except Exception as e:
            logger.exception(f"Error during add_child_async: {e}", exc_info=e)
        finally:
            for n in reversed(acquired):
                assert n._lock is not None
                n._lock.release()

    async def add_parent_async(self, parent: ProofFrame) -> None:
        """Attach `parent` as parent using async child-addition."""
        await parent.add_child_async(self)

    async def remove_child_async(self, child: ProofFrame) -> None:
        """Async remove child with lock protection."""
        nodes = [self, child]
        acquired = await self._acquire_locks_in_order(nodes)
        try:
            if child in self.children:
                self.children.remove(child)
                if child.parent is self:
                    child.parent = None
        finally:
            for n in reversed(acquired):
                assert n._lock is not None
                n._lock.release()

    # ----------------- Status update functions ----------------- #
    def check_success(self) -> bool:
        """Check if this node is in SUCCESS state."""
        return self.state == State.SUCCESS

    def check_failed(self) -> bool:
        """Check if this node is in FAILED state."""
        return self.state == State.FAILED or self.state == State.CANCELLED

    def check_state(self) -> str:
        """Return the current state as a string."""
        return self.state.value

    async def success(self) -> None:
        """Mark this node as SUCCESS under its lock and propagate upwards.

        Acquires the per-node lock, sets the state to `State.SUCCESS` when
        appropriate (ignoring nodes already CANCELLED/FAILED), and then checks
        its parent: if all siblings are `SUCCESS`, the parent is recursively
        marked `SUCCESS` as well.

        This method performs asynchronous locking to be safe in concurrent
        environments.
        """
        self._ensure_lock()
        assert self._lock is not None
        await self._lock.acquire()
        try:
            if self.state == State.CANCELLED or self.state == State.FAILED:
                logger.error("Cannot mark a CANCELLED/FAILED node as SUCCESS.")
            elif self.state == State.PENDING or self.state == State.WAITING:
                self.state = State.SUCCESS
            elif self.state == State.SUCCESS:
                return
        finally:
            self._lock.release()

        # propagate success upwards: for each parent, check children,
        # and if all are SUCCESS, mark parent and continue upwards.
        p = self.parent
        if p is not None:
            try:
                if all(c.check_success() for c in p.children):
                    await p.success()
            except Exception as e:
                logger.exception(f"Error during success propagation: {e}", exc_info=e)

    async def cancelled(self) -> None:
        """Mark this node as CANCELLED under its lock.

        If the node was `PENDING` or `WAITING` it becomes `CANCELLED` and a
        `fail_info` message is recorded in `extra_info`. If it was `SUCCESS`, its
        state is changed to `CANCELLED` and the previous state is recorded in
        `extra_info` for traceability.
        """
        self._ensure_lock()
        assert self._lock is not None
        await self._lock.acquire()
        try:
            if self.state == State.CANCELLED or self.state == State.FAILED:
                pass
            elif self.state == State.PENDING or self.state == State.WAITING:
                self.state = State.CANCELLED
                self.extra_info["fail_info"] = (
                    "Marked as CANCELLED due to failure broadcasting."
                )
            elif self.state == State.SUCCESS:
                pass
                # self.state = State.CANCELLED
                # self.extra_info["fail_info"] = f"Original State: SUCCESS. Marked as CANCELLED due to failure broadcasting."  # noqa: E501
        finally:
            self._lock.release()

        for p in self.children:
            try:
                await p.cancelled()
            except Exception as e:
                logger.exception(
                    f"Error during cancellation propagation: {e}", exc_info=e
                )

    async def waiting(self) -> None:
        """Set this node to `State.WAITING` under its lock.

        Only transitions from `PENDING` to `WAITING` are allowed; attempting to
        set waiting on `SUCCESS`, `CANCELLED`, or `FAILED` will log an error and
        leave the state unchanged.
        """
        self._ensure_lock()
        assert self._lock is not None
        await self._lock.acquire()
        try:
            if self.state == State.WAITING:
                return
            elif self.state == State.PENDING:
                self.state = State.WAITING
            elif (
                self.state == State.SUCCESS
                or self.state == State.CANCELLED
                or self.state == State.FAILED
            ):
                logger.error("Cannot mark a SUCCESS/CANCELLED/FAILED node as WAITING.")
        finally:
            self._lock.release()

    async def failed(self, fail_info: str = "", propagating: bool = True) -> None:
        """Mark this node as FAILED under its lock and optionally propagate.

        This sets the node state to `FAILED` and records `fail_info` in
        `extra_info`. If `propagating` is True, the failure is also propagated to
        its parent (but propagation stops there to avoid infinite recursion).

        The method is safe for concurrent use thanks to per-node locking.
        """
        self._ensure_lock()
        assert self._lock is not None
        await self._lock.acquire()
        try:
            if self.state == State.FAILED or self.state == State.CANCELLED:
                return
            elif self.state == State.PENDING or self.state == State.WAITING:
                self.state = State.FAILED
                self.extra_info["fail_info"] = (
                    f"ProofFrame marked as FAILED due to: {fail_info}"
                )
            elif self.state == State.SUCCESS:
                self.state = State.FAILED
                self.extra_info["fail_info"] = (
                    f"Original State: SUCCESS. Marked as FAILED due to: {fail_info}"
                )
        finally:
            self._lock.release()

        # propagate failure upwards: for each parent, check children,
        # and if one of children is FAILED, mark parent as FAILED.
        if propagating:
            p = self.parent
            if p is not None:
                try:
                    await p.failed(
                        fail_info=f"Failure propagation of {self._uid()}",
                        propagating=False,
                    )
                except Exception as e:
                    logger.exception(
                        f"Error during failure propagation: {e}", exc_info=e
                    )

    # ----------------- Fork and Merge ----------------- #
    async def fork_async(self, new_id: str | None = None) -> CandidateFrame:
        """Create a shallow copy of this node (without parent/children) asynchronously."""  # noqa: E501
        from mechmath.models.candidate_frame import CandidateFrame

        self._ensure_lock()
        assert self._lock is not None
        await self._lock.acquire()
        try:
            new_node = CandidateFrame(
                ns=self.ns,
                fs=copy.copy(self.fs),
                proof=LeanCode(),
                name=self.name,
                id=new_id,
                state=self.state,
                extra_info=copy.deepcopy(self.extra_info),
            )
            new_node._ensure_lock()
            logger.debug(f"Forked new ProofFrame {new_node} from {self._uid()}")

            return new_node
        finally:
            self._lock.release()

    async def merge_async(self, candidate: CandidateFrame) -> bool:
        """Merge `other` into this node asynchronously (without changing parent/children)."""  # noqa: E501
        await self.remove_child_async(candidate)

        if self.check_success():
            logger.debug(
                f"Merging {candidate._uid()} into a SUCCESS node; merge will be ignored"
            )
            return False
        if candidate is self:
            logger.warning("Merging node into itself; merge will be ignored")
            return False
        if candidate.name != self.name:
            logger.exception(
                "Cannot merge ProofFrames with different names",
                exc_info=ValueError("Cannot merge ProofFrames with different names"),
            )
            return False
        if not candidate.check_success() or candidate.proof is None:
            logger.debug(
                f"Merging from a non-SUCCESS node {candidate._uid()}; merge will be ignored"  # noqa: E501
            )
            return False

        await self.update_proof_async(proof=candidate.proof.code, success=True)
        logger.info(
            f"ProofFrame {self._uid()} succeeded via candidate proof {candidate._uid()}."  # noqa: E501
        )
        return True

    # ----------------- helpers & serialization ----------------- #
    def __repr__(self) -> str:
        """Concise representation with id/name, representative prop, and state."""
        id_part = f"id={self.id!r}, " if self.id is not None else ""
        name_part = f"name={self.name!r}, " if self.name is not None else ""
        if not id_part and not name_part:
            id_part = f"obj_id={id(self)}, "

        prop = self.ns if self.ns is not None else self.fs
        return (
            f"ProofFrame({id_part}{name_part}prop={prop!r}, state={self.state.value})"
        )

    def to_dict(self, tree_info: bool = False) -> dict[str, Any]:
        """Serialize this node to a plain dict suitable for JSON/YAML output."""
        extra_info = dict(self.extra_info.copy())

        output = {
            "id": self.id,
            "state": self.state.value,
            "ns": self.ns,
            "fs": self.fs.code,
            "proof": self.proof.code,
            "name": self.name,
            "extra_info": extra_info,
        }

        if tree_info:
            output["children"] = [
                {
                    "id": c.id if c.id is not None else id(c),
                    "prop": c.ns if c.ns is not None else c.fs,
                    "state": c.state.value,
                }
                for c in self.children
            ]
            output["parent"] = (
                {
                    "id": self.parent.id
                    if self.parent and self.parent.id is not None
                    else id(self.parent),
                    "prop": self.parent.ns
                    if self.parent and self.parent.ns is not None
                    else (self.parent.fs if self.parent else None),
                    "state": self.parent.state.value if self.parent else None,
                }
                if self.parent is not None
                else None
            )

        return output

    def save(self, file_path: str, mode: str = "w") -> None:
        """Save this node and all reachable children to a JSONL file.

        Each line in the output file is a JSON object produced from `to_dict()`
        with added internal fields `_uid`, `_parent`, and `_children` to help
        reconstruct relationships. The write is performed recursively, but
        already-visited nodes are skipped to avoid infinite loops in graphs
        that contain cycles.
        """
        from mechmath.io import save_proof_frame_graph

        save_proof_frame_graph(self, file_path=file_path, mode=mode)
