"""Candidate proof-frame model used for competing proof attempts."""

from __future__ import annotations

import asyncio
from dataclasses import field
from typing import Any

from loguru import logger

from mechmath.models.lean_code import LeanCode
from mechmath.models.proof_frame import ProofFrame, State


class CandidateFrame(ProofFrame):
    """CandidateFrame extends ProofFrame with additional metadata for candidate proofs.

    This class is used to represent candidate proofs generated during the
    theorem proving workflow, including their state and associated metadata.
    """

    def __init__(
        self,
        ns: str | None = None,
        fs: LeanCode = field(default_factory=LeanCode),
        proof: LeanCode = field(default_factory=LeanCode),
        name: str | None = None,
        id: str | None = None,
        _lock: asyncio.Lock | None = None,
        state: State = State.PENDING,
        extra_info: dict[str, Any] = field(default_factory=dict),
        use_prover: bool = True,
        history: list[dict] = field(default_factory=list),
        error_message: dict[str, Any] = field(default_factory=dict),
    ) -> None:
        """Initialize a candidate proof frame."""
        super().__init__(
            ns,
            fs,
            proof,
            name,
            id,
            _lock,
            state,
            None,
            set(),
            extra_info,
        )
        self.use_prover = use_prover
        self.history = history
        self.error_message = error_message

    def __hash__(self) -> int:
        """Identity-based hash so instances can be stored in sets."""
        return id(self)

    async def cleanup_async(self) -> None:
        """Cleanup resources associated with this CandidateFrame (if any)."""
        # Placeholder for any cleanup logic, e.g., deleting temporary files.
        if self.parent is not None:
            await self.parent.remove_child_async(self)
        if len(self.children) > 0:
            for c in list(self.children):
                await self.remove_child_async(c)
        logger.debug(f"Clean up CandidateFrame {self._uid()}.")

    def update_history_messages(self, messages: dict | list[dict]) -> None:
        """Update history messages for error fixing and conversation tracking.

        Args:
            messages: the conversation messages dict
        """
        if isinstance(messages, dict):
            self.history.append(messages)
        elif isinstance(messages, list):
            self.history.extend(messages)
        else:
            logger.error(f"Unsupported messages type for history: {type(messages)}")

    async def update_history_messages_async(self, messages: dict | list[dict]) -> None:
        """Update history messages for error fixing and conversation tracking.

        Args:
            messages: the conversation messages dict
        """
        self._ensure_lock()
        assert self._lock is not None
        async with self._lock:
            if isinstance(messages, dict):
                self.history.append(messages)
            elif isinstance(messages, list):
                self.history.extend(messages)
            else:
                logger.error(f"Unsupported messages type for history: {type(messages)}")

    async def update_error_messages_async(self, messages: dict[str, Any]) -> None:
        """Update history messages for error fixing and conversation tracking.

        Args:
            messages: the conversation messages dict
        """
        self._ensure_lock()
        assert self._lock is not None
        async with self._lock:
            self.error_message = messages
