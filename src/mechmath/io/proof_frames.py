"""JSONL serialization helpers for proof-frame graphs."""

from __future__ import annotations

import json
from typing import Any, Protocol

from loguru import logger


class SerializableProofFrame(Protocol):
    """Protocol for proof-frame objects that can be serialized as graph nodes."""

    parent: SerializableProofFrame | None
    children: set[SerializableProofFrame]

    def _uid(self) -> str: ...

    def to_dict(self, tree_info: bool = False) -> dict[str, Any]:
        """Return a JSON-serializable dictionary for this proof frame."""
        ...


def save_proof_frame_graph(
    root: SerializableProofFrame,
    file_path: str,
    mode: str = "w",
) -> None:
    """Save a proof-frame graph to JSONL."""
    visited: set[str] = set()
    with open(file_path, mode, encoding="utf-8") as fh:
        _write_proof_frame_recursive(root, fh, visited)
    logger.debug(f"Saved ProofFrame graph of {root._uid()} to {file_path}.")


def _write_proof_frame_recursive(
    node: SerializableProofFrame,
    fh: Any,
    visited: set[str],
) -> None:
    uid = node._uid()
    if uid in visited:
        return
    visited.add(uid)

    record = node.to_dict().copy()
    record["_uid"] = uid
    record["_parent"] = node.parent._uid() if node.parent is not None else None
    record["_children"] = [child._uid() for child in node.children]

    fh.write(json.dumps(record, ensure_ascii=False) + "\n")

    for child in list(node.children):
        _write_proof_frame_recursive(child, fh, visited)
