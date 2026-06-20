"""Dataset loading helpers for Lean files and JSONL benchmark records."""

import json
import os
from typing import Any

from loguru import logger

from mechmath.models.lean_code import LeanCode
from mechmath.models.proof_frame import ProofFrame

DEFAULT_LEAN_HEADER = """import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 0
open Classical Set Real Nat BigOperators Topology Rat
"""


def load_from_lean(file_path: str) -> str:
    """Load Lean code from a .lean file with basic path validation.

    Args:
        file_path: Path to the .lean file.

    Returns:
        The content of the Lean file as a string.

    Raises:
        FileNotFoundError: If the path does not exist or is not a file.
    """
    if not os.path.exists(file_path) or not os.path.isfile(file_path):
        raise FileNotFoundError(f"Lean file not found: {file_path}")

    with open(file_path, encoding="utf-8") as f:
        content = f.read()

    logger.info(
        f"Loaded Lean code from {file_path} (length: {len(content)} characters)"
    )
    return content


def load_from_jsonl(file_path: str) -> list[Any]:
    """Extract JSONL contents with basic path and decode validation.

    Args:
        file_path: Path to the JSONL file.

    Returns:
        A list of parsed JSON objects.

    Raises:
        FileNotFoundError: If the path does not exist or is not a file.
        ValueError: If a line cannot be parsed as valid JSON.
    """
    if not os.path.exists(file_path) or not os.path.isfile(file_path):
        raise FileNotFoundError(f"JSONL file not found: {file_path}")

    examples: list[Any] = []
    with open(file_path, encoding="utf-8") as f:
        for idx, line in enumerate(f, start=1):
            if not line.strip():
                continue
            try:
                examples.append(json.loads(line))
            except json.JSONDecodeError as e:
                raise ValueError(
                    f"Invalid JSON on line {idx} of {file_path}: {e}"
                ) from e

    logger.info(f"Loaded {len(examples)} examples from {file_path}")
    return examples


def load_data(
    file_path: str | None = None,
    file_dir: str | None = None,
    size: int = -1,
    default_header: bool = True,
    offset: int = 0,
) -> list[ProofFrame]:
    """Load proof frames from a JSONL file, a Lean file, or a directory.

    ``offset`` skips the first N rows (jsonl only); ``size`` caps how many are
    loaded after the offset (size<=0 means no cap).
    """
    proof_frames: list[ProofFrame] = []

    if file_path is not None:
        if file_path.endswith(".jsonl"):
            raw_examples = load_from_jsonl(file_path)
            kept = 0
            for idx, record in enumerate(raw_examples):
                if idx < offset:
                    continue
                if size > 0 and kept >= size:
                    break
                kept += 1

                pf = ProofFrame(
                    ns=record.get("informal_prefix", ""),
                    fs=LeanCode(
                        code=record.get("formal_statement", ""),
                        header=record.get("header", "")
                        if not default_header
                        else DEFAULT_LEAN_HEADER,
                    ),
                    name=record.get("name", None),
                    id=record.get("name", None),
                    extra_info={
                        "split": record.get("split", ""),
                        "header": record.get("header", "")
                        if not default_header
                        else DEFAULT_LEAN_HEADER,
                    },
                )
                proof_frames.append(pf)

        elif file_path.endswith(".lean"):
            content = load_from_lean(file_path)
            if default_header:
                fs = LeanCode(
                    code=content, header=DEFAULT_LEAN_HEADER, preset_header=True
                )
            else:
                fs = LeanCode(code=content, preset_header=False)

            pf = ProofFrame(
                ns="",
                fs=fs,
                name=fs.name,
                id=fs.name,
                extra_info={"header": fs.header},
            )
            proof_frames.append(pf)

        else:
            raise ValueError(
                "Unsupported file format. Only .jsonl and .lean are supported."
            )

    elif file_dir is not None:
        for root, dirs, files in os.walk(file_dir):
            for file in files:
                if file.endswith(".lean"):
                    file_path = os.path.join(root, file)
                    content = load_from_lean(file_path)
                    if default_header:
                        fs = LeanCode(
                            code=content, header=DEFAULT_LEAN_HEADER, preset_header=True
                        )
                    else:
                        fs = LeanCode(code=content, preset_header=False)

                    pf = ProofFrame(
                        ns="",
                        fs=fs,
                        name=fs.name,
                        id=fs.name,
                        extra_info={"header": fs.header},
                    )
                    proof_frames.append(pf)

                if size > 0 and len(proof_frames) >= size:
                    break

    else:
        raise ValueError("Either file_path or file_dir must be provided.")

    logger.info(f"Converted {len(proof_frames)} records to ProofFrame instances.")
    logger.debug(
        f"First ProofFrame example: {proof_frames[0].to_dict() if proof_frames else 'N/A'}"  # noqa: E501
    )
    return proof_frames
