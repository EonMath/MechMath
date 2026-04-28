"""Small text and error extraction helpers."""

import ast
import re
from typing import Any


def extract_content_by_tag(text_block: str, tag_name: str) -> str | None:
    """Extract content enclosed by a simple XML-style tag."""
    pattern = rf"<{tag_name}>(.*?)</{tag_name}>"
    match = re.search(pattern, text_block, flags=re.DOTALL)
    if match:
        return match.group(1).strip()
    return None


def extract_from_box(text: str) -> str | None:
    """Extract the first value inside a LaTeX-style boxed expression."""
    pattern = r"\\boxed\{(.*?)\}"
    match = re.search(pattern, text)
    if match:
        return match.group(1).strip()
    return None


def extract_error_dict(error_msg: str) -> dict[str, Any] | None:
    """Parse the first dictionary literal embedded in an error message."""
    match = re.search(r"\{.*\}", error_msg, re.DOTALL)
    if not match:
        return None

    try:
        parsed = ast.literal_eval(match.group())
    except Exception:
        return None

    return parsed if isinstance(parsed, dict) else None
