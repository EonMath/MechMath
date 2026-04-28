"""Public Lean integration API."""

from mechmath.lean.client import Lean4Client, is_error, verify
from mechmath.lean.code_blocks import extract_code_block
from mechmath.lean.feedback import extract_error, extract_logic_error
from mechmath.lean.parser import LeanCodeParser, get_indent
from mechmath.lean.search import get_search_result
from mechmath.lean.sorrifier import convert_goal_lemma, sorrifier

__all__ = [
    "Lean4Client",
    "LeanCodeParser",
    "convert_goal_lemma",
    "extract_code_block",
    "extract_error",
    "extract_logic_error",
    "get_indent",
    "get_search_result",
    "is_error",
    "sorrifier",
    "verify",
]
