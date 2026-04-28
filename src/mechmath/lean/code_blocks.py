"""Extract Lean code blocks from model responses."""

from __future__ import annotations

import re

from loguru import logger


def remove_comments(lean_code: str, remove_empty_lines: bool = False) -> str:
    """Remove Lean line and block comments from source text."""
    lean_code = re.sub(r"/-.*?(--/|-/)", "", lean_code, flags=re.DOTALL)
    lean_code = re.sub(r"--.*", "", lean_code)
    if remove_empty_lines:
        return "\n".join(line for line in lean_code.splitlines() if line.strip())
    return lean_code


def remove_sorry_statements(text: str) -> str:
    """Remove `sorry` tokens from Lean text."""
    return text.replace("sorry", "").strip()


def extract_code_block(
    text_block: str,
    formal_statement: str | None = None,
    language: str = "lean4",
) -> str | None:
    """Extract the last Lean code block that matches an optional statement."""
    lean_codes = re.findall(rf"```{language}\n(.*?)\n```", text_block, re.DOTALL)

    if not lean_codes and language == "lean4":
        lean_codes = re.findall(r"```lean\n(.*?)\n```", text_block, re.DOTALL)
        if lean_codes:
            logger.warning("No lean4 code found, using lean code instead")

    if not lean_codes:
        return None

    lean_code = _keep_last_declaration(remove_comments(lean_codes[-1]).strip())

    if formal_statement is not None:
        formal_statements = _split_formal_statements(
            _keep_last_declaration(remove_comments(formal_statement))
        )

        if "axiom" in lean_code or "local_instance" in lean_code:
            logger.debug("Axiom or local instance is not allowed")
            return None

        if not all(
            _compact(statement) in _compact(lean_code)
            for statement in formal_statements
        ):
            logger.warning(
                "Extracted lean4 code does not contain all formal statements."
            )
            return None

    return lean_code


def _keep_last_declaration(code: str) -> str:
    for keyword in ("lemma", "theorem"):
        marker = f"\n{keyword}"
        if marker in code:
            return keyword + code.split(marker)[-1]
    return code


def _split_formal_statements(formal_statement: str) -> list[str]:
    separators = ("theorem", "lemma", "def", "instance", "abbrev", "noncomputable")
    statement = formal_statement
    for separator in separators:
        statement = statement.replace(f"\n{separator}", f"\n\n{separator}")
    return [
        remove_sorry_statements(part).strip()
        for part in statement.split("\n\n")
        if part.strip()
    ]


def _compact(text: str) -> str:
    return text.replace(" ", "").replace("\n", "")
