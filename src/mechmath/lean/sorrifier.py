"""Replace failing Lean proof fragments with `sorry` placeholders."""

from __future__ import annotations

import re
from typing import Any
from uuid import uuid4

from loguru import logger

from mechmath.lean.client import Lean4Client, is_error
from mechmath.lean.parser import LeanCodeParser, get_indent
from mechmath.observability import llm_log


def filter_error_messages(feedback: dict[str, Any]) -> list[dict[str, Any]]:
    """Filter messages to keep only those with severity 'error'."""
    if not (feedback.get("response") and feedback["response"].get("messages")):
        return []

    error_messages = [
        msg
        for msg in feedback["response"]["messages"]
        if isinstance(msg, dict) and msg.get("severity") == "error"
    ]

    return error_messages[:3]


def gen_one_sorry_of_block(
    original_cleaned: str,
    block_to_replace: dict[str, Any],
    error_line_num: int,
    error_column_num: int,
) -> str:
    """Replace a parsed block that contains an error with `sorry`."""
    blockinfo = block_to_replace["info"]
    raw_block = "\n".join(block_to_replace["lines"])
    prefix = original_cleaned.split("\n")[error_line_num][
        : error_column_num - 1
    ].rstrip()

    pattern = r"\bhave\s*[^:]*:\s*.*?\s*:="
    match = re.search(pattern, prefix)

    if match:
        if (
            block_to_replace["start"] == error_line_num
            and blockinfo["statement"] in prefix
        ):
            return original_cleaned.replace(
                raw_block,
                block_to_replace["indent"] * " "
                + blockinfo["statement"]
                + " := by sorry",
                1,
            )

    if (
        block_to_replace["start"] <= error_line_num
        and error_line_num < block_to_replace["start"] + blockinfo["statement_length"]
    ):
        return original_cleaned.replace(
            raw_block,
            block_to_replace["indent"] * " " + "sorry",
            1,
        )

    proof = blockinfo["proof"]
    raw_block_with_sorry = raw_block.replace(
        proof,
        ("by sorry" if blockinfo["proof_style"] == "tactic" else "sorry"),
        1,
    )
    return original_cleaned.replace(
        raw_block,
        raw_block_with_sorry,
        1,
    )


def remove_code_after_sorry(
    original_cleaned: str,
) -> str:
    """Drop proof lines that are unreachable after a standalone `sorry`."""
    lines = original_cleaned.splitlines()

    new_lines = []
    indent_standard = 0
    removing = False

    for line in lines:
        indent = get_indent(line)

        if removing:
            if indent >= indent_standard:
                continue
            else:
                removing = False

        if line.strip() == "sorry":
            indent_standard = indent
            removing = True
            new_lines.append(line)
            continue

        new_lines.append(line)

    return "\n".join(new_lines)


def is_parentheses_paired(s: str) -> bool:
    """Return whether parentheses are balanced in a single line."""
    cnt = 0
    for ch in s:
        if ch == "(":
            cnt += 1
        elif ch == ")":
            cnt -= 1
            if cnt < 0:
                return False
    return cnt == 0


def count_statement_lines(code: str) -> int:
    """Count source lines before the first top-level proof separator."""
    stack = []
    if "lemma" in code:
        statement_nodef = "lemma" + code.split("lemma")[-1]
    else:
        statement_nodef = code
    if "theorem" in statement_nodef:
        statement_nodef = "theorem" + statement_nodef.split("theorem")[-1]

    init_i = code.find(statement_nodef)

    for i, c in enumerate(statement_nodef):
        if c in "([{":
            stack.append(c)
        elif c in ")]}":
            if stack:
                stack.pop()
        elif (
            c == ":"
            and i + 1 < len(statement_nodef)
            and statement_nodef[i + 1] == "="
            and not stack
        ):
            return code[: i + init_i].count("\n")
    return code.count("\n")


def gen_one_sorry_of_no_block(
    original_cleaned: list[str],
    error_line_num: int,
    error_column_num: int,
) -> str:
    """Insert `sorry` around an error location without a parsed block."""
    new_lines = []
    indent_standard = get_indent(original_cleaned[error_line_num])
    removing = False

    prefix = original_cleaned[error_line_num][: error_column_num - 1].rstrip()
    a = prefix.find(":= by")
    b = prefix.find(":=by")

    if a != -1:
        prefix = prefix[: a + 5]
        original_cleaned[error_line_num] = prefix + " sorry"
        new_lines = original_cleaned
    elif b != -1:
        prefix = prefix[: b + 4]
        original_cleaned[error_line_num] = prefix + " sorry"
        new_lines = original_cleaned
    else:
        for i, line in enumerate(original_cleaned):
            indent = get_indent(line)

            if i == error_line_num:
                removing = True
                if line[-1] == ".":
                    new_lines.append(indent_standard * " " + ". sorry")
                    indent_standard = indent_standard + 2
                else:
                    if not is_parentheses_paired(line):
                        new_lines.append(indent_standard * " " + "sorry)")
                    else:
                        new_lines.append(indent_standard * " " + "sorry")
                continue

            if removing and indent >= indent_standard:
                continue

            if removing and indent < indent_standard:
                removing = False

            new_lines.append(line)

    return "\n".join(new_lines)


def sorrifier(
    formal_code: str,
    lean4_client: Lean4Client,
    n_retries: int | None = None,
) -> tuple[str, dict, bool]:
    """Replace the incorrect part of a formal proof with sorry.

    Args:
        formal_code: A formal proof with error.
        lean4_client: lean4 client
        n_retries: max retry number.

    Returns:
        cleaned_code: cleaned code with sorried blocks
        lean_feedback: lean feedback of the cleaned code
        success: is the code valid with sorry
    """
    cleaned_code = LeanCodeParser(formal_code).cleaned_code.replace(":=\nby", ":= by")

    i = 0
    while n_retries is None or i < n_retries:
        # Re-parse each iteration so block positions match the latest code
        p = LeanCodeParser(cleaned_code)
        llm_log(f"===== Attempts {i} =====")
        llm_log(f"current code: \n{cleaned_code}\n")

        rm_sorry_code = remove_code_after_sorry(cleaned_code)

        if rm_sorry_code != cleaned_code:
            cleaned_code = rm_sorry_code
            p = LeanCodeParser(cleaned_code)

        lean_feedback = lean4_client.one_pass_verify(
            cleaned_code,
        )

        is_valid_with_sorry = lean_feedback.get("error") is None and not is_error(
            lean_feedback["response"],
            accept_sorry=True,
        )
        if is_valid_with_sorry:
            return cleaned_code, lean_feedback, True

        if lean_feedback.get("error") is not None and (
            "Lean REPL command timed out" in lean_feedback.get("error", "")
        ):
            return cleaned_code, lean_feedback, False

        blocks = p.extract_all_blocks(
            keys=["have", "replace", "calc", "choose"],
            allow_overlap=True,
        )

        import_line_num = p.count_import_line_num()
        for block in blocks:
            block["start"] -= import_line_num
            block["end"] -= import_line_num

        error_messages = filter_error_messages(lean_feedback)
        if len(error_messages) == 0:
            return cleaned_code, lean_feedback, True

        error_message = sorted(
            error_messages,
            key=lambda x: (
                (
                    x.get("endPos", {}).get("line", float("inf"))
                    - x.get("pos", {}).get("line", float("inf"))
                ),
                x.get("pos", {}).get("line", float("inf")),
            ),
        )[0]

        if len(error_messages) > 1:
            if error_message.get("pos", {}).get("line", None) == count_statement_lines(
                p.cleaned_code
            ):
                error_message = sorted(
                    error_messages,
                    key=lambda x: (
                        (
                            x.get("endPos", {}).get("line", float("inf"))
                            - x.get("pos", {}).get("line", float("inf"))
                        ),
                        x.get("pos", {}).get("line", float("inf")),
                    ),
                )[1]

        llm_log(f"{error_message=}")
        line_num = error_message.get("pos", {}).get("line", None)
        column_num = error_message.get("pos", {}).get("column", None)
        if line_num is None:
            logger.warning("No line number found")
            return cleaned_code, lean_feedback, False
        blocks_contains_error_line = [
            block
            for block in blocks
            if block["start"] <= line_num and block["end"] >= line_num
        ]
        if len(blocks_contains_error_line) == 0:
            logger.warning(
                "No `have` or `replace` blocks contain the error line",
            )
            if line_num == count_statement_lines(p.cleaned_code):
                indents = [get_indent(line) for line in p.cleaned_lines[line_num + 1 :]]
                indent = min(indents)
                new_code = "\n".join(p.cleaned_lines) + "\n" + indent * " " + "sorry"
            else:
                line_num = line_num + import_line_num - 1
                if error_message.get("data") == "No goals to be solved" and (
                    column_num == get_indent(p.cleaned_lines[line_num])
                ):
                    while line_num < len(p.cleaned_lines) and column_num <= get_indent(
                        p.cleaned_lines[line_num]
                    ):
                        p.cleaned_lines.pop(line_num)
                    new_code = "\n".join(p.cleaned_lines)
                else:
                    new_code = gen_one_sorry_of_no_block(
                        p.cleaned_lines,
                        line_num,
                        column_num,
                    )

            if cleaned_code == new_code:
                return cleaned_code, lean_feedback, False

        else:
            block = sorted(
                blocks_contains_error_line,
                key=lambda x: len(x["lines"]),
            )[0]
            block_lines_str = "\n".join(block["lines"])
            llm_log(
                f"block: {block['start']} - {block['end']}\n{block_lines_str}",
            )
            if block["key"] in {"calc", "choose"}:
                new_code = cleaned_code.replace(
                    block_lines_str,
                    get_indent(block["lines"][0]) * " " + "sorry",
                )
            else:
                new_code = gen_one_sorry_of_block(
                    cleaned_code,
                    block,
                    line_num,
                    column_num,
                )

            if cleaned_code == new_code:
                logger.warning(
                    "made no progress, code still contains errors not in `have` "
                    "or `replace` blocks",
                )
                return cleaned_code, lean_feedback, False

        llm_log(f"new code: \n{new_code}")
        cleaned_code = new_code
        i += 1

    return cleaned_code, lean_feedback, False


def convert_goal_lemma(goal_str: str) -> str:
    """Convert a Lean tactic state goal into a standalone sorry lemma."""
    li = goal_str.split("⊢")

    lemma_name = "lemma_" + uuid4().hex[:6]

    lemma = "lemma " + lemma_name

    hypothesis_li = li[0].split("\n")

    if hypothesis_li[0].startswith("case"):
        hypothesis_li = hypothesis_li[1:]

    if li[0].strip():
        new_hypothesis_li = []

        for line in hypothesis_li:
            if "✝" not in line:
                if ":" in line:
                    new_hypothesis_li.append(line)
                else:
                    new_hypothesis_li[-1] += " " + line.strip()

        for h in new_hypothesis_li:
            h = "  (" + h.strip() + ")\n"
            lemma += h

    goal_lines = li[1].strip().split("\n\n")[0].strip().split("\n")
    goal_lines = ["  " + goal_line for goal_line in goal_lines]
    goal = "\n".join(goal_lines)

    lemma = lemma.strip() + " :\n" + goal.rstrip() + " := by sorry"

    return lemma
