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
    """Replace a parsed block that contains an error with `sorry`.

    ``error_line_num`` is a 0-indexed offset into ``original_cleaned.split("\\n")``.
    ``block_to_replace["start"]`` and ``["end"]`` are 1-indexed.
    """
    blockinfo = block_to_replace["info"]
    raw_block = "\n".join(block_to_replace["lines"])
    # Defensive: Lean's reported pos.line can fall outside our cleaned source
    # (e.g. unsolved-goals errors after blank-line stripping). Return the code
    # unchanged so the caller detects "no progress" and aborts gracefully.
    lines = original_cleaned.split("\n")
    if not (0 <= error_line_num < len(lines)):
        return original_cleaned
    prefix = lines[error_line_num][: error_column_num - 1].rstrip()

    pattern = r"\bhave\s*[^:]*:\s*.*?\s*:="
    match = re.search(pattern, prefix)

    # Normalise block range to 0-indexed for comparison with error_line_num.
    block_start_0 = block_to_replace["start"] - 1
    statement_len = blockinfo.get("statement_length", 1)

    if match:
        if (
            block_start_0 == error_line_num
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
        block_start_0 <= error_line_num
        and error_line_num < block_start_0 + statement_len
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
    # Defensive: Lean may report an error line outside our cleaned source
    # (e.g. unsolved-goals errors at EOF after blank-line stripping).
    if not original_cleaned or not (0 <= error_line_num < len(original_cleaned)):
        return "\n".join(original_cleaned)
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

    # Hard iteration cap: an unbounded (n_retries=None) caller must still be
    # protected against non-converging sorrification (e.g. the error sits on a
    # line not contained in any have/replace block, and each pass rewrites the
    # code into a different-but-still-broken form, never hitting the per-step
    # "no progress" break). Default to a finite budget.
    max_iters = 200 if n_retries is None else n_retries

    # Cycle detection: if a code state we have already verified reappears, the
    # rewriting is oscillating (A -> B -> A ...) and will never converge.
    seen_states: set[str] = set()

    i = 0
    while i < max_iters:
        # Re-parse each iteration so block positions match the latest code
        p = LeanCodeParser(cleaned_code)
        llm_log(f"===== Attempts {i} =====")
        llm_log(f"current code: \n{cleaned_code}\n")

        rm_sorry_code = remove_code_after_sorry(cleaned_code)

        if rm_sorry_code != cleaned_code:
            cleaned_code = rm_sorry_code
            p = LeanCodeParser(cleaned_code)

        if cleaned_code in seen_states:
            logger.warning(
                "Sorrifier: code state repeated (oscillating rewrite); aborting."
            )
            lean_feedback = lean4_client.one_pass_verify(cleaned_code)
            return cleaned_code, lean_feedback, False
        seen_states.add(cleaned_code)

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

        # NB: block["start"]/["end"] are 1-indexed into ``p.cleaned_lines``,
        # which is the *full* cleaned source (imports included). Lean's
        # ``pos.line`` is also 1-indexed into the same cleaned source – they
        # already share a coordinate system, so no offset is needed. The old
        # code shifted blocks by ``import_line_num`` and then tried to undo
        # that on ``line_num`` by adding it back, which double-shifted and
        # broke every comparison.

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
        # Lean parser errors (e.g. ``unexpected token '!'; expected ':='``)
        # can never be repaired by inserting ``sorry`` — the AST never formed,
        # so there is no block to replace. Attempting it leads to a no-op
        # iteration that the outer cycle stripping then rolls back, producing
        # an infinite loop. Detect and abort early. NB: we used to also bail on
        # any "expected ..." prefix, but Lean uses that phrasing for
        # elaboration errors too (e.g. "expected type must not contain free
        # variables"), so restrict to the unambiguous parser signal.
        err_data = error_message.get("data") or ""
        err_lower = err_data.lower()
        if (
            "unexpected token" in err_lower
            or "unexpected end of input" in err_lower
        ):
            logger.warning(
                f"Sorrifier: parse error '{err_data[:80]}' cannot be sorrified; aborting."  # noqa: E501
            )
            return cleaned_code, lean_feedback, False
        # ``line_num`` is 1-indexed (Lean convention) into ``p.cleaned_lines``.
        # ``line_idx`` is the matching 0-indexed list index.
        line_idx = line_num - 1
        blocks_contains_error_line = [
            block
            for block in blocks
            if block["start"] <= line_num and block["end"] >= line_num
        ]
        if len(blocks_contains_error_line) == 0:
            logger.warning(
                "No `have` or `replace` blocks contain the error line",
            )
            # count_statement_lines returns the 0-indexed line of the theorem
            # header (newlines before ":="), so compare against line_idx.
            if line_idx == count_statement_lines(p.cleaned_code):
                tail = p.cleaned_lines[line_idx + 1 :]
                indents = [get_indent(line) for line in tail if line.strip()]
                indent = min(indents) if indents else 2
                new_code = "\n".join(p.cleaned_lines) + "\n" + indent * " " + "sorry"
            else:
                if line_idx < 0 or line_idx >= len(p.cleaned_lines):
                    logger.warning(
                        f"Sorrifier: error line {line_num} out of bounds "
                        f"({len(p.cleaned_lines)} cleaned lines); aborting."
                    )
                    return cleaned_code, lean_feedback, False
                # Detect Lean's "no goals (to be solved)" family of errors
                # (a tactic ran after the goal was already closed). For these
                # we just drop the offending line(s); no sorry needed.
                err_data_lower = (error_message.get("data") or "").lower()
                is_no_goals = "no goals" in err_data_lower
                if is_no_goals:
                    target_indent = get_indent(p.cleaned_lines[line_idx])
                    progressed = False
                    while line_idx < len(p.cleaned_lines) and (
                        get_indent(p.cleaned_lines[line_idx]) >= target_indent
                        or not p.cleaned_lines[line_idx].strip()
                    ):
                        p.cleaned_lines.pop(line_idx)
                        progressed = True
                        if (
                            line_idx < len(p.cleaned_lines)
                            and get_indent(p.cleaned_lines[line_idx]) < target_indent
                        ):
                            break
                    new_code = "\n".join(p.cleaned_lines)
                    if not progressed:
                        logger.warning(
                            "Sorrifier: 'no goals' detected but nothing to remove; aborting."  # noqa: E501
                        )
                        return cleaned_code, lean_feedback, False
                else:
                    new_code = gen_one_sorry_of_no_block(
                        p.cleaned_lines,
                        line_idx,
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
                # gen_one_sorry_of_block indexes original_cleaned.split("\n")
                # with error_line_num, so it must be 0-indexed.
                new_code = gen_one_sorry_of_block(
                    cleaned_code,
                    block,
                    line_idx,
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
