"""Format Lean verifier feedback for LLM repair prompts."""

from __future__ import annotations

from typing import Any


def extract_error(
    code: str,
    header: str,
    feedbacks: dict[str, Any],
    accept_sorry: bool = False,
) -> str:
    """Extract a formatted error message from Lean feedback."""
    if "error" in feedbacks:
        return f"\nError 1:\n\nError Message: {feedbacks['error']}"
    if "response" in feedbacks:
        return format_feedback_messages(
            code,
            header,
            feedbacks["response"],
            accept_sorry=accept_sorry,
        )
    raise ValueError("Invalid feedback format")


def format_feedback_messages(
    code: str,
    header: str,
    feedback: dict[str, Any],
    error_thres: bool = True,
    accept_sorry: bool = False,
) -> str:
    """Format Lean messages and sorries with source-code context."""
    code_lines = code.split("\n")
    # `LeanCode.code` submitted to Lean is built as ``header + "\n\n" + body``,
    # so the body's first line is at Lean line ``header.count("\n") + 3``
    # (1-indexed). The offset to subtract from ``pos.line - 1`` to get a
    # 0-indexed index into ``code_lines`` is therefore the number of newlines
    # before the body, i.e. ``header.count("\n") + 2`` (the literal "\n\n"
    # contributes two newlines on top of any inside the header).
    header_lines = header.count("\n") + 2
    messages = feedback.get("messages", [])
    sorries = feedback.get("sorries", []) if not accept_sorry else []
    message_limit = 8 if error_thres else max(len(messages), len(sorries))

    result = _format_positioned_messages(
        code_lines=code_lines,
        messages=messages,
        header_lines=header_lines,
        label="Error",
        limit=message_limit,
        include_message=True,
        truncate_context=error_thres,
    )
    if len(messages) > message_limit:
        result += f"\n... [Omitted {len(messages) - message_limit} more errors] ...\n"

    result += _format_positioned_messages(
        code_lines=code_lines,
        messages=sorries,
        header_lines=header_lines,
        label="Sorry",
        limit=message_limit,
        include_message=False,
        truncate_context=error_thres,
    )
    if len(sorries) > message_limit:
        result += f"\n... [Omitted {len(sorries) - message_limit} more sorries] ...\n"

    return result


def extract_logic_error(
    code: str,
    logic_errors: str,
    idx: int,
    sorries: dict[str, Any],
) -> str:
    """Format an assessed logic error around a specific `sorry` span."""
    try:
        code_lines = code.split("\n")
        sorry = sorries[idx]
        start_line, start_col, end_line, end_col = _message_span(
            sorry,
            code_lines,
            header_lines=0,
        )
        error_code = _format_code_excerpt(
            code_lines, start_line, start_col, end_line, end_col
        )
        return (
            "\n**VERY IMPORTANT**:\n"
            "Before you address other errors, you MUST first address this logic error "
            "in your code, which means the proof lead to a dead end.\n"
            "You MUST carefully read the following assessment, and modified your proof "
            "to aviod to generate the subgoal cannot be proved.\n"
            "\nCorresponding Code:\n```lean4\n"
            f"{error_code}```"
            f"\nAssessment: \n{logic_errors}\n"
        )
    except Exception as exc:
        raise ValueError("Invalid feedback format") from exc


def truncate_error_message(
    error_message: str,
    keep_lines: int = 3,
    truncation_indicator: str = "--[Truncated]--",
) -> str:
    """Shorten long Lean error messages while preserving both ends."""
    if not error_message:
        return error_message

    lines = error_message.split("\n")
    if len(lines) <= 2 * keep_lines:
        return error_message

    return "\n".join(lines[:keep_lines] + [truncation_indicator] + lines[-keep_lines:])


def _format_positioned_messages(
    code_lines: list[str],
    messages: list[dict[str, Any]],
    header_lines: int,
    label: str,
    limit: int,
    include_message: bool,
    truncate_context: bool,
) -> str:
    result = ""
    for index, message in enumerate(messages[:limit]):
        start_line, start_col, end_line, end_col = _message_span(
            message,
            code_lines,
            header_lines,
        )
        result += f"\n{label} {index + 1}:"
        result += "\nCorresponding Code:\n```lean4\n"
        result += _format_code_excerpt(
            code_lines,
            start_line,
            start_col,
            end_line,
            end_col,
            truncate_context=truncate_context,
        )
        result += "```"
        if include_message:
            result += f"\nError Message: {truncate_error_message(message['data'])}\n"
        else:
            result += "\n"
    return result


def _message_span(
    message: dict[str, Any],
    code_lines: list[str],
    header_lines: int,
) -> tuple[int, int, int, int]:
    n = len(code_lines)
    last = max(n - 1, 0)
    raw_start = message["pos"]["line"] - 1 - header_lines
    start_line = max(0, min(raw_start, last))
    start_col = message["pos"].get("column", 0)
    end_pos = message.get("endPos")
    if not end_pos or n == 0:
        line_text = code_lines[start_line] if n else ""
        return start_line, start_col, start_line, len(line_text)
    raw_end = end_pos["line"] - 1 - header_lines
    end_line = max(0, min(raw_end, last))
    end_col = end_pos.get("column", len(code_lines[end_line]))
    return start_line, start_col, end_line, end_col


def _format_code_excerpt(
    code_lines: list[str],
    start_line: int,
    start_col: int,
    end_line: int,
    end_col: int,
    truncate_context: bool = True,
) -> str:
    if not code_lines:
        return ""
    # Defensive clamp: callers that bypass _message_span may pass raw indices.
    last = len(code_lines) - 1
    start_line = max(0, min(start_line, last))
    end_line = max(start_line, min(end_line, last))

    error_code = ""
    for offset in range(-4, 0):
        if 0 <= start_line + offset <= last:
            error_code += f"{code_lines[start_line + offset]}\n"

    if start_line == end_line:
        line = code_lines[start_line]
        error_code += (
            line[:start_col]
            + "<error>"
            + line[start_col:end_col]
            + "</error>"
            + line[end_col:]
            + "\n"
        )
    else:
        error_code += (
            code_lines[start_line][:start_col]
            + "<error>"
            + code_lines[start_line][start_col:]
            + "\n"
        )
        show_line = 6
        last_context_line = end_line
        if truncate_context:
            last_context_line = min(end_line, start_line + show_line)
        for line_index in range(start_line + 1, last_context_line):
            error_code += f"{code_lines[line_index]}\n"
        if truncate_context and end_line > start_line + show_line:
            leading_spaces = len(code_lines[last_context_line - 1]) - len(
                code_lines[last_context_line - 1].lstrip(" ")
            )
            error_code += "\n" + " " * leading_spaces + "... --[Truncated]-- ...\n"
        error_code += (
            code_lines[end_line][:end_col]
            + "</error>"
            + code_lines[end_line][end_col:]
            + "\n"
        )

    if end_line + 1 < len(code_lines):
        error_code += f"{code_lines[end_line + 1]}\n"
    return error_code
