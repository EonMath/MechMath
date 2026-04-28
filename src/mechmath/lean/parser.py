"""Lightweight Lean code parser used by the sorrifier."""

from __future__ import annotations

import re
from typing import Any

DOT_KEYS = [".", "·"]


def get_indent(line: str) -> int:
    """Return the leading-space indentation of a line."""
    return len(line) - len(line.lstrip(" "))


class LeanCodeParser:
    """Parse Lean source into cleaned lines and declaration blocks."""

    def __init__(self, code: str):
        """Create a parser for a Lean source string."""
        self.original_code = code
        self.original_lines = code.splitlines()
        self.cleaned_lines = self.strip_comments_and_blank_lines(code)
        self.cleaned_code = "\n".join(self.cleaned_lines)

    def formatting(self, code: str) -> str:
        """Format the code by adding spaces around operators."""
        ret = re.sub(r":=", " := ", code, flags=re.DOTALL)
        ret = re.sub(r"  :=", " :=", ret, flags=re.DOTALL)
        ret = re.sub(r":=  ", ":= ", ret, flags=re.DOTALL)
        return re.sub(r":= \n", ":=\n", ret, flags=re.DOTALL)

    def strip_brackets(self, code: str) -> str:
        """Remove simple bracketed expressions from a code fragment."""
        pattern = r"\([^()]*?\)|{[^{}]*?}|\[[^\[\]]*?\]"
        return re.sub(pattern, "", code)

    def strip_comments_and_blank_lines(self, code: str) -> list[str]:
        """Remove comments, blank lines, and normalize dotted tactic bullets."""
        cleaned = []
        tmp_code = re.sub(r"/-.*?(--/|-/)", "", code, flags=re.DOTALL)
        tmp_code = self.formatting(tmp_code)
        for line in tmp_code.splitlines():
            stripped_line = re.split(r"--", line, maxsplit=1)[0].rstrip()
            if not stripped_line.strip():
                continue
            noind_stripped = stripped_line.lstrip()
            if noind_stripped.startswith((". ", "· ")):
                indent = len(stripped_line) - len(noind_stripped)
                dot_line = " " * indent + "."
                rest_line = " " * (indent + 2) + noind_stripped[2:]
                cleaned.append(dot_line)
                if rest_line.strip():
                    cleaned.append(rest_line)
            else:
                cleaned.append(stripped_line)
        return cleaned

    def extract_headers(self) -> dict:
        """Each import and opens should only in one line.

        out:
        {
            "import_list": ["Mathlib", "Aesop"],
            "open_list": ["Nat", "Real", "Polynomial"],
            "set_option_list": ["set_option maxHeartbeats 0"]
        }
        """
        import_list: list[str] = []
        open_list: list[str] = []
        set_option_list: list[str] = []
        import_lines: list[str] = []
        open_lines: list[str] = []
        set_option_lines: list[str] = []
        for line in self.cleaned_lines:
            tokens = line.split()
            key = tokens[0]
            if key == "import":
                import_list.extend(tokens[1:])
                import_lines.append(line)
            elif key == "open":
                open_list.extend(tokens[1:])
                open_lines.append(line)
            elif key == "set_option":
                set_option_list.append(line)
                set_option_lines.append(line)
        if "scoped" in open_list:
            open_list.remove("scoped")
        return {
            "import_list": import_list,
            "open_list": open_list,
            "set_option_list": set_option_list,
            "import_lines": import_lines,
            "open_lines": open_lines,
            "set_option_lines": set_option_lines,
        }

    def remove_header(self) -> str:
        """Return code without imports, open commands, and set options."""
        new_lines = []
        for line in self.cleaned_lines:
            tokens = line.split()
            key = tokens[0]
            if key != "import" and key != "open" and key != "set_option":
                new_lines.append(line)

        return "\n".join(new_lines)

    def extract_other(
        self,
        keys: list[str] | None = None,
        except_line_prefix_list: list[str] | None = None,
    ) -> str:
        """Extract non-declaration code outside theorem or lemma blocks."""
        if keys is None:
            keys = ["theorem", "lemma"]

        if except_line_prefix_list is None:
            except_line_prefix_list = ["import", "open", "set_option"]

        blocks = self.extract_all_blocks(
            keys=keys,
            allow_overlap=False,
        )

        if not blocks:
            selected_lines = self.cleaned_lines
        else:
            in_block_ranges = sorted(
                [(block["start"], block["end"]) for block in blocks],
            )
            selected_lines = []
            current_bid = 0
            for lid, line in enumerate(self.cleaned_lines):
                while (
                    current_bid < len(in_block_ranges)
                    and lid > in_block_ranges[current_bid][1]
                ):
                    current_bid += 1

                is_in_block = False
                if current_bid < len(in_block_ranges):
                    block_start, block_end = in_block_ranges[current_bid]
                    if block_start <= lid <= block_end:
                        is_in_block = True
                if not is_in_block:
                    selected_lines.append(line)

        return "\n".join(
            [
                line
                for line in selected_lines
                if not any(
                    line.strip().startswith(prefix)
                    for prefix in except_line_prefix_list
                )
            ],
        ).strip()

    @staticmethod
    def extract_name_from_code(code: str, key: str, default: str = "this") -> str:
        """Extract a declaration name after a Lean keyword.

        Examples:
        'key v1 : xxx'         ->      'v1'
        'key : xxx'            ->      'this'
        'key := xxx'           ->      'this'
        'key t1 (x : T) : ...' ->      't1'
        'key (x : T) : ...'    ->      'this'.
        """
        code = code.strip()
        if not code.startswith(f"{key} "):
            return ""

        rest = code[len(key) :].strip()

        # Use tuple for multiple startswith checks
        if rest.startswith((":", "(", ":=")):
            return default

        match = re.match(r"^([^ :\{\[\(]+)", rest)
        if match:
            return match.group(1)

        return ""

    @staticmethod
    def get_all_theorem_names(code: str) -> list[str]:
        """Get all theorem names from the code."""
        p = LeanCodeParser(code)
        blocks = p.extract_all_blocks(keys=["theorem", "lemma"])
        return [block["info"]["name"] for block in blocks]

    @staticmethod
    def get_theorem_name(code: str, default: str = "this") -> str | None:
        """Extract the theorem or lemma name from a declaration.

        Examples:
        'theorem v1 : xxx'         ->      'v1'
        'theorem : xxx'            ->      'this'
        'theorem := xxx'           ->      'this'
        'theorem t1 (x : T) : ...' ->      't1'.
        """
        assert code.startswith(
            ("theorem", "lemma"),
        ), f"code must start with 'theorem' or 'lemma', but got {code}"
        if code.startswith("theorem"):
            return LeanCodeParser.extract_name_from_code(code, "theorem", default)
        return LeanCodeParser.extract_name_from_code(code, "lemma", default)

    def extract_statement_and_proof_from_code(
        self,
        code: str,
    ) -> tuple[str, str] | None:
        """Split a Lean declaration into statement and proof.

        Example:
        'have : 1 + 1 = 2 := by sorry'      ->      ('have : 1 + 1 = 2', 'by sorry').
        """
        if ":=" not in code:
            return None
        parts = code.split(":=", maxsplit=1)
        statement = parts[0].strip()
        proof = parts[1].strip() if len(parts) == 2 else ""
        return (statement, proof)

    def parse_block(self, lines: list[str], key: str):
        """Parse one cleaned Lean declaration or tactic block."""
        raw = "\n".join(lines)

        statement_len = 0
        for line in lines:
            statement_len += 1
            if ":=" in line:
                break

        if key in DOT_KEYS:
            name = "."

            statement = "."
            proof = raw.lstrip()[1:].lstrip()

        else:
            name = self.extract_name_from_code(lines[0], key=key)

            statement, proof = self.extract_statement_and_proof_from_code(raw) or (
                "",
                "",
            )

        with_sorry = "sorry" in raw.split()

        proof_style = (
            "tactic"
            if proof.startswith("by")
            else ("dot_block" if key in DOT_KEYS else ("term" if proof else "unknown"))
        )

        cleaned_raw_proof = re.sub(r"^[^\n]*", "", proof, count=1)
        cleaned_raw_proof = re.sub(
            r"^(?:\s*\n)+",
            "",
            cleaned_raw_proof,
            count=1,
        )
        inner_indent = len(cleaned_raw_proof) - len(cleaned_raw_proof.lstrip())
        if inner_indent <= 0:
            inner_indent = get_indent(lines[0]) + 2

        return {
            "name": name,
            "statement": statement,
            "statement_length": statement_len,
            "proof": proof,
            "with_sorry": with_sorry,
            "proof_style": proof_style,
            "inner_indent": inner_indent,
        }

    def get_block_from_lid(
        self,
        start_line_index: int,
        keys: list[str] | None = None,
    ) -> dict[str, Any] | None:
        """Return the declaration block that starts at a cleaned line index."""
        if keys is None:
            keys = ["theorem"]

        if start_line_index >= len(self.cleaned_lines):
            return None

        start_line = self.cleaned_lines[start_line_index]
        key = start_line.split()[0]
        if key not in keys:
            return None

        start_indent = get_indent(start_line)
        block_lines = [start_line]
        i = start_line_index + 1
        while i < len(self.cleaned_lines):
            line = self.cleaned_lines[i]
            line_indent = get_indent(line)
            if line_indent > start_indent:
                block_lines.append(line)
                i += 1
            elif not line.strip():
                i += 1
            elif line_indent == start_indent:
                if key in DOT_KEYS:
                    break
                # in case someone wrote the statement in multiple line and didn't indent
                if ":=" not in self.strip_brackets("\n".join(block_lines)):
                    block_lines.append(line)
                    i += 1
                else:
                    break
            else:
                break

        info = self.parse_block(block_lines, key=key)

        return {
            "start": start_line_index + 1,
            "end": i,
            "lines": block_lines,
            "indent": start_indent,
            "key": key,
            "info": info,
        }

    def count_import_line_num(self):
        """Count leading Lean import lines in the cleaned source."""
        i = 0
        for line in self.cleaned_lines:
            if line.startswith("import "):
                i += 1

        return i

    def extract_all_blocks(
        self,
        keys: list[str] | None = None,
        allow_overlap: bool = True,
        min_proof_lines: int = 0,
        max_proof_lines: int = 10000,
    ) -> Any:
        """Extract all blocks from the code."""
        if keys is None:
            keys = ["theorem"]

        blocks = []
        i = 0
        while i < len(self.cleaned_lines):
            block = self.get_block_from_lid(i, keys=keys)

            if (
                block
                and min_proof_lines
                <= len(block["info"]["proof"].splitlines())
                <= max_proof_lines
            ):
                blocks.append(block)
                if not allow_overlap:
                    i = block["end"]
            i += 1
        return blocks
