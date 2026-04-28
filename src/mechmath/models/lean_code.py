"""Lean source container with lightweight header and theorem parsing."""

from __future__ import annotations

import re


class LeanCode:
    """Store Lean code and lazily split it into header and theorem body."""

    def __init__(
        self,
        code: str = "",
        header: str = "",
        processed: bool = False,
        preset_header: bool = True,
    ) -> None:
        """Create a Lean code container."""
        self._code: str = code
        self._header: str = header
        self._name = ""
        self._processed = processed
        self._preset_header = preset_header

        if len(code.strip()) > 0 and not processed:
            self._processing(code)
            self._processed = True

    def _processing(self, code) -> None:
        cleaned_lines = self._strip_comments_and_blank_lines(code)
        cleaned_header, cleaned_code = self._remove_header_no_def(cleaned_lines)
        self._header = (
            cleaned_header.strip() if not self._preset_header else self._header
        )
        self._code = cleaned_code.strip()

    def _formatting(self, code: str, keys: list[str] | None = None) -> str:
        """Format the code by adding spaces around operators."""
        if keys is None:
            keys = [":="]
        ret = re.sub(r":=", " := ", code, flags=re.DOTALL)
        ret = re.sub(r"  :=", " :=", ret, flags=re.DOTALL)
        ret = re.sub(r":=  ", ":= ", ret, flags=re.DOTALL)
        ret = re.sub(r":= \n", ":=\n", ret, flags=re.DOTALL)
        return ret

    def _strip_comments_and_blank_lines(self, code: str) -> list[str]:
        cleaned = []
        tmp_code = re.sub(r"/-.*?(--/|-/)", "", code, flags=re.DOTALL)
        tmp_code = self._formatting(tmp_code)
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

    def _remove_header(self, lines: list[str]) -> str:
        new_lines = []
        for line in lines:
            tokens = line.split()
            key = tokens[0]
            if key != "import" and key != "open" and key != "set_option":
                new_lines.append(line)

        theorem_noheader = "\n".join(new_lines)

        return theorem_noheader

    def _remove_header_no_def(self, lines: list[str]) -> tuple[str, str]:
        theorem_type = ""

        for line in lines:
            if line.startswith("lemma"):
                theorem_type = "lemma"
                self._name = line.split()[1]
            if line.startswith("theorem"):
                theorem_type = "theorem"
                self._name = line.split()[1]

        if not theorem_type:
            return "", ""

        code = "\n".join(lines)
        theorem_parts = code.split(theorem_type)
        header = ""
        main_theorem_noheader = theorem_type
        for idx, part in enumerate(theorem_parts):
            if idx == 0:
                header = part
            else:
                main_theorem_noheader += part
        return header, main_theorem_noheader

    @property
    def code(self) -> str:
        """Return the full Lean code including the header."""
        if not self._processed:
            self._processing(self._code)
            self._processed = True
        return self._header + "\n\n" + self._code

    @property
    def header(self) -> str:
        """Return the extracted or preset Lean header."""
        if not self._processed:
            self._processing(self._code)
            self._processed = True
        return self._header

    @property
    def name(self) -> str:
        """Return the parsed theorem or lemma name."""
        if not self._processed:
            self._processing(self._code)
            self._processed = True
        return self._name

    @property
    def code_no_header(self) -> str:
        """Return the main Lean declaration without imports or open commands."""
        if not self._processed:
            self._processing(self._code)
            self._processed = True
        return self._code

    @code.setter
    def code(self, new_code: str) -> None:
        try:
            self._processing(new_code)
            self._processed = True
        except Exception:
            self._code = ""
            self._processed = False

    @header.setter
    def header(self, new_header: str) -> None:
        self._header = new_header

    def __repr__(self) -> str:
        """Return the full Lean code for display."""
        return self.code

    def __copy__(self) -> LeanCode:
        """Return a shallow copy preserving parsed code and header."""
        if not self._processed:
            self._processing(self._code)
            self._processed = True
        return LeanCode(code=self._code, header=self._header, processed=True)

    def check_empty(self) -> bool:
        """Return whether the parsed Lean body is empty."""
        if not self._processed:
            self._processing(self._code)
            self._processed = True
        return len(self._code.strip()) == 0

    def remove_sorry(self, text: str) -> str:
        """Remove `sorry` tokens from a string."""
        return text.replace("sorry", "").strip()
