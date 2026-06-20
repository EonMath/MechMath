"""Per-problem token / LLM-IO / Lean-IO recorder for one run.

Calls into LLM and Lean workers route through this recorder so that each problem
gets its own subdirectory under the task's cache_dir, containing:

- ``llm_io.jsonl``   – every LLM request/response with usage info.
- ``lean_io.jsonl``  – every Lean server request/response (truncated).
- ``tokens.json``    – aggregated token usage by ``(worker, category)`` plus
                       Lean call counts.

At task end a top-level ``tokens_summary.json`` is written next to the
per-problem dirs aggregating everything.

The "current problem" is propagated through a ``ContextVar`` so worker code can
stay oblivious – it just calls ``RunRecorder.instance.record_llm(...)`` /
``record_lean(...)`` and the recorder routes the entry to the right bucket.
"""

from __future__ import annotations

import json
import os
import threading
from contextvars import ContextVar
from dataclasses import dataclass, field
from typing import Any

from loguru import logger


# Context variable carrying the current problem name. Set in main.py around each
# ProofManager.run() call so all downstream awaits (and tasks created from them)
# inherit it automatically.
current_problem_var: ContextVar[str | None] = ContextVar(
    "mechmath_current_problem", default=None
)


@dataclass
class _LLMBucket:
    calls: int = 0
    prompt_tokens: int = 0
    completion_tokens: int = 0
    cached_tokens: int = 0
    total_tokens: int = 0


@dataclass
class _ProblemStats:
    name: str
    # llm[worker][category] -> _LLMBucket
    llm: dict[str, dict[str, _LLMBucket]] = field(default_factory=dict)
    # lean[op] -> call count
    lean: dict[str, int] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "llm": {
                worker: {cat: bucket.__dict__ for cat, bucket in cats.items()}
                for worker, cats in self.llm.items()
            },
            "lean": dict(self.lean),
        }


class RunRecorder:
    """Thread-safe recorder routing LLM / Lean events to per-problem dirs."""

    _instance: "RunRecorder | None" = None

    def __init__(self, root_dir: str) -> None:
        self.root_dir = root_dir
        self._stats: dict[str, _ProblemStats] = {}
        self._lock = threading.Lock()
        os.makedirs(self.root_dir, exist_ok=True)

    # ------------- singleton plumbing ------------- #
    @classmethod
    def install(cls, root_dir: str) -> "RunRecorder":
        cls._instance = cls(root_dir)
        return cls._instance

    @classmethod
    def instance(cls) -> "RunRecorder | None":
        return cls._instance

    # ------------- helpers ------------- #
    def _bucket_dir(self, problem: str) -> str:
        d = os.path.join(self.root_dir, problem)
        os.makedirs(d, exist_ok=True)
        return d

    def _get_stats(self, problem: str) -> _ProblemStats:
        s = self._stats.get(problem)
        if s is None:
            s = _ProblemStats(name=problem)
            self._stats[problem] = s
        return s

    @staticmethod
    def _resolve_problem() -> str:
        return current_problem_var.get() or "_unscoped"

    @staticmethod
    def _shorten(value: Any, limit: int = 12000) -> Any:
        if isinstance(value, str) and len(value) > limit:
            return value[:limit] + f"... <truncated {len(value) - limit} chars>"
        if isinstance(value, list):
            return [RunRecorder._shorten(v, limit) for v in value]
        if isinstance(value, dict):
            return {k: RunRecorder._shorten(v, limit) for k, v in value.items()}
        return value

    # ------------- LLM events ------------- #
    def record_llm(
        self,
        worker: str,
        category: str,
        model: str,
        request_messages: list[dict] | str,
        response_text: str | None,
        usage: dict[str, Any] | None,
        weave_info: str = "",
        problem: str | None = None,
    ) -> None:
        prob = problem or self._resolve_problem()
        usage = usage or {}
        prompt = int(usage.get("prompt_tokens") or 0)
        completion = int(usage.get("completion_tokens") or 0)
        total = int(usage.get("total_tokens") or (prompt + completion))
        cached = 0
        details = usage.get("prompt_tokens_details") or {}
        if isinstance(details, dict):
            cached = int(details.get("cached_tokens") or 0)

        with self._lock:
            stats = self._get_stats(prob)
            bucket = stats.llm.setdefault(worker, {}).setdefault(
                category, _LLMBucket()
            )
            bucket.calls += 1
            bucket.prompt_tokens += prompt
            bucket.completion_tokens += completion
            bucket.cached_tokens += cached
            bucket.total_tokens += total

            entry = {
                "worker": worker,
                "category": category,
                "model": model,
                "weave_info": weave_info,
                "request_messages": self._shorten(
                    request_messages
                    if isinstance(request_messages, list)
                    else [{"role": "user", "content": request_messages}]
                ),
                "response": self._shorten(response_text or ""),
                "usage": dict(usage),
            }
            path = os.path.join(self._bucket_dir(prob), "llm_io.jsonl")
            with open(path, "a", encoding="utf-8") as f:
                f.write(json.dumps(entry, ensure_ascii=False) + "\n")

    # ------------- Lean events ------------- #
    def record_lean(
        self,
        op: str,
        code: str | None,
        response: Any,
        meta: dict | None = None,
        problem: str | None = None,
    ) -> None:
        prob = problem or self._resolve_problem()
        with self._lock:
            stats = self._get_stats(prob)
            stats.lean[op] = stats.lean.get(op, 0) + 1

            entry = {
                "op": op,
                "meta": meta or {},
                "code": self._shorten(code or ""),
                "response": self._shorten(response if response is not None else ""),
            }
            path = os.path.join(self._bucket_dir(prob), "lean_io.jsonl")
            with open(path, "a", encoding="utf-8") as f:
                f.write(json.dumps(entry, ensure_ascii=False, default=str) + "\n")

    # ------------- Flush ------------- #
    def flush_problem(self, problem: str) -> None:
        with self._lock:
            stats = self._stats.get(problem)
            if stats is None:
                return
            path = os.path.join(self._bucket_dir(problem), "tokens.json")
            with open(path, "w", encoding="utf-8") as f:
                json.dump(stats.to_dict(), f, ensure_ascii=False, indent=2)

    def write_summary(self) -> None:
        with self._lock:
            summary = {
                "per_problem": {k: v.to_dict() for k, v in self._stats.items()},
                "totals": self._totals(),
            }
            path = os.path.join(self.root_dir, "tokens_summary.json")
            with open(path, "w", encoding="utf-8") as f:
                json.dump(summary, f, ensure_ascii=False, indent=2)
            logger.info(f"Wrote token summary to {path}")

    def _totals(self) -> dict[str, Any]:
        totals_llm: dict[str, dict[str, _LLMBucket]] = {}
        totals_lean: dict[str, int] = {}
        for stats in self._stats.values():
            for worker, cats in stats.llm.items():
                for cat, bucket in cats.items():
                    agg = totals_llm.setdefault(worker, {}).setdefault(
                        cat, _LLMBucket()
                    )
                    agg.calls += bucket.calls
                    agg.prompt_tokens += bucket.prompt_tokens
                    agg.completion_tokens += bucket.completion_tokens
                    agg.cached_tokens += bucket.cached_tokens
                    agg.total_tokens += bucket.total_tokens
            for op, n in stats.lean.items():
                totals_lean[op] = totals_lean.get(op, 0) + n
        return {
            "llm": {
                worker: {cat: bucket.__dict__ for cat, bucket in cats.items()}
                for worker, cats in totals_llm.items()
            },
            "lean": totals_lean,
        }
