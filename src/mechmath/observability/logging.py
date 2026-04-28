"""Logging setup helpers for Loguru, stdlib logging, and LLM traces."""

from __future__ import annotations

import logging
import os
import re
import sys

from loguru import logger

from mechmath.config import AppConfig

LLM_MODULE_PATTERNS = [
    r"openai",
    r"httpx",
    r"httpcore",
    r"aiohttp",
    r"anthropic",
    r"cohere",
    r"llama",
    r"transformers",
    r"vllm",
    r"triton",
    r"urllib3",
    r"llm_log",
]

WANDB_MODULE_PATTERNS = [
    r"wandb",
    r"weave",
    r"httpx",
    r"httpcore",
]


def is_llm_related_module(record_name: str | None) -> bool:
    """Return whether a logger name belongs to LLM client internals."""
    if record_name is None:
        return False
    name_lower = record_name.lower()
    return any(re.search(pattern, name_lower) for pattern in LLM_MODULE_PATTERNS)


def is_weave_related_module(record_name: str | None) -> bool:
    """Return whether a logger name belongs to W&B or Weave internals."""
    if record_name is None:
        return False
    name_lower = record_name.lower()
    return any(re.search(pattern, name_lower) for pattern in WANDB_MODULE_PATTERNS)


class InterceptHandler(logging.Handler):
    """Forward stdlib logging records into Loguru."""

    def emit(self, record: logging.LogRecord) -> None:
        """Emit a stdlib record through Loguru."""
        try:
            level = logger.level(record.levelname).name
        except Exception:
            level = record.levelno
        logger_opt = logger.opt(depth=6, exception=record.exc_info)
        logger_opt.log(level, record.getMessage())


def llm_log(log_info: str) -> None:
    """Log LLM-related information at DEBUG level."""
    logger.debug(log_info)


def setup_default_logging() -> None:
    """Set a sane colorized default sink so early imports see colored output."""
    logger.remove()
    console_format = (
        "<green>{time:YYYY-MM-DD HH:mm:ss}</green> | <level>{level}</level> | {message}"
    )
    logger.add(
        sys.stdout, level="INFO", format=console_format, colorize=True, enqueue=True
    )
    logging.basicConfig(handlers=[InterceptHandler()], level=0)


def setup_logger_from_cfg(cfg: AppConfig) -> None:
    """Apply composed config (from OmegaConf/Hydra) to the global `logger`.

    This preserves colorized console output and adds optional file sinks.
    """
    logger.remove()

    log_cfg = cfg.logging.loguru
    console_level = getattr(log_cfg, "console_level", "INFO")
    console_format = getattr(
        log_cfg,
        "console_format",
        "<green>{time:YYYY-MM-DD HH:mm:ss}</green> | <level>{level}</level> | {message}",  # noqa: E501
    )
    enqueue = getattr(log_cfg, "enqueue", True)
    logger.add(
        sys.stdout,
        level=console_level,
        format=console_format,
        colorize=True,
        enqueue=enqueue,
        filter=lambda record: (
            not (
                is_weave_related_module(record["name"])
                or is_weave_related_module(record["function"])
            )
        ),
    )

    file_cfg = getattr(log_cfg, "file", {})
    project_name = cfg.project.get("name", "app")
    log_dir = file_cfg.get("path", "logs/")
    log_dir = os.path.join(log_dir, project_name)
    os.makedirs(log_dir, exist_ok=True)
    file_sink = os.path.join(log_dir, f"{project_name}.log")
    file_sink_llm = os.path.join(log_dir, f"{project_name}_llm.log")

    if file_cfg.get("file_log", False):
        logger.add(
            file_sink,
            format=file_cfg.get(
                "file_format", "{time:YYYY-MM-DD HH:mm:ss} | {level} | {message}"
            ),
            level=file_cfg.get("file_level", "DEBUG"),
            rotation=file_cfg.get("rotation", None),
            retention=file_cfg.get("retention", None),
            compression=file_cfg.get("compression", None),
            enqueue=enqueue,
            filter=lambda record: (
                not (
                    is_llm_related_module(record["name"])
                    or is_llm_related_module(record["function"])
                )
            ),
        )

    if cfg.experiment.get("cache_llm_results", True):
        logger.add(
            file_sink_llm,
            format=file_cfg.get(
                "file_format", "{time:YYYY-MM-DD HH:mm:ss} | {level} | {message}"
            ),
            level=file_cfg.get("file_level", "DEBUG"),
            rotation=file_cfg.get("rotation", None),
            retention=file_cfg.get("retention", None),
            compression=file_cfg.get("compression", None),
            enqueue=enqueue,
            filter=lambda record: (
                is_llm_related_module(record["name"])
                or is_llm_related_module(record["function"])
            ),
        )

    # Route stdlib logging to loguru so third-party libs also benefit from coloring
    logging.getLogger().handlers = []
    logging.basicConfig(handlers=[InterceptHandler()], level=logging.NOTSET, force=True)
    logger.configure(extra={"pf": "main"})
    logger.info("Logging configured from config.")
