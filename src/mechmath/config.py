"""Dataclass-backed application configuration schema."""

from dataclasses import dataclass, field
from typing import Any


@dataclass
class PathsConfig:
    """路径配置，与paths.yaml对应."""

    data: dict = field(
        default_factory=lambda: {
            "root": "data/",
            "problems": "minif2f_test.jsonl",
            "size": 2,
            "offset": 0,
            "default_header": True,
        }
    )
    output: str = "output/"


@dataclass
class LoguruConfig:
    """Loguru console and file logging settings."""

    console_level: str = "INFO"
    console_format: str = "<green>{time:YYYY-MM-DD HH:mm:ss}</green> | <level>{level}</level> | <cyan>{name:15.15}:{line:4}</cyan> | <magenta>{extra[pf]}</magenta> | {message}"  # noqa: E501
    file: dict = field(
        default_factory=lambda: {
            "file_log": True,
            "file_level": "DEBUG",
            "file_format": "{time:YYYY-MM-DD HH:mm:ss} | {level} | {name}:{line} | [{extra[pf]}] | {message}",  # noqa: E501
            "path": "logs/",
            "rotation": "10 MB",
            "retention": "7 days",
            "compression": "zip",
        }
    )
    enabled: bool = True
    # loguru-specific convenience fields
    enqueue: bool | None = True


@dataclass
class WandbConfig:
    """Weights & Biases and Weave logging settings."""

    use_wandb: bool = False
    use_charts: bool = False
    use_weave: bool = False
    cache_proofs: bool = False


@dataclass
class LoggingConfig:
    """Combined observability configuration."""

    loguru: LoguruConfig = field(default_factory=lambda: LoguruConfig())
    wandb: WandbConfig = field(default_factory=lambda: WandbConfig())


@dataclass
class LeanConfig:
    """Configuration for Lean integration and verification helpers.

    These settings are consumed by `mechmath.lean` and control how code
    blocks are extracted and how verification is invoked.
    """

    start_marker: str = "```lean4"
    end_marker: str = "```"
    infotree_type: str | None = None
    max_workers: int = 8
    # Optional Lean server/client connection settings
    base_url: str | None = None
    cache_search: bool = True
    # Future fields: binary path, version, timeouts, etc.


@dataclass
class ProverLLMConfig:
    """Configuration for the remote/general LLM-backed model wrapper.

    These fields are consumed by the LLM worker and
    control connection, model selection and basic runtime parameters.
    """

    base_url: str | None = "https://api.deepseek.com"
    api_key: str | None = None
    api_key_env: str | None = None
    model_name: str = "deepseek-reasoner"
    async_mode: bool = True
    timeout: int = 6000
    system_prompt: str | None = None
    max_retry: int = 3
    max_request: int = 10
    sample_args: dict[str, Any] = field(
        default_factory=lambda: {
            "temperature": 1.0,
            "max_tokens": 64000,
        }
    )


@dataclass
class ReasonerLLMConfig:
    """Configuration for the remote/general LLM-backed model wrapper.

    These fields are consumed by the LLM worker and
    control connection, model selection and basic runtime parameters.
    """

    base_url: str | None = "https://api.deepseek.com"
    api_key: str | None = None
    api_key_env: str | None = None
    model_name: str = "deepseek-reasoner"
    async_mode: bool = True
    timeout: int = 6000
    system_prompt: str | None = None
    max_retry: int = 3
    max_request: int = 10
    sample_args: dict[str, Any] = field(
        default_factory=lambda: {
            "temperature": 1.0,
            "max_tokens": 64000,
        }
    )


@dataclass
class ProverModelConfig:
    """Configuration for the ProverModel (LLM used for generating proofs).

    These settings are consumed by `mechmath.workers.prover` and control
    the remote connection and model selection for proof generation.
    """

    base_url: str | None = ""
    api_key: str | None = "Empty"
    model_name: str = ""
    async_mode: bool = True
    timeout: int = 6000
    system_prompt: str | None = None
    sample_args: dict[str, Any] = field(
        default_factory=lambda: {
            "temperature": 1.0,
            "max_tokens": 32000,
        }
    )


@dataclass
class AppConfig:
    """Top-level application configuration."""

    project: dict[str, Any] = field(
        default_factory=lambda: {
            "name": "theorem-proving-workflow",
            "project": "AI Theorem Prover",
            "description": "Automated theorem proving workflow system",
        }
    )
    experiment: dict[str, Any] = field(
        default_factory=lambda: {
            "max_concurrency": 4,
            "max_retry": 10,
            "fast_prove": {
                "use_prover": True,
                "prover_n": 2,
                "llm_n": 2,
                "error_fix": -1,
            },
            "informal_prove": {
                "allow_failed": True,
                "assess_n": 2,
            },
            "formal_prove_fix": {
                "use_llm_prover": True,
                "search_n": 5,
                "error_fix": -1,
            },
            "seed": None,
            "cache_prover_results": True,
            "cache_llm_results": True,
        }
    )

    # 子配置
    logging: LoggingConfig = field(default_factory=lambda: LoggingConfig())
    paths: PathsConfig = field(default_factory=lambda: PathsConfig())
    lean: "LeanConfig" = field(default_factory=lambda: LeanConfig())
    proverllm: "ProverLLMConfig" = field(default_factory=lambda: ProverLLMConfig())
    reasonerllm: "ReasonerLLMConfig" = field(
        default_factory=lambda: ReasonerLLMConfig()
    )
    prover: "ProverModelConfig" = field(default_factory=lambda: ProverModelConfig())

    def __post_init__(self):
        """Normalize nested dictionaries into typed dataclass instances."""
        if hasattr(self, "logging") and isinstance(self.logging, dict):
            self.logging = LoggingConfig(**self.logging)
            self.logging.loguru = LoguruConfig(**self.logging.loguru)  # type: ignore
            self.logging.wandb = WandbConfig(**self.logging.wandb)  # type: ignore
        if hasattr(self, "paths") and isinstance(self.paths, dict):
            self.paths = PathsConfig(**self.paths)
        if hasattr(self, "lean") and isinstance(self.lean, dict):
            self.lean = LeanConfig(**self.lean)
        if hasattr(self, "proverllm") and isinstance(self.proverllm, dict):
            self.proverllm = ProverLLMConfig(**self.proverllm)
        if hasattr(self, "reasonerllm") and isinstance(self.reasonerllm, dict):
            self.reasonerllm = ReasonerLLMConfig(**self.reasonerllm)
        if hasattr(self, "prover") and isinstance(self.prover, dict):
            self.prover = ProverModelConfig(**self.prover)

    def _process_dict_field(self, d: dict[str, Any], indent: int = 2) -> str:
        result = ""
        for key, value in d.items():
            if isinstance(value, dict):
                result += f"{' ' * indent}{key}:\n"
                result += self._process_dict_field(value, indent=indent + 2)
            else:
                result += f"{' ' * indent}{key}: {value}\n"
        return result

    def __repr__(self) -> str:
        """Return a readable nested configuration dump."""
        config_str = "Configuration:\n"
        for field_name, field_value in self.__dict__.items():
            if isinstance(field_value, dict):
                config_str += f"\n{field_name}:\n"
                config_str += self._process_dict_field(field_value, indent=2)
            elif isinstance(
                field_value,
                (
                    PathsConfig,
                    LeanConfig,
                    ProverLLMConfig,
                    ProverModelConfig,
                    ReasonerLLMConfig,
                ),
            ):
                config_str += f"\n{field_name}:\n"
                config_str += self._process_dict_field(field_value.__dict__, indent=2)
            elif isinstance(field_value, LoggingConfig):
                config_str += f"\n{field_name}:\n"
                config_str += "  loguru:\n"
                config_str += self._process_dict_field(
                    field_value.loguru.__dict__, indent=4
                )
                config_str += "  wandb:\n"
                config_str += self._process_dict_field(
                    field_value.wandb.__dict__, indent=4
                )
        return config_str
