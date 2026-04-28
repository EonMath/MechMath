"""Hydra entrypoint for running the MechMath proving workflow."""

from __future__ import annotations

import asyncio
import os
import sys
from pathlib import Path

import hydra
from loguru import logger
from omegaconf import DictConfig, OmegaConf

# Add the local src layout when running `python main.py` from the repo root.
sys.path.append(str(Path(__file__).parent / "src"))

from mechmath.observability import setup_default_logging  # noqa: E402

setup_default_logging()

from mechmath.config import AppConfig  # noqa: E402
from mechmath.io import load_data  # noqa: E402
from mechmath.models import ProofFrame  # noqa: E402
from mechmath.observability import setup_logger_from_cfg  # noqa: E402
from mechmath.proof_manager import ProofManager  # noqa: E402
from mechmath.workers import (  # noqa: E402
    LeanWorker,
    ProverLLMWorker,
    ProverWorker,
    ReasonerLLMWorker,
)  # noqa: E402


@hydra.main(config_path="configs", config_name="config", version_base=None)
def main(cfg: DictConfig):
    """Main workflow: load config and initialize models and prover.

    This function loads the application's Hydra/OmegaConf configuration and
    initializes the following components from their respective configs:
      - `GeneralModel` (LLM wrapper) from `cfg.general`
      - `LeanModel` (Lean integration) from `cfg.lean` (uses `Lean4Client`)
      - `ProverModel` (LLM used for proof generation) from `cfg.prover`
    """
    # 1. Load configuration (Hydra/OmegaConf)
    cfg_dict = OmegaConf.to_container(cfg, resolve=True)
    logger.debug(f"Composed configuration: {cfg_dict}")
    try:
        validated_cfg = AppConfig(**cfg_dict)  # type: ignore
        logger.info("Configuration validation passed!")
        logger.debug(f"Validated configuration: {validated_cfg}")
    except Exception as e:
        logger.error(f"Configuration validation failed with error: {e}")
        raise e

    project_name = validated_cfg.project.get("project", "default_project")
    task_name = validated_cfg.project.get("name", "test")
    output_config = getattr(validated_cfg.paths, "output", {})
    cache_root_dir = output_config.get("root", "output/")
    cache_dir = os.path.join(cache_root_dir, task_name)
    os.makedirs(cache_dir, exist_ok=True)

    wandb_cfg = validated_cfg.logging.wandb
    if wandb_cfg.use_wandb:
        if wandb_cfg.use_charts:
            from mechmath.observability import TreeLogger

            wandb_logger = TreeLogger(
                project=project_name, name=task_name, output_dir=cache_dir
            )
        else:
            wandb_logger = None
        if wandb_cfg.use_weave:
            import weave

            weave.init(project_name=project_name)
            logger.info("Weave logging is enabled.")
        logger.info("WandB logging is enabled.")
    else:
        wandb_logger = None

    # configure logging from composed config (cfg.logging)
    try:
        setup_logger_from_cfg(validated_cfg)
    except Exception:
        logger.warning("Failed to apply logging config; using default logger.")

    seed = validated_cfg.experiment.get("seed", None)
    if seed is not None:
        logger.warning(f"You can only set seed in test mode: seed = {seed}")

    # 2. Initialize GeneralModel from config
    reasoner_llm_cfg = validated_cfg.reasonerllm
    reasoner_llm = ReasonerLLMWorker(
        base_url=getattr(reasoner_llm_cfg, "base_url", None),
        api_key=getattr(reasoner_llm_cfg, "api_key", None),
        model_name=getattr(reasoner_llm_cfg, "model_name", ""),
        async_mode=getattr(reasoner_llm_cfg, "async_mode", True),
        seed=seed,
        timeout=getattr(reasoner_llm_cfg, "timeout", 6000),
        sample_args=getattr(reasoner_llm_cfg, "sample_args", {}),
        max_retry=getattr(reasoner_llm_cfg, "max_retry", 3),
        max_request=getattr(reasoner_llm_cfg, "max_request", 10),
        weave_log=wandb_cfg.use_weave,
    )
    logger.info("Reasoner LLM Model initialized. ")

    if validated_cfg.experiment.get("formal_prove_fix", {}).get(
        "use_llm_prover", False
    ):
        prover_llm_cfg = validated_cfg.proverllm
    else:
        prover_llm_cfg = reasoner_llm_cfg
    prover_llm = ProverLLMWorker(
        base_url=getattr(prover_llm_cfg, "base_url", None),
        api_key=getattr(prover_llm_cfg, "api_key", None),
        model_name=getattr(prover_llm_cfg, "model_name", ""),
        async_mode=getattr(prover_llm_cfg, "async_mode", True),
        seed=seed,
        timeout=getattr(prover_llm_cfg, "timeout", 6000),
        sample_args=getattr(prover_llm_cfg, "sample_args", {}),
        max_retry=getattr(prover_llm_cfg, "max_retry", 3),
        max_request=getattr(prover_llm_cfg, "max_request", 10),
        weave_log=wandb_cfg.use_weave,
    )
    logger.info("Prover LLM Model initialized. ")

    # 3. Initialize Lean client and LeanModel from config
    lean_cfg = validated_cfg.lean
    lean_model = LeanWorker(
        client=None,
        base_url=getattr(lean_cfg, "base_url", ""),
        start_marker=getattr(lean_cfg, "start_marker", "```lean4"),
        end_marker=getattr(lean_cfg, "end_marker", "```"),
        weave_log=wandb_cfg.use_weave,
        infotree_type=getattr(lean_cfg, "infotree_type", None),
        max_workers=getattr(lean_cfg, "max_workers", 8),
        cache_search=getattr(lean_cfg, "cache_search", True),
    )
    logger.info("Lean Server initialized. ")

    # 4. Initialize ProverModel from config
    if validated_cfg.experiment.get("fast_prove", {}).get("use_prover", False):
        prover_cfg = validated_cfg.prover
        prover_model = ProverWorker(
            base_url=getattr(prover_cfg, "base_url", None),
            api_key=getattr(prover_cfg, "api_key", None),
            model_name=getattr(prover_cfg, "model_name", ""),
            async_mode=getattr(prover_cfg, "async_mode", False),
            seed=seed,
            timeout=getattr(prover_cfg, "timeout", 3000),
            sample_args=getattr(prover_cfg, "sample_args", {}),
            weave_log=wandb_cfg.use_weave,
        )

        logger.info("Prover Model initialized. ")
    else:
        prover_model = None
        logger.info("Prover Model is disabled. Skip the prover initialization.")

    # 5. Load data from JSONL file
    data_config = getattr(validated_cfg.paths, "data", {})
    problem_dir = data_config.get("root", "")
    problem_file = data_config.get("problems", None)
    if problem_file is None:
        proof_frames = load_data(
            file_path=None,
            file_dir=problem_dir,
            size=data_config.get("size", -1),
            default_header=data_config.get("default_header", False),
        )
    else:
        if isinstance(problem_file, str):
            file_list = [problem_file]
        elif isinstance(problem_file, list):
            file_list = problem_file
        else:
            raise ValueError("problem_file should be a string or a list of strings.")

        proof_frames = []
        for p_file in file_list:
            p_file = os.path.join(problem_dir, p_file)
            proof_frames.extend(
                load_data(
                    file_path=p_file,
                    size=data_config.get("size", -1),
                    default_header=data_config.get("default_header", False),
                )
            )

    logger.info("------Main Workflow------")

    # 6. Main workflow
    async def _run_all(pfs: list[ProofFrame]):
        tasks = []
        for pf in pfs:
            proof_manager = ProofManager(
                prover_worker=prover_model,
                lean_worker=lean_model,
                prover_llm_worker=prover_llm,
                reasoner_llm_worker=reasoner_llm,
                root_pf=pf,
                max_concurrent=validated_cfg.experiment.get("max_concurrency", 8),
                max_retry=validated_cfg.experiment.get("max_retry", 3),
                cache_dir=cache_dir,
                fast_prove=validated_cfg.experiment.get("fast_prove", {}),
                informal_prove=validated_cfg.experiment.get("informal_prove", {}),
                formal_prove_fix=validated_cfg.experiment.get("formal_prove_fix", {}),
                wandb_logger=wandb_logger,
            )
            tasks.append(asyncio.create_task(proof_manager.run()))
        try:
            results = await asyncio.gather(*tasks, return_exceptions=True)
        except asyncio.CancelledError:
            for t in tasks:
                t.cancel()
            await asyncio.gather(*tasks, return_exceptions=True)
            raise
        return results

    try:
        asyncio.run(_run_all(proof_frames))
    except KeyboardInterrupt:
        logger.warning("Interrupted by user. Exiting.")
        return


if __name__ == "__main__":
    with logger.contextualize(pf="main"):
        main()
