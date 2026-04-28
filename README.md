# MechMath

MechMath is an automated theorem proving workflow for Lean 4. It turns an
informal mathematical solution into a checked Lean proof, uses Lean feedback to
repair failed attempts, and decomposes hard proof states into smaller verified
subgoals.

The accompanying paper refers to the workflow as **Mechanic**. This repository
uses **MechMath** as the project name.

<p align="center">
  <img src="assets/workflow.png" alt="MechMath workflow" width="90%">
</p>

## Overview

Large language models can often sketch plausible mathematical arguments, but
full Lean formalization remains brittle. A single failed proof block can hide
many independent subgoals, and repeatedly asking a model to fix the whole file
usually gives it a growing, noisy context.

MechMath follows a sorry-driven decomposition strategy:

1. Generate and refine an informal solution.
2. Translate the solution into Lean and repair it with Lean feedback.
3. When direct repair fails, replace failing proof blocks with `sorry` to keep
   the verified proof skeleton.
4. Extract the remaining tactic states as clean subproblems.
5. Solve subproblems recursively and assemble the final proof.

This keeps successfully verified structure intact while giving the model smaller
and more precise proof obligations.

## Main Components

- **Reasoner**: generates informal proof sketches and derives useful premises
  from Lean tactic states.
- **Verifier**: checks informal reasoning quality and validates whether formal
  subgoals match the intended theorem.
- **Prover**: writes Lean proofs and revises them using compiler feedback.
- **Sorrifier**: localizes failures by replacing invalid proof blocks with
  `sorry`, then extracts unresolved subgoals from the resulting Lean state.
- **Lean tooling**: runs Lean, captures diagnostics, and queries premise-search
  backends such as LeanSearch, LeanStateSearch, LeanExplore, LeanDex, and
  Loogle.
- **Workers**: coordinate theorem-level and Lean-subgoal solving jobs.

## Repository Layout

```text
.
├── configs/              # Hydra configuration examples and provider templates
├── data/                 # Input datasets and Lean benchmark files
├── main.py               # CLI entry point
├── scripts/              # Utility scripts
└── src/mechmath/         # Python package
    ├── config.py         # Shared configuration schema
    ├── data/             # Problem loading and dataset abstractions
    ├── io/               # Logging, output, and result persistence
    ├── lean/             # Lean execution, diagnostics, search, and sorrification
    ├── models/           # LLM clients and message helpers
    ├── proof/            # Proof state and frame orchestration
    ├── utils.py          # Small shared helpers
    └── workers/          # High-level solving workflows
```

## Installation

MechMath is managed with `uv`.

```bash
uv sync
```

Lean-facing workflows also need a working Lean 4 environment and, depending on
the selected configuration, a Lean server compatible with
`configs/lean/lean_server.yaml`.

## Configuration

The default configuration is `configs/config.yaml`. It is intentionally sanitized
for public use:

- API keys are set to `null` or local placeholder values.
- Weights & Biases / Weave logging is disabled by default.
- Model provider examples live under `configs/llm/`.
- Only minimal runnable examples are kept at the top level of `configs/`.

Before running a real experiment, set provider credentials through your local
environment or private Hydra overrides instead of committing secrets into
configuration files.

## Running

Show the available CLI options:

```bash
uv run python main.py --help
```

Run the JSONL example configuration:

```bash
uv run python main.py --config-name=example_jsonl
```

Run the Lean-file example configuration:

```bash
uv run python main.py --config-name=example_lean
```

Override model settings from the command line:

```bash
uv run python main.py --config-name=example_jsonl llm=gpt-codex llm.api_key="$OPENAI_API_KEY"
```

## Data

JSONL datasets are loaded from `data/` and should contain one problem per line.
Lean benchmark files are organized by benchmark directory, for example
`data/Putnam2025/` and `data/IMO2025/`.

The examples currently use:

- `data/minif2f_test.jsonl` for JSONL input.
- `data/Putnam2025/putnam_2025_a1.lean` for Lean-file input.

## Formalized Results

The repository includes Lean proofs completed by MechMath for recent olympiad
and competition benchmarks:

- [IMO 2025 formal proofs](assets/results/IMO2025/)
- [Putnam 2025 formal proofs](assets/results/Putnam2025/)

These files record the final formalized proofs produced by the workflow and can
be inspected as standalone Lean artifacts.

## Outputs

Runtime outputs are written under the configured output directory. Logging and
result persistence are handled by `src/mechmath/io/`, while proof-local state is
kept in `src/mechmath/proof/`.
