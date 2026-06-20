#!/usr/bin/env bash
# AI-MO/ProverBench number_theory subset (40 problems) on Lean v4.26.0, via OpenRouter.
# Requires:
#   - OPENROUTER_API_KEY exported (used by configs/llm/gemini.yaml)
#   - WANDB_API_KEY exported (or `wandb login` once)
#   - kimina-lean-server running on http://localhost:8088, built for Lean v4.26.0
#
# Usage:
#   bash scripts/run_proverbench_nt.sh            # all 40
#   bash scripts/run_proverbench_nt.sh 10         # first 10
#   bash scripts/run_proverbench_nt.sh 10 10      # offset=10, size=10 -> problems 11-20
#   FORCE=1 bash scripts/run_proverbench_nt.sh    # re-run even if results exist
set -euo pipefail

cd "$(dirname "$0")/.."

: "${OPENROUTER_API_KEY:?Need OPENROUTER_API_KEY env var (OpenRouter sk-or-... token)}"
if [ -z "${WANDB_API_KEY:-}" ]; then
  if ! [ -f "$HOME/.netrc" ] || ! grep -q "api.wandb.ai" "$HOME/.netrc" 2>/dev/null; then
    echo "ERROR: WANDB_API_KEY not set and no wandb login found." >&2
    echo "Either: export WANDB_API_KEY=<40-char hex>  or run: .venv/bin/wandb login" >&2
    exit 1
  fi
fi

SIZE="${1:--1}"
OFFSET="${2:-0}"
SKIP_EXISTING="true"
if [ "${FORCE:-0}" = "1" ]; then
  SKIP_EXISTING="false"
fi

if ! curl -sf -m 3 http://localhost:8088/ >/dev/null; then
  echo "ERROR: kimina-lean-server not reachable at http://localhost:8088" >&2
  echo "Rebuild for v4.26.0 then start your local kimina-lean-server." >&2
  exit 1
fi

echo "============================================================"
echo " MechMath / AI-MO/ProverBench number_theory (40 problems)"
echo "   size=${SIZE}  offset=${OFFSET}  skip_existing=${SKIP_EXISTING}"
echo "   model=google/gemini-3.1-pro-preview (OpenRouter, reasoning effort=high)"
echo "   lean=http://localhost:8088 (expect v4.26.0)"
echo "   output: output/proverbench_nt/"
echo "============================================================"

PY=".venv/bin/python"
[ -x "$PY" ] || PY="python"
exec "$PY" main.py \
  --config-name=example_proverbench_nt \
  paths.data.size="${SIZE}" \
  paths.data.offset="${OFFSET}" \
  experiment.skip_existing="${SKIP_EXISTING}"
