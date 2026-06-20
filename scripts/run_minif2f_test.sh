#!/usr/bin/env bash
# MechMath on miniF2F test (244 problems) via OpenRouter.
# Requires:
#   - OPENROUTER_API_KEY exported (used by configs/llm/gemini.yaml)
#   - WANDB_API_KEY exported (or `wandb login` once)
#   - kimina-lean-server running on http://localhost:8088
#
# Usage:
#   bash scripts/run_minif2f_test.sh            # first 10 (config default)
#   bash scripts/run_minif2f_test.sh 50         # first 50
#   bash scripts/run_minif2f_test.sh 50 10      # offset=10, size=50 -> problems 11-60
#   bash scripts/run_minif2f_test.sh -1         # all 244
#   FORCE=1 bash scripts/run_minif2f_test.sh    # re-run even if results exist
set -euo pipefail

cd "$(dirname "$0")/.."

: "${OPENROUTER_API_KEY:?Need OPENROUTER_API_KEY env var (OpenRouter sk-or-... token)}"
if [ -z "${WANDB_API_KEY:-}" ]; then
  if ! [ -f "$HOME/.netrc" ] || ! grep -q "api.wandb.ai" "$HOME/.netrc" 2>/dev/null; then
    echo "ERROR: WANDB_API_KEY not set and no wandb login found." >&2
    echo "Either: export WANDB_API_KEY=<40-char hex from https://wandb.ai/authorize>" >&2
    echo "Or run once: .venv/bin/wandb login" >&2
    exit 1
  fi
fi

SIZE="${1:-10}"
OFFSET="${2:-0}"
SKIP_EXISTING="true"
if [ "${FORCE:-0}" = "1" ]; then
  SKIP_EXISTING="false"
fi

if ! curl -sf -m 3 http://localhost:8088/ >/dev/null; then
  echo "ERROR: kimina-lean-server not reachable at http://localhost:8088" >&2
  echo "Start your local kimina-lean-server first (see its start_server.sh)." >&2
  exit 1
fi

echo "============================================================"
echo " MechMath / miniF2F test"
echo "   size=${SIZE}  offset=${OFFSET}  skip_existing=${SKIP_EXISTING}"
echo "   model=google/gemini-3.1-pro-preview (OpenRouter)"
echo "   lean=http://localhost:8088"
echo "============================================================"

PY=".venv/bin/python"
[ -x "$PY" ] || PY="python"
exec "$PY" main.py \
  --config-name=example_minif2f_test \
  paths.data.size="${SIZE}" \
  paths.data.offset="${OFFSET}" \
  experiment.skip_existing="${SKIP_EXISTING}"
