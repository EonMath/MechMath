"""Prompt templates used by theorem-proving workers."""

# Add prompt here

# 1. Fast prove
# Prompt for quick proof generation and fixing
# 3. Formal prove fix
# Prompt for assessing formal proofs
from mechmath.prompt.assess_formal_proof import COMMENT_PROMPT

# 4. Subgoal extraction and assessment
# Prompt for extracting and assessing subgoals
from mechmath.prompt.extract_subgoals import (
    ASSESS_SUBGOALS_PROMPT,
    EXTRACT_SUBGOALS_PROMPT,
    REFINE_SUBGOALS_PROMPT,
)
from mechmath.prompt.fast_prove_fix import FAST_PROVE_PROMPT
from mechmath.prompt.fast_prove_fix_llm import (
    LLM_FAST_FIX_PROMPT,
    LLM_FAST_PROVE_PROMPT,
)

# Prompt for the prover LLM for formal proof generation and fixing
from mechmath.prompt.formal_prove_fix import (
    FORMAL_FIX_PROMPT,
    FORMAL_PROVE_FIX_SYSTEM_PROMPT,
    FORMAL_PROVE_PROMPT,
)

# 2. Informal prove
# Prompt for the reasoner LLM to generate informal proofs and assess them
from mechmath.prompt.informal_prove_assess import (
    INFORMAL_SOLUTION_PROMPT,
    REFINEMENT_PROMPT,
    VERIFY_PROMPT,
)

DEFAULT_PROMPT = "{}"
SYSTEM_GENERAL_PROMPT = "You are a helpful assistant specialized in mathematical reasoning and proof generation."  # noqa: E501
SYSTEM_PROVER_PROMPT = "You are an expert theorem prover specializing in formal proofs."

__all__ = [
    "ASSESS_SUBGOALS_PROMPT",
    "COMMENT_PROMPT",
    "DEFAULT_PROMPT",
    "EXTRACT_SUBGOALS_PROMPT",
    "FAST_PROVE_PROMPT",
    "FORMAL_FIX_PROMPT",
    "FORMAL_PROVE_FIX_SYSTEM_PROMPT",
    "FORMAL_PROVE_PROMPT",
    "INFORMAL_SOLUTION_PROMPT",
    "LLM_FAST_FIX_PROMPT",
    "LLM_FAST_PROVE_PROMPT",
    "REFINEMENT_PROMPT",
    "REFINE_SUBGOALS_PROMPT",
    "SYSTEM_GENERAL_PROMPT",
    "SYSTEM_PROVER_PROMPT",
    "VERIFY_PROMPT",
]
