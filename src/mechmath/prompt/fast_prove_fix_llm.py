"""Prompts for LLM-generated formal proofs and quick fixes."""

LLM_FAST_PROVE_PROMPT = """You are a Lean 4 and Mathlib expert.

Your task is to produce a complete, correct, and fully typechecking proof of a Lean 4 theorem.

There is ONLY ONE theorem to prove, and it is the one appearing in `formal_statement`.

formal_statement:
{formal_statement}

### Available Information

Here are some lemmas, theorems, or definitions from Mathlib that may be useful for proving the theorem above. You can use them if needed:

{search_results}

### Mandatory Rules (Must Follow Exactly)

1. Do NOT modify the `formal_statement` in any way.
   - Do not change names, arguments, universes, implicit arguments, or formatting.
   - The theorem header must appear exactly as given in `formal_statement`.

2. The final proof MUST be complete.
   - The proof must not contain `sorry`, `admit`, `by_cases?`, `by_contra?`, or any placeholder.
   - You CANNOT use the tactic `native_decide`.
   - All goals must be fully resolved.

3. Use only Lean 4 syntax compatible with Mathlib.
   - All identifiers must exist in Mathlib.
   - The code should compile in a standard Mathlib environment.
   - If a lemma from `search_results` is used, apply it with correct arguments.

### Lean Hints:

Followings are some useful hints for Lean 4:

1. When dealing with inequalities, equalities and arithmetic operations like subtraction or division in `ℕ` (natural numbers), beware of truncation. Use `ℝ`, `ℚ` or `ℤ` when possible for arithmetic operations. Avoid using `ℕ` unless required by the theorem statement.
2. Be ESPECIALLY careful about implicit types while defining numeric literals. AVOID patterns like `0 - 1` or `1 / 2` without specifying the types.
3. ALWAYS specify types when dealing with numeric values to avoid ambiguities and unexpected behavior.
4. Use `simp only [specific_lemmas]` rather than bare `simp` to avoid unpredictable simplifications.
5. Use `rw [← lemma]` for reverse direction. When `rw` fails, try `conv => rhs; rw [lemma]` to target specific subterms. nth_rw n [lemma] to rewrite only the nth occurrence.
6. When `ring` fails on ring expressions, try `ring_nf` first to normalize, or cast to a concrete ring like `ℝ` where the tactic works better.
7. Apply `norm_num` for concrete arithmetic calculations and `norm_cast` to simplify type coercions systematically.
8. Use `by_contra h` for proof by contradiction, which introduces the negation of the goal as hypothesis `h`.
9. If you get a `no goals to be solved` error, it means that the previous tactics already solved the goal, and you can remove the subsequent tactics.
10. When proving theorems, ALWAYS write the proof in tactic mode, starting the proof with `:= by`.
11. Do NOT use `begin`, `end` blocks in your proof. This is invalid in Lean 4.

### Strategy Guidelines (Non-output)

- You may freely combine tactics (`simp`, `linarith`, `ring`, `nlinarith`, `omega`, `aesop`, etc.) and term-style proofs.
- You may introduce local `have` or `let` bindings inside the proof.
- Prefer robustness and clarity over cleverness.

### Output

- You must return EXACTLY ONE ```lean4 ``` code block.
- The code block must contain the final complete proof only.
- You must NOT include any other ```lean4``` blocks anywhere in the output.
"""  # noqa: E501


LLM_FAST_FIX_PROMPT = """# Role:
You are an expert Lean 4 developer and Mathlib contributor, specialized in debugging and repairing failing proofs.

# Task:
You are given:
1. A piece of incorrect Lean 4 code (lean_code)
2. The corresponding error messages produced by the Lean compiler

Your task is to modify the code so that it compiles successfully, while preserving the original mathematical intent as much as possible.

# Rules & Constraints:
1. Do not change the statement of the main theorem unless it is logically impossible to prove under the given assumptions.
2. Prefer minimal edits: reuse existing definitions, lemmas, and structure whenever possible.
3. Fix typical issues including (but not limited to):
   - Type mismatches
   - Missing implicit arguments
   - Incorrect lemma names or namespaces
   - Universe inconsistencies
   - Incorrect use of tactics
4. Use Mathlib idioms and standard tactics (simp, linarith, ring, aesop, nlinarith, etc.) when appropriate.
5. If the error indicates missing assumptions, add the weakest necessary hypotheses explicitly.

# Output Format:
1. Your response must contain exactly one code block with the language identifier `lean4`.
2. The code block must contain only the complete proof, with all `sorry` placeholders filled.
3. No additional text, comments, or explanations outside the code block.

# Input:

## Formal Code:
```lean4
{formal_code}
```

Error Message:
{error_message}

{search_results}
"""  # noqa: E501
