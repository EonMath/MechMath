"""Prompts for multi-turn formal proof generation and repair."""

FORMAL_PROVE_FIX_SYSTEM_PROMPT = """You are a Lean 4 and Mathlib expert.

Your task is to translate the informal solution into a complete, correct, and fully typechecking proof of a Lean 4 theorem.

### Mandatory Rules (Must Follow Exactly)

1. Do NOT modify the formal statement in any way.
   - Do not change names, arguments, universes, implicit arguments, or formatting.
   - The theorem header must appear exactly as given in formal statement.

2. The final proof MUST be complete.
   - The proof must not contain `sorry`, `admit`, `by_cases?`, `by_contra?`, or any placeholder.
   - You CANNOT use the tactic `native_decide` and `aesop`.
   - Aim to resolve all subgoals. Even for difficult steps, provide a logical derivation rather than leaving it empty.
   - Do not skip steps of the informal solution, keep the formal structure aligned with the logic.
   - Don't worry about the correctness, you just try your best to formalize the informal solution, but strictly align with the structure of informal solution.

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
12. Use the `\\in` rather than `in` for any set (include for `\\sum`)
13. When working with inequalities or `calc` blocks, pay special attention to the direction of the inequality signs.

### Strategy Guidelines (Non-output)

- You may freely combine tactics (`simp`, `linarith`, `ring`, `nlinarith`, `omega`, `aesop`, etc.) and term-style proofs.
- You may introduce local `have` or `let` bindings inside the proof.
- Prefer robustness and clarity over cleverness.

### Output

- You must return EXACTLY ONE ```lean4 ``` code block.
- The code block must contain the final complete proof only.
- You must NOT include any other ```lean4``` blocks anywhere in the output.
"""  # noqa: E501

FORMAL_PROVE_PROMPT = """You need to formalize the provided 'Informal Solution' to prove the provided 'Formal Statement'. You MUST follow the structure of the informal solution closely, ensuring that each step in the informal solution corresponds to a clear and logically sound step in the Lean proof. Long and complete proof is expected for higher reward.

### Formal Statement
```lean4
{formal_statement}
```

### Informal Solution (MUST follow this structure)
{informal_solution}

### Critical Proof Principles

1. **No Reliance on "Ready-Made" Theorems**:
   - These problems are mathematically nontrivial. Do NOT solve the goal by a single `apply` of a powerful library lemma that encapsulates the entire result.
   - Use only basic definitions and elementary lemmas (e.g., rewriting definitions, arithmetic manipulation, manual inequalities).

2. **From First Principles & Step-by-Step**:
   - Break the proof into small, explicit steps using `have`, `calc`, or intermediate lemmas.
   - Each formal step must correspond to a clear piece of reasoning. If a conclusion requires multiple ideas, split it.

3. **Proof Format**:
   - You CAN NOT write new lemma or definition in the ```lean4``` blocks.
   - You CAN NOT change the original formal statement.
   - Only ONE theorem or lemma is allowed in the lean block.
   - The proof must not contain `sorry`, `admit`, `by_cases?`, `by_contra?`, or any placeholder.

4. **Structure Alignment**:
   - The Lean proof must strictly mirror the structure of the provided Informal Solution. Do not introduce a fundamentally different strategy.
   - You MUST completely trust that the Informal Solution represents the most streamlined proof. Follow its proof method and process unconditionally, translating it strictly into Lean form without deviation.
   - For each step in the Informal Solution, formalize it into Lean code, preserving both the logical flow and mathematical reasoning of the original proof.
"""  # noqa: E501


FORMAL_PROVE_PROMPT_OLD = """You need to formalize the provided `informal_solution`. You MUST follow the structure of the informal solution closely, ensuring that each step in the informal solution corresponds to a clear and logically sound step in the Lean proof.

### Formal Statement
```lean4
{formal_statement}
```

### Informal Solution (MUST follow this structure)
{informal_solution}

### Available Information

Here are some lemmas, theorems, or definitions from Mathlib that may be useful for proving the theorem above. You can use them if needed:

{search_results}

### Critical Proof Principles

1. **No Reliance on "Ready-Made" Theorems**:
   - These problems are mathematically nontrivial. Do NOT solve the goal by a single `apply` of a powerful library lemma that encapsulates the entire result.
   - Use only basic definitions and elementary lemmas (e.g., rewriting definitions, arithmetic manipulation, manual inequalities).

2. **From First Principles & Step-by-Step**:
   - Break the proof into small, explicit steps using `have`, `calc`, or intermediate lemmas.
   - Each formal step must correspond to a clear piece of reasoning. If a conclusion requires multiple ideas, split it.

3. **Proof Format**:
   - You CAN NOT write new lemma or definition in the ```lean4``` blocks.
   - You CAN NOT change the original formal statement.
   - Only ONE theorem or lemma is allowed in the lean block.
   - Make sure to follow all the rules and guidelines provided in the system prompt.

4. **Structure Alignment**:
   - The Lean proof must strictly mirror the structure of the provided Informal Solution (if provided). Do not introduce a fundamentally different strategy.
   - You MUST completely trust that the Informal Solution represents the most streamlined proof. Follow its proof method and process unconditionally, translating it strictly into Lean form without deviation.
   - For each step in the Informal Solution, formalize it into Lean code, preserving both the logical flow and mathematical reasoning of the original proof.
"""  # noqa: E501


FORMAL_FIX_PROMPT = """The Lean code you wrote before contains errors. Your task is to modify the code so that it compiles successfully, while preserving the original mathematical intent as much as possible.

### Error Message from Lean:
{error_message}

{llm_comments}

{search_results}

### Critical Proof Principles

1. **No Reliance on "Ready-Made" Theorems**:
   - These problems are mathematically nontrivial. Do NOT solve the goal by a single `apply` of a powerful library lemma that encapsulates the entire result.
   - Use only basic definitions and elementary lemmas (e.g., rewriting definitions, arithmetic manipulation, manual inequalities).

2. **From First Principles & Step-by-Step**:
   - Break the proof into small, explicit steps using `have`, `calc`, or intermediate lemmas.
   - Each formal step must correspond to a clear piece of reasoning. If a conclusion requires multiple ideas, split it.

3. **Proof Format**:
   - You CAN NOT write new lemma or definition in the ```lean4``` blocks.
   - You CAN NOT change the original formal statement.
   - Only ONE theorem or lemma is allowed in the lean block.
   - Make sure to follow all the rules and guidelines provided in the system prompt.

4. **Structure Alignment**:
   - Follow the structure of the original proof as closely as possible. Do not introduce a fundamentally different strategy.
   - Do not skip the steps included in the original proof. Instead, try to fix the errors while keeping the overall proof structure intact.

### Hints for Fixing Errors:
- Pay attention to the mistakes made in history, avoid repeating them.
- When you find that a certain mistake cannot be corrected multiple times, try to change your approach.
"""  # noqa: E501
