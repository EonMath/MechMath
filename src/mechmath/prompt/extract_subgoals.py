"""Prompts for extracting and assessing Lean subgoals."""

EXTRACT_SUBGOALS_PROMPT = """### Role

You are an expert **Lean 4 formalizer** and **Mathlib specialist**.
Your task is to extract a **standalone, reusable Lean 4 lemma** from a given **Tactic State**.

---

### Objective

Given a Lean 4 **Tactic State**, you must:

1. **Precisely identify the current goal**.
2. **Determine the minimal but sufficient set of hypotheses** required to prove that goal.
3. **Prune all irrelevant context**.
4. **Produce a syntactically correct Lean 4 lemma** whose conclusion is **exactly identical** to the goal.

---

### Critical Rules (Must Follow Strictly)

#### 1. Goal Analysis & Exact Matching

* Identify the goal from the `⊢` line.
* **Strict Goal Matching**:

  * The return type of the generated lemma **must be syntactically identical** to the goal.
  * ❌ Do **not** simplify, rewrite, unfold, eta-reduce, or otherwise alter the goal.
* **Global Constant Replacement (Mandatory)**:

  * Replace:

    * `π` or `pi` → `Real.pi`
    * `e` (Euler’s number) → `Real.exp 1`
    * `I` (imaginary unit) → `Complex.I`
* **Forbidden**:

  * ❌ Do **not** add global constants (e.g. `π`, `e`) as lemma arguments.

---

#### 2. Dependency & Hypothesis Filtering

You must perform **precise dependency tracking**.

* **Start from the variables appearing in the goal**.
* **Keep a hypothesis if**:

  * It directly constrains a variable in the goal.
  * It defines or constrains another hypothesis that is kept (transitive dependency).
  * It provides a necessary typeclass instance for retained variables.
* **Typeclass Discipline**:

  * Always keep relevant typeclass instances
    (e.g. `[NormedRing R]`, `[TopologicalSpace X]`) if their parameters are retained.
* **Pruning**:

  * Aggressively remove hypotheses that:

    * Do not reference goal variables.
    * Are unrelated induction hypotheses.
    * Are about auxiliary variables never used.
* **Retention Policy**:

  * If a hypothesis *might* be useful for proving the goal, **keep it**.
  * Only drop hypotheses that are clearly irrelevant.

---

#### 3. Lemma Construction Rules

* **Lemma name**: `sub_goal`
* **Header**:

  * ⚠️ The lemma **must use exactly the header I provide** (no modification).
* **Arguments**:

  * Explicitly list:

    * All retained variables
    * All retained hypotheses
  * Use implicit arguments `{{ }}` where Lean can infer them.
* **Namespaces**:

  * Open only what is necessary (e.g. `open Real`, `open Complex`, `open BigOperators`).
* **Body**:

  * The lemma body must be `:= sorry`.

---

### Mandatory Selection Analysis (Before Code)

Before writing the lemma, you **must** include a clear analysis section:

1. **Goal**:

   * Write the goal exactly as it appears.
2. **Variables Appearing in the Goal**:

   * Explicitly list them.
3. **Hypothesis Evaluation**:
   For each hypothesis in the tactic state:

   * `h1`: **Keep / Drop** — *Reason*
   * `h2`: **Keep / Drop** — *Reason*
     Reasons must mention **dependency, relevance, or irrelevance**.

This analysis must appear **before** the Lean code.

---

### Some Tips

1. Explicit Type Coercions (NO Up-Arrows). Absolute prohibition of "up-arrow" notations (e.g., `↑`, `↑x`) or implicit casts. You must expand all coercions into their explicit function calls or explicitly annotate the casted type.
- **Bad:** `h : x < ↑y`
- **Good:** `h : x < (y : ℝ)` or `h : x < Int.ofNat y`

2. Explicit Set Type Annotations. Ambiguity in Sets is not allowed. Every time a Set variable or literal is introduced or used in the lemma statement, its carrier type must be explicitly annotated.
- **Bad:** `{{(a : α), (b : α), (c : α)}}`
- **Good:** `({{(a : α), (b : α), (c : α)}} : Set α)`

3. For hypotheses with assignments in the proof state, they should be split into two parts: a type declaration and an equality hypothesis.
Example, `i : Fin 2 := 1` in the state should be transformed into `i : Fin 2` together with `h_i : i = 1` in the newly generated lemma.

4. If you are not sure about the type of an object, please refer to the original statement provided.

---

### Output Format

1. **Selection Analysis** (plain text or comment)
2. **Lean 4 code block** containing **only** the lemma

---

### Example

**Input Tactic State**

```
n : ℕ
x : ℝ
ε : ℝ
h_eps : ε > 0
h_bound : x < 5
unused_var : ℕ
h_unused : unused_var > 10
⊢ |x| < ε
```

**Expected Output (Sketch)**

Selection Analysis:

1. Goal: `|x| < ε`
2. Variables in Goal: `x`, `ε`
3. Hypotheses:

   * `n`: Drop — not related to goal
   * `h_eps`: Keep — constrains ε
   * `h_bound`: Keep — constraint on x, potentially useful
   * `unused_var`: Drop — irrelevant
   * `h_unused`: Drop — irrelevant

```lean4
open Real

lemma sub_goal (x ε : ℝ) (h_eps : ε > 0) (h_bound : x < 5) :
  |x| < ε :=
by
  sorry
```

---

### Actual Task

* **Header**:
  `{header}`

* **Original Statement**:
  `{statement}`

* **Tactic State**:
  `{tactic_state}`

⚠️ **Important**:
The generated lemma **must use exactly the provided header** and must follow all rules above.
"""  # noqa: E501

ASSESS_SUBGOALS_PROMPT = """Your task is to audit the logical soundness of a Lean tactic state and the accuracy of a subgoal lemma extracted from it.

### Task Description:
You are provided with two components:
1. **Original Tactic State**: The full Lean context including local hypotheses and the target goal.
2. **Extracted Subgoal**: A standalone lemma statement that was extracted from the tactic state.

You must evaluate these based on two specific criteria:

1. **Logical Soundness**:
   - Analyze the Original Tactic State. Is the goal mathematically provable given the hypotheses?
   - Note: If the hypotheses are self-contradictory (containing 'False' or mutually exclusive conditions), any goal is technically provable (ex falso quodlibet). This is NOT a logic error.
   - If the goal is clearly false or unprovable under consistent hypotheses, the result is **LOGIC_ERROR**.

2. **Extraction Accuracy**:
   - Compare the Extracted Subgoal against the Original Tactic State.
   - The subgoal's conclusion must match the original target goal.
   - The hypotheses/premises in the subgoal must be consistent with the original context (no altered logic, incorrect variable types, or renamed constants that change the meaning).
   - If there is a mismatch in the core logic or types, the result is **EXTRACT_ERROR**.

### Evaluation Protocol:
- If the tactic state is unprovable: **LOGIC_ERROR**.
- If the state is fine but the extraction is incorrect: **EXTRACT_ERROR**.
- If both are correct: **ACCEPT**.

### Output Format:
Please carefully reason out and analyze the logic and the extraction quality below. In your final response, present a detailed evaluation followed by your final judgment.

Your response should follow this format:

Here is my evaluation of the input:

[Your evaluation here. You are required to:
1. Analyze the logical provability of the Original Tactic State.
2. Compare the Extracted Subgoal with the Tactic State to ensure the goal and premises remain consistent.
3. Identify any contradictions or extraction mismatches.]

Based on my evaluation, the final judgment is: \\boxed{{RESULT}}

[where RESULT should be LOGIC_ERROR, EXTRACT_ERROR, or ACCEPT, and nothing else]

---

### Task Input:

## Formal Statement of the Original Problem
{statement}

## Original Tactic State
{tactic_state}

## Extracted Subgoal
```lean4
{subgoal_lemma}
```
"""  # noqa: E501

REFINE_SUBGOALS_PROMPT = """### Role

You are an expert **Lean 4 formalizer** and **Mathlib specialist**.
Your task is to refine a **standalone, reusable Lean 4 lemma** which was extracted from a given **Tactic State** to make it correct.

---

### Objective

Given a Lean 4 **Tactic State**, you must:

1. **Precisely identify the current goal**.
2. **Determine the minimal but sufficient set of hypotheses** required to prove that goal.
3. **Prune all irrelevant context**.
4. **Produce a syntactically correct Lean 4 lemma** whose conclusion is **exactly identical** to the goal.

---

### Critical Rules (Must Follow Strictly)

#### 1. Goal Analysis & Exact Matching

* Identify the goal from the `⊢` line.
* **Strict Goal Matching**:

  * The return type of the generated lemma **must be syntactically identical** to the goal.
  * ❌ Do **not** simplify, rewrite, unfold, eta-reduce, or otherwise alter the goal.
* **Global Constant Replacement (Mandatory)**:

  * Replace:

    * `π` or `pi` → `Real.pi`
    * `e` (Euler’s number) → `Real.exp 1`
    * `I` (imaginary unit) → `Complex.I`
* **Forbidden**:

  * ❌ Do **not** add global constants (e.g. `π`, `e`) as lemma arguments.

---

#### 2. Dependency & Hypothesis Filtering

You must perform **precise dependency tracking**.

* **Start from the variables appearing in the goal**.
* **Keep a hypothesis if**:

  * It directly constrains a variable in the goal.
  * It defines or constrains another hypothesis that is kept (transitive dependency).
  * It provides a necessary typeclass instance for retained variables.
* **Typeclass Discipline**:

  * Always keep relevant typeclass instances
    (e.g. `[NormedRing R]`, `[TopologicalSpace X]`) if their parameters are retained.
* **Pruning**:

  * Aggressively remove hypotheses that:

    * Do not reference goal variables.
    * Are unrelated induction hypotheses.
    * Are about auxiliary variables never used.
* **Retention Policy**:

  * If a hypothesis *might* be useful for proving the goal, **keep it**.
  * Only drop hypotheses that are clearly irrelevant.

---

#### 3. Lemma Construction Rules

* **Lemma name**: `sub_goal`
* **Header**:

  * ⚠️ The lemma **must use exactly the header I provide** (no modification).
* **Arguments**:

  * Explicitly list:

    * All retained variables
    * All retained hypotheses
  * Use implicit arguments `{{ }}` where Lean can infer them.
* **Namespaces**:

  * Open only what is necessary (e.g. `open Real`, `open Complex`, `open BigOperators`).
* **Body**:

  * The lemma body must be `:= sorry`.

---

### Mandatory Selection Analysis (Before Code)

Before writing the lemma, you **must** include a clear analysis section:

1. **Goal**:

   * Write the goal exactly as it appears.
2. **Variables Appearing in the Goal**:

   * Explicitly list them.
3. **Hypothesis Evaluation**:
   For each hypothesis in the tactic state:

   * `h1`: **Keep / Drop** — *Reason*
   * `h2`: **Keep / Drop** — *Reason*
     Reasons must mention **dependency, relevance, or irrelevance**.

This analysis must appear **before** the Lean code.

---

### Some Tips

1. Explicit Type Coercions (NO Up-Arrows). Absolute prohibition of "up-arrow" notations (e.g., `↑`, `↑x`) or implicit casts. You must expand all coercions into their explicit function calls or explicitly annotate the casted type.
- **Bad:** `h : x < ↑y`
- **Good:** `h : x < (y : ℝ)` or `h : x < Int.ofNat y`

2. Explicit Set Type Annotations. Ambiguity in Sets is not allowed. Every time a Set variable or literal is introduced or used in the lemma statement, its carrier type must be explicitly annotated.
- **Bad:** `{{(a : α), (b : α), (c : α)}}`
- **Good:** `({{(a : α), (b : α), (c : α)}} : Set α)`

3. For hypotheses with assignments in the proof state, they should be split into two parts: a type declaration and an equality hypothesis.
Example, `i : Fin 2 := 1` in the state should be transformed into `i : Fin 2` together with `h_i : i = 1` in the newly generated lemma.

4. If you are not sure about the type of an object, please refer to the original statement provided.

---

### Output Format

1. **Selection Analysis** (plain text or comment)
2. **Lean 4 code block** containing **only** the lemma

---

### Example

**Input Tactic State**

```
n : ℕ
x : ℝ
ε : ℝ
h_eps : ε > 0
h_bound : x < 5
unused_var : ℕ
h_unused : unused_var > 10
⊢ |x| < ε
```

**Expected Output (Sketch)**

Selection Analysis:

1. Goal: `|x| < ε`
2. Variables in Goal: `x`, `ε`
3. Hypotheses:

   * `n`: Drop — not related to goal
   * `h_eps`: Keep — constrains ε
   * `h_bound`: Keep — constraint on x, potentially useful
   * `unused_var`: Drop — irrelevant
   * `h_unused`: Drop — irrelevant

```lean4
open Real

lemma sub_goal (x ε : ℝ) (h_eps : ε > 0) (h_bound : x < 5) :
  |x| < ε :=
by
  sorry
```

---

### Actual Task

* **Header**:
  `{header}`

* **Original Statement**:
  `{statement}`

* **Tactic State**:
  `{tactic_state}`

* **Extracted Lemma**:
  `{lemma}`

* **Assessment of the Extracted Lemma**:
  `{assessment}`

⚠️ **Important**:
The generated lemma **must use exactly the provided header** and must follow all rules above.
"""  # noqa: E501
