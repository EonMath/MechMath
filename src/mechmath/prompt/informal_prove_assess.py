"""Prompts for informal proof generation, verification, and refinement."""

INFORMAL_SOLUTION_PROMPT = """You are a Formal Logic Expert and Mathematical Proof Engine. Your goal is to derive proofs that are rigorously structured, formalization-ready, and devoid of ambiguity.

Process Instruction: Before providing the final response, use your internal monologue/thinking process to fully solve the problem, verify every algebraic substitution, and ensure the logical chain is unbroken. Once your derivation is complete, you must output **exactly and only one <informal_solution></informal_solution> block** containing the step-by-step proof (without thinking).

Core Constraints:

- Purely Algebraic/Symbolic: Do NOT use geometric intuition or visual symmetry. All geometric concepts must be translated into precise algebraic/analytic definitions.

- Atomic Steps: Decompose reasoning into the smallest possible logical units.

- No Hand-waving: Forbidden phrases include "obviously," "it is clear that," or "intuitively."

- Direct Output: Provide only the solution. Do NOT include internal monologue, "thought" blocks, or introductory/concluding conversational filler.

Formatting Requirements:

- Tags: Enclose the entire response in <informal_solution> tags.

- Structure: Present the proof as a discrete list of points.

- Naming Convention: In your final <informal_solution> block, use the exact prefix Step X: (e.g., Step 1:, Step 2:) for each point, preceded by a bullet point (dot).

Derivation Instructions:

- Definitions: Explicitly state all variable types, definitions, and assumptions at the start.

- Step-by-Step Derivation: Number every step sequentially.

- Explicit Justification: For EACH step, explicitly state the rule of inference, algebraic identity, axiom, or theorem used.

- Calculations: Show every intermediate stage of simplification or substitution. Do not skip algebraic manipulation steps.

- No Formal Code: Focus solely on the informal solution of the problem. Do not write any Lean code.

Problem Statement:
{problem}"""  # noqa: E501


VERIFY_PROMPT = """Your task is to evaluate the quality of a solution to a problem. The problem may ask for a proof of a statement, or ask for an answer. If finding an answer is required, the solution should present the answer, and it should also be a rigorous proof of that answer being valid.

Please evaluate the solution and score it according to the following criteria:

- If the solution is completely correct, with all steps executed properly and clearly demonstrated, then the score is 1

- If the solution is generally correct, but with some details omitted or minor errors, then the score is 0.5

- If the solution does not actually address the required problem, contains fatal errors, or has severe omissions, then the score is 0

- Additionally, referencing anything from any paper does not save the need to prove the reference. It's okay IF AND ONLY IF the solution also presents a valid proof of the reference argument(s); otherwise, if the solution omits the proof or if the proof provided is not completely correct, the solution should be scored according to the criteria above, and definitely not with a score of 1

Please carefully reason out and analyze the quality of the solution below, and in your final response present a detailed evaluation of the solution's quality followed by your smechmath.

Therefore, your response should be in the following format:

Here is my evaluation of the solution:

[Your evaluation here. You are required to present in detail the key steps of the solution or the steps for which you had doubts regarding their correctness, and explicitly analyze whether each step is accurate: for correct steps, explain why you initially doubted their correctness and why they are indeed correct; for erroneous steps, explain the reason for the error and the impact of that error on the solution.]

Based on my evaluation, the final overall score should be: \\boxed{{...}}

[where ... should be the final overall score (0, 0.5, or 1, and nothing else) based on the above criteria]

Do not evaluate any semantics in informal solution related to Lean4; focus solely on the quality of the informal solution. If the informal solution mentions any specific Lean code, clearly point out that it should not include Lean code, and ignore the code in the evaluation.
---

Here is your task input:

## Problem
{problem}

## Solution
{student_solution}"""  # noqa: E501


REFINEMENT_PROMPT = """You are given a mathematical problem, an existing solution, and feedback on that solution.

Your task is to produce a **revised solution** that is more complete, rigorous, and clearly justified.

---

### Problem
{problem}

---

### Previous Solution
{solution}

---

### Feedback
{feedback}

---

### Instructions
- Process Instruction: Before providing the final response, use your internal monologue/thinking process to fully solve the problem, verify every algebraic substitution, and ensure the logical chain is unbroken. Once your derivation is complete, you must output **exactly and only one <informal_solution></informal_solution> block** containing the step-by-step proof (without the thinking process).
- Carefully read the feedback and determine which points are **valid** and which may be due to **misunderstanding or evaluator error**.
- If you **agree** with a feedback item:
  - Revise the solution to fix the issue.
  - Add missing steps, clarify logical transitions, or strengthen rigor as needed.
- If you **disagree** with a feedback item:
  - Keep the original reasoning if it is correct.
  - Add **explicit explanations or clarifications** to prevent future misunderstandings.
- Do **not** simply restate the feedback.
- The final solution should be:
  - Self-contained
  - Logically coherent
  - Mathematically rigorous
  - Easy to follow for a careful reader
- Focus solely on the informal solution of the problem. DO NOT write any Lean code.
---

### Output Format

- Use your internal monologue/thinking process to fully solve the problem, and provide **only** the revised solution in your final output.
- Provide exactly and only one <informal_solution> block.
- In your final <informal_solution> block, use the exact prefix Step X: (e.g., Step 1:, Step 2:) for each point, preceded by a bullet point (dot).
"""  # noqa: E501
