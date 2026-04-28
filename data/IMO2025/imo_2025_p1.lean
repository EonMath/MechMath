import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option pp.showLetValues true
set_option maxHeartbeats 0

open BigOperators Real Nat Classical Pointwise

theorem imo_2025_p1
  (n : ℕ)
  (hn : n ≥ 3) :
  {0, 1, 3} = { k | ∃ lines : Finset (Set (ℝ × ℝ)),
      (∀ line ∈ lines, ∃ a b c, ¬ (a = 0 ∧ b = 0) ∧ line = { v : ℝ × ℝ | a * v.1 + b * v.2 + c = 0 }) ∧
      lines.card = n ∧
      (∀ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b ≤ n + 1 → ∃ (l : Set (ℝ × ℝ)), l ∈ lines ∧ ((a : ℝ), (b : ℝ)) ∈ l) ∧
      ((lines.filter (fun l => ∃ a b c, l = { v : ℝ × ℝ | a * v.1 + b * v.2 + c = 0 } ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b)).card = k) } := by
        sorry