import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option pp.showLetValues true
set_option maxHeartbeats 0

open BigOperators Real Nat Classical Pointwise

theorem imo_2025_p4 :
    { a₁ | ∃ a : ℕ → ℕ,
      (∀ n, 0 < a n) ∧
      (∀ n, 3 ≤ (a n).properDivisors.card) ∧
      (∀ n, a (n+1) =
        ((a n).properDivisors.sort (· ≥ ·))[0]! +
        ((a n).properDivisors.sort (· ≥ ·))[1]! +
        ((a n).properDivisors.sort (· ≥ ·))[2]!) ∧
      a₁ = a 0
    } = { n | ∃ a m, m.Coprime 10 ∧ n = 6 * 12 ^ a * m } := by
      sorry