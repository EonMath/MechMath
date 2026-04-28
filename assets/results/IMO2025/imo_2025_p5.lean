import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option pp.showLetValues true
set_option maxHeartbeats 0
open BigOperators Real Nat Classical Pointwise
abbrev AliceStrategy : Type := ∀ n, (Fin (2 * n) → NNReal) → NNReal
abbrev BazzaStrategy : Type := ∀ n, (Fin (2 * n + 1) → NNReal) → NNReal
def play (alice : AliceStrategy) (bazza : BazzaStrategy) : ℕ → NNReal
  | n =>
    if n % 2 = 0 then alice (n / 2) fun k ↦ play alice bazza k
    else bazza (n / 2) fun k ↦ play alice bazza k
def ValidMove (lam : ℝ) (xs : ℕ → NNReal) (n : ℕ) : Prop :=
  if Even n then ∑ k ≤ n, xs k ≤ lam * (n + 1)
  else ∑ k ≤ n, (xs k) ^ 2 ≤ n + 1
def AliceStrategy.Wins (lam : ℝ) (alice : AliceStrategy) : Prop :=
  ∀ bazza, ∃ n, IsLeast {m | ¬ValidMove lam (play alice bazza) m} n ∧ Odd n
def BazzaStrategy.Wins (lam : ℝ) (bazza : BazzaStrategy) : Prop :=
  ∀ alice, ∃ n, IsLeast {m | ¬ValidMove lam (play alice bazza) m} n ∧ Even n

lemma imo_2025_p5_1 (lam : ℝ) (hlam_gt : (1 : ℝ) / Real.sqrt (2 : ℝ) < lam) (hlam_pos : (0 : ℝ) < lam) :
  ∃ (N : ℕ), (0 : ℕ) < N ∧ (2 : ℝ) * ((N : ℝ) + (1 : ℝ)) ^ (2 : ℕ) / ((4 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (N : ℝ) + (1 : ℝ)) < lam ^ (2 : ℕ) :=
by
  have h1 : (1 : ℝ) / Real.sqrt (2 : ℝ) < lam := hlam_gt
  have h2 : (0 : ℝ) < (1 : ℝ) / Real.sqrt (2 : ℝ) := by positivity
  have h3 : ((1 : ℝ) / Real.sqrt (2 : ℝ)) ^ (2 : ℕ) < lam ^ (2 : ℕ) := by
    have h_mul1 : ((1 : ℝ) / Real.sqrt (2 : ℝ)) * ((1 : ℝ) / Real.sqrt (2 : ℝ)) < lam * ((1 : ℝ) / Real.sqrt (2 : ℝ)) := mul_lt_mul_of_pos_right h1 h2
    have h_mul2 : lam * ((1 : ℝ) / Real.sqrt (2 : ℝ)) < lam * lam := mul_lt_mul_of_pos_left h1 (lt_trans h2 h1)
    have h_mul : ((1 : ℝ) / Real.sqrt (2 : ℝ)) * ((1 : ℝ) / Real.sqrt (2 : ℝ)) < lam * lam := lt_trans h_mul1 h_mul2
    calc ((1 : ℝ) / Real.sqrt (2 : ℝ)) ^ (2 : ℕ) = ((1 : ℝ) / Real.sqrt (2 : ℝ)) * ((1 : ℝ) / Real.sqrt (2 : ℝ)) := by ring
      _ < lam * lam := h_mul
      _ = lam ^ (2 : ℕ) := by ring
  have h4_eq : ((1 : ℝ) / Real.sqrt (2 : ℝ)) ^ (2 : ℕ) = (1 : ℝ) / (2 : ℝ) := by
    calc ((1 : ℝ) / Real.sqrt (2 : ℝ)) ^ (2 : ℕ)
      _ = ((1 : ℝ) / Real.sqrt (2 : ℝ)) * ((1 : ℝ) / Real.sqrt (2 : ℝ)) := by ring
      _ = (1 : ℝ) / (Real.sqrt (2 : ℝ) * Real.sqrt (2 : ℝ)) := by ring
      _ = (1 : ℝ) / (2 : ℝ) := by rw [Real.mul_self_sqrt (by norm_num)]
  have h4 : (1 : ℝ) / (2 : ℝ) < lam ^ (2 : ℕ) := by
    calc (1 : ℝ) / (2 : ℝ) = ((1 : ℝ) / Real.sqrt (2 : ℝ)) ^ (2 : ℕ) := h4_eq.symm
      _ < lam ^ (2 : ℕ) := h3
  have h5 : (0 : ℝ) < lam ^ (2 : ℕ) - (1 : ℝ) / (2 : ℝ) := by linarith [h4]
  have h6_exists := exists_nat_gt ((5 : ℝ) / ((4 : ℝ) * (lam ^ (2 : ℕ) - (1 : ℝ) / (2 : ℝ))))
  rcases h6_exists with ⟨n, hn⟩
  let N := max n 1
  have h8_le : 1 ≤ N := le_max_right n 1
  have h8 : 0 < N := by linarith [h8_le]
  have h9_le : n ≤ N := le_max_left n 1
  have h9_cast : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h9_le
  have h9 : (5 : ℝ) / ((4 : ℝ) * (lam ^ (2 : ℕ) - (1 : ℝ) / (2 : ℝ))) < (N : ℝ) := lt_of_lt_of_le hn h9_cast
  have hd : (0 : ℝ) < (4 : ℝ) * (lam ^ (2 : ℕ) - (1 : ℝ) / (2 : ℝ)) := by positivity
  have h10_0 : (5 : ℝ) / (4 : ℝ) < (N : ℝ) * (lam ^ (2 : ℕ) - (1 : ℝ) / (2 : ℝ)) := by
    have h9' : (5 : ℝ) < (N : ℝ) * ((4 : ℝ) * (lam ^ (2 : ℕ) - (1 : ℝ) / (2 : ℝ))) := (div_lt_iff₀ hd).mp h9
    have h9'' : (5 : ℝ) < 4 * ((N : ℝ) * (lam ^ (2 : ℕ) - (1 : ℝ) / (2 : ℝ))) := by
      calc (5 : ℝ) < (N : ℝ) * ((4 : ℝ) * (lam ^ (2 : ℕ) - (1 : ℝ) / (2 : ℝ))) := h9'
        _ = 4 * ((N : ℝ) * (lam ^ (2 : ℕ) - (1 : ℝ) / (2 : ℝ))) := by ring
    linarith [h9'']
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr h8
  have h11 : (5 : ℝ) / ((4 : ℝ) * (N : ℝ)) < lam ^ (2 : ℕ) - (1 : ℝ) / (2 : ℝ) := by
    have hd_N : (0 : ℝ) < (4 : ℝ) * (N : ℝ) := by positivity
    rw [div_lt_iff₀ hd_N]
    have h10_0' : (5 : ℝ) < 4 * ((N : ℝ) * (lam ^ (2 : ℕ) - (1 : ℝ) / (2 : ℝ))) := by linarith [h10_0]
    calc (5 : ℝ) < 4 * ((N : ℝ) * (lam ^ (2 : ℕ) - (1 : ℝ) / (2 : ℝ))) := h10_0'
      _ = (lam ^ (2 : ℕ) - (1 : ℝ) / (2 : ℝ)) * ((4 : ℝ) * (N : ℝ)) := by ring
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr h8_le
  have h14 : (7 : ℝ) * (N : ℝ) + (3 : ℝ) ≤ (10 : ℝ) * (N : ℝ) := by linarith [hN_ge_one]
  have h15 : (0 : ℝ) < (2 : ℝ) * (N : ℝ) := by positivity
  have h16 : (0 : ℝ) < (2 : ℝ) * (N : ℝ) + (2 : ℝ) := by linarith [h15]
  have h17 : (8 : ℝ) * (N : ℝ) ^ (2 : ℕ) < (8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ) := by linarith [h16]
  have h18 : (0 : ℝ) < (8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ) := by positivity
  have h19 : ((7 : ℝ) * (N : ℝ) + (3 : ℝ)) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ)) ≤ ((10 : ℝ) * (N : ℝ)) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ)) := by
    have h_nonneg : (0 : ℝ) ≤ ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ))⁻¹ := by positivity
    exact mul_le_mul_of_nonneg_right h14 h_nonneg
  have h20 : (1 : ℝ) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ)) < (1 : ℝ) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ)) := by
    have h_posL : (0 : ℝ) < (8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ) := by positivity
    have h_posR : (0 : ℝ) < (8 : ℝ) * (N : ℝ) ^ (2 : ℕ) := by positivity
    rw [div_lt_iff₀ h_posL]
    have h_eq : (1 : ℝ) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ)) * ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ)) = ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ)) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ)) := by ring
    rw [h_eq, lt_div_iff₀ h_posR]
    linarith [h17]
  have h21 : (0 : ℝ) < (10 : ℝ) * (N : ℝ) := by positivity
  have h22 : ((10 : ℝ) * (N : ℝ)) * ((1 : ℝ) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ))) < ((10 : ℝ) * (N : ℝ)) * ((1 : ℝ) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ))) := mul_lt_mul_of_pos_left h20 h21
  have h23 : ((10 : ℝ) * (N : ℝ)) * ((1 : ℝ) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ))) = (5 : ℝ) / ((4 : ℝ) * (N : ℝ)) := by
    have ne_left : (8 : ℝ) * (N : ℝ) ^ (2 : ℕ) ≠ 0 := by positivity
    have ne_right : (4 : ℝ) * (N : ℝ) ≠ 0 := by positivity
    have h_lhs : ((10 : ℝ) * (N : ℝ)) * ((1 : ℝ) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ))) = ((10 : ℝ) * (N : ℝ)) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ)) := by ring
    rw [h_lhs, div_eq_div_iff ne_left ne_right]
    ring
  have h24 : ((10 : ℝ) * (N : ℝ)) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ)) < (5 : ℝ) / ((4 : ℝ) * (N : ℝ)) := by
    calc ((10 : ℝ) * (N : ℝ)) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ))
      _ = ((10 : ℝ) * (N : ℝ)) * ((1 : ℝ) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ))) := by ring
      _ < ((10 : ℝ) * (N : ℝ)) * ((1 : ℝ) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ))) := h22
      _ = (5 : ℝ) / ((4 : ℝ) * (N : ℝ)) := h23
  have h25 : ((7 : ℝ) * (N : ℝ) + (3 : ℝ)) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ)) < (5 : ℝ) / ((4 : ℝ) * (N : ℝ)) := lt_of_le_of_lt h19 h24
  have h26 : ((7 : ℝ) * (N : ℝ) + (3 : ℝ)) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ)) < lam ^ (2 : ℕ) - (1 : ℝ) / (2 : ℝ) := lt_trans h25 h11
  have h27 : (1 : ℝ) / (2 : ℝ) + ((7 : ℝ) * (N : ℝ) + (3 : ℝ)) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ)) < lam ^ (2 : ℕ) := by linarith [h26]
  have h28 : (1 : ℝ) / (2 : ℝ) = ((4 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (N : ℝ) + (1 : ℝ)) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ)) := by
    have ne1 : (2 : ℝ) ≠ 0 := by norm_num
    have ne2 : (8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff ne1 ne2]
    ring
  have h29 : ((4 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (N : ℝ) + (1 : ℝ)) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ)) + ((7 : ℝ) * (N : ℝ) + (3 : ℝ)) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ)) < lam ^ (2 : ℕ) := by
    calc ((4 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (N : ℝ) + (1 : ℝ)) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ)) + ((7 : ℝ) * (N : ℝ) + (3 : ℝ)) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ))
      _ = (1 : ℝ) / (2 : ℝ) + ((7 : ℝ) * (N : ℝ) + (3 : ℝ)) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ)) := by rw [h28.symm]
      _ < lam ^ (2 : ℕ) := h27
  have h30 : ((4 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (N : ℝ) + (1 : ℝ) + ((7 : ℝ) * (N : ℝ) + (3 : ℝ))) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ)) < lam ^ (2 : ℕ) := by
    calc ((4 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (N : ℝ) + (1 : ℝ) + ((7 : ℝ) * (N : ℝ) + (3 : ℝ))) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ))
      _ = ((4 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (N : ℝ) + (1 : ℝ)) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ)) + ((7 : ℝ) * (N : ℝ) + (3 : ℝ)) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ)) := by rw [add_div]
      _ < lam ^ (2 : ℕ) := h29
  have h31 : (4 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (N : ℝ) + (1 : ℝ) + ((7 : ℝ) * (N : ℝ) + (3 : ℝ)) = (4 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (8 : ℝ) * (N : ℝ) + (4 : ℝ) := by ring
  have h32 : (4 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (8 : ℝ) * (N : ℝ) + (4 : ℝ) = (4 : ℝ) * ((N : ℝ) + (1 : ℝ)) ^ (2 : ℕ) := by ring
  have h33 : (8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ) = (2 : ℝ) * ((4 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (N : ℝ) + (1 : ℝ)) := by ring
  have h34 : ((4 : ℝ) * ((N : ℝ) + (1 : ℝ)) ^ (2 : ℕ)) / ((2 : ℝ) * ((4 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (N : ℝ) + (1 : ℝ))) < lam ^ (2 : ℕ) := by
    calc ((4 : ℝ) * ((N : ℝ) + (1 : ℝ)) ^ (2 : ℕ)) / ((2 : ℝ) * ((4 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (N : ℝ) + (1 : ℝ)))
      _ = ((4 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (N : ℝ) + (1 : ℝ) + ((7 : ℝ) * (N : ℝ) + (3 : ℝ))) / ((8 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (2 : ℝ) * (N : ℝ) + (2 : ℝ)) := by rw [← h32, ← h31, ← h33]
      _ < lam ^ (2 : ℕ) := h30
  have h35 : ((2 : ℝ) * ((N : ℝ) + (1 : ℝ)) ^ (2 : ℕ)) / ((4 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (N : ℝ) + (1 : ℝ)) < lam ^ (2 : ℕ) := by
    have ne1 : (4 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (N : ℝ) + (1 : ℝ) ≠ 0 := by positivity
    have ne2 : (2 : ℝ) * ((4 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (N : ℝ) + (1 : ℝ)) ≠ 0 := by positivity
    have h_eq : ((2 : ℝ) * ((N : ℝ) + (1 : ℝ)) ^ (2 : ℕ)) / ((4 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (N : ℝ) + (1 : ℝ)) = ((4 : ℝ) * ((N : ℝ) + (1 : ℝ)) ^ (2 : ℕ)) / ((2 : ℝ) * ((4 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (N : ℝ) + (1 : ℝ))) := by
      rw [div_eq_div_iff ne1 ne2]
      ring
    calc ((2 : ℝ) * ((N : ℝ) + (1 : ℝ)) ^ (2 : ℕ)) / ((4 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (N : ℝ) + (1 : ℝ))
      _ = ((4 : ℝ) * ((N : ℝ) + (1 : ℝ)) ^ (2 : ℕ)) / ((2 : ℝ) * ((4 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (N : ℝ) + (1 : ℝ))) := h_eq
      _ < lam ^ (2 : ℕ) := h34
  exact ⟨N, h8, h35⟩

lemma imo_2025_p5_0_3
  (lam : ℝ)
  (alice : AliceStrategy)
  (bazza_strat : BazzaStrategy)
  (xs' : ℕ → ℝ)
  (h_xs' : xs' = fun (k : ℕ) => (play alice bazza_strat k : ℝ))
  (m : ℕ)
  (h_valid_lt : (k : ℕ) → k < (2 : ℕ) * m + (1 : ℕ) → ValidMove lam (play alice bazza_strat) k) :
  ∑ k ∈ Finset.range ((2 : ℕ) * m), xs' k ^ (2 : ℕ) ≤ (2 : ℝ) * (m : ℝ) := by
  by_cases hm : m = 0
  .
    subst hm
    simp [h_xs']
  ·
    have h_n : (2 : ℕ) * m - 1 < (2 : ℕ) * m + 1 := by omega
    have h_val := h_valid_lt ((2 : ℕ) * m - 1) h_n
    unfold ValidMove at h_val
    have h_not_even : ¬ Even ((2 : ℕ) * m - 1) := by
      rintro ⟨k, hk⟩
      omega
    rw [if_neg h_not_even] at h_val
    have h_eq : Finset.Iic ((2 : ℕ) * m - 1) = Finset.range ((2 : ℕ) * m) := by
      ext a
      simp only [Finset.mem_Iic, Finset.mem_range]
      omega
    rw [h_eq] at h_val
    have h_arith : (2 : ℕ) * m - 1 + 1 = (2 : ℕ) * m := by omega
    have h_rhs : (((2 : ℕ) * m - 1 : ℕ) : NNReal) + 1 = ((2 : ℕ) * m : NNReal) := by exact_mod_cast h_arith
    rw [h_rhs] at h_val
    simp_rw [h_xs']
    exact_mod_cast h_val

lemma imo_2025_p5_0_2 (m : ℕ) :
  (((2 : ℕ) * m + (1 : ℕ) : ℕ) : ℝ) / Real.sqrt (2 : ℝ) - (m : ℝ) * Real.sqrt (2 : ℝ) = (1 : ℝ) / Real.sqrt (2 : ℝ) := by
  calc
    (((2 : ℕ) * m + (1 : ℕ) : ℕ) : ℝ) / Real.sqrt (2 : ℝ) - (m : ℝ) * Real.sqrt (2 : ℝ)
      = ((2 : ℝ) * (m : ℝ) + (1 : ℝ)) / Real.sqrt (2 : ℝ) - (m : ℝ) * Real.sqrt (2 : ℝ) := by
      have step1 : (((2 : ℕ) * m + (1 : ℕ) : ℕ) : ℝ) = (2 : ℝ) * (m : ℝ) + (1 : ℝ) := by
        push_cast
        ring
      rw [step1]
    _ = ((2 : ℝ) * (m : ℝ) + (1 : ℝ)) * (Real.sqrt (2 : ℝ))⁻¹ - (m : ℝ) * Real.sqrt (2 : ℝ) := by
      have step2 : ((2 : ℝ) * (m : ℝ) + (1 : ℝ)) / Real.sqrt (2 : ℝ) = ((2 : ℝ) * (m : ℝ) + (1 : ℝ)) * (Real.sqrt (2 : ℝ))⁻¹ := by
        rw [div_eq_mul_inv]
      rw [step2]
    _ = ((2 : ℝ) * (m : ℝ) * (Real.sqrt (2 : ℝ))⁻¹ + (1 : ℝ) * (Real.sqrt (2 : ℝ))⁻¹) - (m : ℝ) * Real.sqrt (2 : ℝ) := by
      have step3 : ((2 : ℝ) * (m : ℝ) + (1 : ℝ)) * (Real.sqrt (2 : ℝ))⁻¹ = (2 : ℝ) * (m : ℝ) * (Real.sqrt (2 : ℝ))⁻¹ + (1 : ℝ) * (Real.sqrt (2 : ℝ))⁻¹ := by
        rw [add_mul]
      rw [step3]
    _ = ((2 : ℝ) * (m : ℝ) * (Real.sqrt (2 : ℝ))⁻¹ + (1 : ℝ) / Real.sqrt (2 : ℝ)) - (m : ℝ) * Real.sqrt (2 : ℝ) := by
      have step4 : (1 : ℝ) * (Real.sqrt (2 : ℝ))⁻¹ = (1 : ℝ) / Real.sqrt (2 : ℝ) := by
        rw [← div_eq_mul_inv]
      rw [step4]
    _ = ((Real.sqrt (2 : ℝ) * Real.sqrt (2 : ℝ)) * (m : ℝ) * (Real.sqrt (2 : ℝ))⁻¹ + (1 : ℝ) / Real.sqrt (2 : ℝ)) - (m : ℝ) * Real.sqrt (2 : ℝ) := by
      have step5 : (2 : ℝ) = Real.sqrt (2 : ℝ) * Real.sqrt (2 : ℝ) := by
        have hpos : 0 ≤ (2 : ℝ) := by positivity
        exact (Real.mul_self_sqrt hpos).symm
      have step6 : (2 : ℝ) * (m : ℝ) * (Real.sqrt (2 : ℝ))⁻¹ = (Real.sqrt (2 : ℝ) * Real.sqrt (2 : ℝ)) * (m : ℝ) * (Real.sqrt (2 : ℝ))⁻¹ := by
        nth_rw 1 [step5]
      rw [step6]
    _ = ((m : ℝ) * Real.sqrt (2 : ℝ) * (Real.sqrt (2 : ℝ) * (Real.sqrt (2 : ℝ))⁻¹) + (1 : ℝ) / Real.sqrt (2 : ℝ)) - (m : ℝ) * Real.sqrt (2 : ℝ) := by
      have step7 : (Real.sqrt (2 : ℝ) * Real.sqrt (2 : ℝ)) * (m : ℝ) * (Real.sqrt (2 : ℝ))⁻¹ = (m : ℝ) * Real.sqrt (2 : ℝ) * (Real.sqrt (2 : ℝ) * (Real.sqrt (2 : ℝ))⁻¹) := by
        ring
      rw [step7]
    _ = ((m : ℝ) * Real.sqrt (2 : ℝ) * 1 + (1 : ℝ) / Real.sqrt (2 : ℝ)) - (m : ℝ) * Real.sqrt (2 : ℝ) := by
      have step8 : Real.sqrt (2 : ℝ) * (Real.sqrt (2 : ℝ))⁻¹ = 1 := by
        have hz : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
        exact mul_inv_cancel₀ hz
      rw [step8]
    _ = ((m : ℝ) * Real.sqrt (2 : ℝ) + (1 : ℝ) / Real.sqrt (2 : ℝ)) - (m : ℝ) * Real.sqrt (2 : ℝ) := by
      have step10 : (m : ℝ) * Real.sqrt (2 : ℝ) * 1 = (m : ℝ) * Real.sqrt (2 : ℝ) := by
        rw [mul_one]
      rw [step10]
    _ = ((m : ℝ) * Real.sqrt (2 : ℝ) + (1 : ℝ) / Real.sqrt (2 : ℝ)) + -((m : ℝ) * Real.sqrt (2 : ℝ)) := by
      have step12 : ((m : ℝ) * Real.sqrt (2 : ℝ) + (1 : ℝ) / Real.sqrt (2 : ℝ)) - (m : ℝ) * Real.sqrt (2 : ℝ) = ((m : ℝ) * Real.sqrt (2 : ℝ) + (1 : ℝ) / Real.sqrt (2 : ℝ)) + -((m : ℝ) * Real.sqrt (2 : ℝ)) := by
        rw [sub_eq_add_neg]
      rw [step12]
    _ = ((1 : ℝ) / Real.sqrt (2 : ℝ) + (m : ℝ) * Real.sqrt (2 : ℝ)) + -((m : ℝ) * Real.sqrt (2 : ℝ)) := by
      have step14 : (m : ℝ) * Real.sqrt (2 : ℝ) + (1 : ℝ) / Real.sqrt (2 : ℝ) = (1 : ℝ) / Real.sqrt (2 : ℝ) + (m : ℝ) * Real.sqrt (2 : ℝ) := by
        rw [add_comm]
      rw [step14]
    _ = (1 : ℝ) / Real.sqrt (2 : ℝ) + ((m : ℝ) * Real.sqrt (2 : ℝ) + -((m : ℝ) * Real.sqrt (2 : ℝ))) := by
      have step16 : ((1 : ℝ) / Real.sqrt (2 : ℝ) + (m : ℝ) * Real.sqrt (2 : ℝ)) + -((m : ℝ) * Real.sqrt (2 : ℝ)) = (1 : ℝ) / Real.sqrt (2 : ℝ) + ((m : ℝ) * Real.sqrt (2 : ℝ) + -((m : ℝ) * Real.sqrt (2 : ℝ))) := by
        rw [add_assoc]
      rw [step16]
    _ = (1 : ℝ) / Real.sqrt (2 : ℝ) + ((m : ℝ) * Real.sqrt (2 : ℝ) - (m : ℝ) * Real.sqrt (2 : ℝ)) := by
      have step17 : (m : ℝ) * Real.sqrt (2 : ℝ) + -((m : ℝ) * Real.sqrt (2 : ℝ)) = (m : ℝ) * Real.sqrt (2 : ℝ) - (m : ℝ) * Real.sqrt (2 : ℝ) := by
        rw [← sub_eq_add_neg]
      rw [step17]
    _ = (1 : ℝ) / Real.sqrt (2 : ℝ) + 0 := by
      have step18 : (m : ℝ) * Real.sqrt (2 : ℝ) - (m : ℝ) * Real.sqrt (2 : ℝ) = 0 := by
        rw [sub_self]
      rw [step18]
    _ = (1 : ℝ) / Real.sqrt (2 : ℝ) := by
      have step20 : (1 : ℝ) / Real.sqrt (2 : ℝ) + 0 = (1 : ℝ) / Real.sqrt (2 : ℝ) := by
        rw [add_zero]
      rw [step20]

lemma imo_2025_p5_0_1
  (m : ℕ)
  (xs' : ℕ → ℝ)
  (h_step8 : ∀ (K : ℕ), ∑ k ∈ Finset.range ((2 : ℕ) * K + (1 : ℕ)), xs' k =
      ∑ j ∈ Finset.range K, (xs' ((2 : ℕ) * j) + xs' ((2 : ℕ) * j + (1 : ℕ))) + xs' ((2 : ℕ) * K))
  (h_step9 : (m : ℝ) * Real.sqrt (2 : ℝ) ≤ ∑ j ∈ Finset.range m, (xs' ((2 : ℕ) * j) + xs' ((2 : ℕ) * j + (1 : ℕ)))) :
  (m : ℝ) * Real.sqrt (2 : ℝ) + xs' ((2 : ℕ) * m) ≤ ∑ k ∈ Finset.range ((2 : ℕ) * m + (1 : ℕ)), xs' k := by
  have h2 : ∑ k ∈ Finset.range ((2 : ℕ) * m + (1 : ℕ)), xs' k =
      ∑ j ∈ Finset.range m, (xs' ((2 : ℕ) * j) + xs' ((2 : ℕ) * j + (1 : ℕ))) + xs' ((2 : ℕ) * m) :=
    h_step8 m
  have h3 : (m : ℝ) * Real.sqrt (2 : ℝ) + xs' ((2 : ℕ) * m) ≤
      ∑ j ∈ Finset.range m, (xs' ((2 : ℕ) * j) + xs' ((2 : ℕ) * j + (1 : ℕ))) + xs' ((2 : ℕ) * m) := by
    linarith [h_step9]
  have h4 : ∑ j ∈ Finset.range m, (xs' ((2 : ℕ) * j) + xs' ((2 : ℕ) * j + (1 : ℕ))) + xs' ((2 : ℕ) * m) =
      ∑ k ∈ Finset.range ((2 : ℕ) * m + (1 : ℕ)), xs' k :=
    h2.symm
  calc
    (m : ℝ) * Real.sqrt (2 : ℝ) + xs' ((2 : ℕ) * m)
      ≤ ∑ j ∈ Finset.range m, (xs' ((2 : ℕ) * j) + xs' ((2 : ℕ) * j + (1 : ℕ))) + xs' ((2 : ℕ) * m) := h3
    _ = ∑ k ∈ Finset.range ((2 : ℕ) * m + (1 : ℕ)), xs' k := h4

lemma imo_2025_p5_0_0
  (xs : ℕ → ℝ)
  (K : ℕ)
  (ih : ∑ k ∈ Finset.range ((2 : ℕ) * K + (1 : ℕ)), xs k =
    ∑ j ∈ Finset.range K, (xs ((2 : ℕ) * j) + xs ((2 : ℕ) * j + (1 : ℕ))) + xs ((2 : ℕ) * K)) :
  ∑ k ∈ Finset.range ((2 : ℕ) * (K + (1 : ℕ)) + (1 : ℕ)), xs k =
    ∑ j ∈ Finset.range (K + (1 : ℕ)), (xs ((2 : ℕ) * j) + xs ((2 : ℕ) * j + (1 : ℕ))) + xs ((2 : ℕ) * (K + (1 : ℕ))) := by
  have step2 : (2 : ℕ) * (K + (1 : ℕ)) + (1 : ℕ) = ((2 : ℕ) * K + (1 : ℕ)) + 1 + 1 := by ring
  rw [step2]
  rw [Finset.sum_range_succ]
  rw [Finset.sum_range_succ]
  rw [ih]
  rw [Finset.sum_range_succ]
  have step8_1 : (2 : ℕ) * (K + (1 : ℕ)) = (2 : ℕ) * K + 2 := by ring
  rw [step8_1]
  have step8_2 : ((2 : ℕ) * K + (1 : ℕ)) + 1 = (2 : ℕ) * K + 2 := by ring
  rw [step8_2]
  ring

lemma imo_2025_p5_0
  (lam : ℝ)
  (hlam_pos : (0 : ℝ) < lam)
  (alice : AliceStrategy)
  (hwins : AliceStrategy.Wins lam alice)
  (hc : ¬(1 : ℝ) / Real.sqrt (2 : ℝ) < lam)
  (hle : lam ≤ (1 : ℝ) / Real.sqrt (2 : ℝ))
  (bazza_strat : BazzaStrategy)
  (h_bazza_strat : bazza_strat = fun (n : ℕ) (xs : Fin ((2 : ℕ) * n + (1 : ℕ)) → NNReal) =>
    let x_prev : ℝ := (xs ⟨(2 : ℕ) * n, by omega⟩ : ℝ);
    ⟨Real.sqrt (max (0 : ℝ) ((2 : ℝ) - x_prev ^ (2 : ℕ))), Real.sqrt_nonneg _⟩) :
  ¬∃ (n : ℕ), IsLeast {m : ℕ | ¬ValidMove lam (play alice bazza_strat) m} n ∧ Odd n := by
  rintro ⟨n, hn_least, hn_odd⟩
  let xs' : ℕ → ℝ := fun k => (play alice bazza_strat k : ℝ)
  rcases hn_odd with ⟨m, rfl⟩
  have h_valid_lt : ∀ k < 2 * m + 1, ValidMove lam (play alice bazza_strat) k := by
    intro k hk
    by_contra h_not_valid
    have h_in_S : k ∈ {m : ℕ | ¬ValidMove lam (play alice bazza_strat) m} := h_not_valid
    have h_le := hn_least.right h_in_S
    omega
  have h_bazza_apply : ∀ j, xs' (2 * j + 1) = Real.sqrt (max 0 (2 - (xs' (2 * j))^2)) := by
    intro j
    have h_mod : ¬ ((2 * j + 1) % 2 = 0) := by omega
    have h_div : (2 * j + 1) / 2 = j := by omega
    have h_play : play alice bazza_strat (2 * j + 1) = bazza_strat j (fun k => play alice bazza_strat k) := by
      rw [play, if_neg h_mod, h_div]
    have h_bazza_val : (bazza_strat j (fun k => play alice bazza_strat k) : ℝ) = Real.sqrt (max 0 (2 - (play alice bazza_strat (2 * j) : ℝ)^2)) := by
      rw [h_bazza_strat]
      dsimp only
      rfl
    calc xs' (2 * j + 1) = (play alice bazza_strat (2 * j + 1) : ℝ) := rfl
      _ = (bazza_strat j (fun k => play alice bazza_strat k) : ℝ) := by rw [h_play]
      _ = Real.sqrt (max 0 (2 - (play alice bazza_strat (2 * j) : ℝ)^2)) := h_bazza_val
      _ = Real.sqrt (max 0 (2 - (xs' (2 * j))^2)) := rfl
  have h_step4 : ∀ j, (xs' (2 * j + 1))^2 = max 0 (2 - (xs' (2 * j))^2) := by
    intro j
    rw [h_bazza_apply j]
    exact Real.sq_sqrt (le_max_left 0 _)
  have h_step4_ineq : ∀ j, (xs' (2 * j + 1))^2 ≥ 2 - (xs' (2 * j))^2 := by
    intro j
    rw [h_step4 j]
    exact le_max_right 0 _
  have h_step5 : ∀ j, (xs' (2 * j))^2 + (xs' (2 * j + 1))^2 ≥ 2 := by
    intro j
    linarith [h_step4_ineq j]
  have h_step6 : ∀ j, (xs' (2 * j) + xs' (2 * j + 1))^2 = (xs' (2 * j))^2 + (xs' (2 * j + 1))^2 + 2 * xs' (2 * j) * xs' (2 * j + 1) := by
    intro j
    ring
  have h_step6_pos : ∀ j, 0 ≤ 2 * xs' (2 * j) * xs' (2 * j + 1) := by
    intro j
    positivity
  have h_step7_sq : ∀ j, (xs' (2 * j) + xs' (2 * j + 1))^2 ≥ 2 := by
    intro j
    calc
      (xs' (2 * j) + xs' (2 * j + 1))^2 = (xs' (2 * j))^2 + (xs' (2 * j + 1))^2 + 2 * xs' (2 * j) * xs' (2 * j + 1) := h_step6 j
      _ ≥ 2 + 0 := add_le_add (h_step5 j) (h_step6_pos j)
      _ = 2 := add_zero 2
  have h_step7 : ∀ j, xs' (2 * j) + xs' (2 * j + 1) ≥ Real.sqrt 2 := by
    intro j
    have h_sq := h_step7_sq j
    have h_root := Real.sqrt_le_sqrt h_sq
    have h_sqrt_sq : Real.sqrt ((xs' (2 * j) + xs' (2 * j + 1))^2) = xs' (2 * j) + xs' (2 * j + 1) := by
      apply Real.sqrt_sq
      positivity
    rwa [h_sqrt_sq] at h_root
  have h_step8 : ∀ K, ∑ k ∈ Finset.range (2 * K + 1), xs' k = (∑ j ∈ Finset.range K, (xs' (2 * j) + xs' (2 * j + 1))) + xs' (2 * K) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      exact imo_2025_p5_0_0 xs' K ih
  have h_step9 : (m : ℝ) * Real.sqrt 2 ≤ ∑ j ∈ Finset.range m, (xs' (2 * j) + xs' (2 * j + 1)) := by
    calc
      (m : ℝ) * Real.sqrt 2 = ∑ j ∈ Finset.range m, Real.sqrt 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range m, (xs' (2 * j) + xs' (2 * j + 1)) := Finset.sum_le_sum (fun j _ => h_step7 j)
  have h_step10 : (m : ℝ) * Real.sqrt 2 + xs' (2 * m) ≤ ∑ k ∈ Finset.range (2 * m + 1), xs' k := by
    exact imo_2025_p5_0_1 m xs' h_step8 h_step9
  have h_step11_valid : ValidMove lam (play alice bazza_strat) (2 * m) := h_valid_lt (2 * m) (by omega)
  have h_step11 : ∑ k ∈ Finset.range (2 * m + 1), xs' k ≤ lam * ((2 * m + 1 : ℕ) : ℝ) := by
    have h_even : Even (2 * m) := even_two_mul m
    have h_val := h_step11_valid
    rw [ValidMove, if_pos h_even] at h_val
    have h_val_real : (∑ k ∈ Finset.Iic (2 * m), (play alice bazza_strat k : ℝ)) ≤ lam * ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast h_val
    have h_Iic_eq : Finset.Iic (2 * m) = Finset.range (2 * m + 1) := by ext x; simp only [Finset.mem_Iic, Finset.mem_range]; omega
    rwa [h_Iic_eq] at h_val_real
  have h_step12 : lam * ((2 * m + 1 : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) / Real.sqrt 2 := by
    have h_comp : lam * ((2 * m + 1 : ℕ) : ℝ) ≤ (1 / Real.sqrt 2) * ((2 * m + 1 : ℕ) : ℝ) := by exact mul_le_mul_of_nonneg_right hle (by positivity)
    have h_eq : (1 / Real.sqrt 2) * ((2 * m + 1 : ℕ) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) / Real.sqrt 2 := by ring
    rwa [h_eq] at h_comp
  have h_step13 : (m : ℝ) * Real.sqrt 2 + xs' (2 * m) ≤ ((2 * m + 1 : ℕ) : ℝ) / Real.sqrt 2 := by
    calc
      (m : ℝ) * Real.sqrt 2 + xs' (2 * m) ≤ ∑ k ∈ Finset.range (2 * m + 1), xs' k := h_step10
      _ ≤ lam * ((2 * m + 1 : ℕ) : ℝ) := h_step11
      _ ≤ ((2 * m + 1 : ℕ) : ℝ) / Real.sqrt 2 := h_step12
  have h_step14 : xs' (2 * m) ≤ ((2 * m + 1 : ℕ) : ℝ) / Real.sqrt 2 - (m : ℝ) * Real.sqrt 2 := by
    linarith [h_step13]
  have h_step15 : xs' (2 * m) ≤ 1 / Real.sqrt 2 := by
    have h_eq : ((2 * m + 1 : ℕ) : ℝ) / Real.sqrt 2 - m * Real.sqrt 2 = 1 / Real.sqrt 2 := by
      have hd : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
      exact imo_2025_p5_0_2 m
    linarith [h_step14]
  have h_step16 : (xs' (2 * m))^2 ≤ 1 / 2 := by
    calc (xs' (2 * m))^2
      _ ≤ (1 / Real.sqrt 2)^2 := by
        have h_pos : 0 ≤ xs' (2 * m) := NNReal.coe_nonneg _
        nlinarith [h_pos, h_step15]
      _ = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have h_step17 : 2 - (xs' (2 * m))^2 ≥ 3 / 2 := by linarith [h_step16]
  have h_step18 : max 0 (2 - (xs' (2 * m))^2) = 2 - (xs' (2 * m))^2 := by apply max_eq_right; linarith [h_step17]
  have h_step19 : (xs' (2 * m + 1))^2 = 2 - (xs' (2 * m))^2 := by
    have h4 := h_step4 m
    rwa [h_step18] at h4
  have h_step20 : (xs' (2 * m))^2 + (xs' (2 * m + 1))^2 = 2 := by linarith [h_step19]
  have h_step23 : (∑ k ∈ Finset.range (2 * m + 2), (xs' k)^2) = (∑ k ∈ Finset.range (2 * m), (xs' k)^2) + (xs' (2 * m))^2 + (xs' (2 * m + 1))^2 := by
    calc ∑ k ∈ Finset.range (2 * m + 2), (xs' k)^2
      _ = ∑ k ∈ Finset.range (2 * m + 1 + 1), (xs' k)^2 := rfl
      _ = (∑ k ∈ Finset.range (2 * m + 1), (xs' k)^2) + (xs' (2 * m + 1))^2 := by rw [Finset.sum_range_succ]
      _ = ((∑ k ∈ Finset.range (2 * m), (xs' k)^2) + (xs' (2 * m))^2) + (xs' (2 * m + 1))^2 := by
        have h_succ : ∑ k ∈ Finset.range (2 * m + 1), (xs' k)^2 = (∑ k ∈ Finset.range (2 * m), (xs' k)^2) + (xs' (2 * m))^2 := by rw [Finset.sum_range_succ]
        rw [h_succ]
      _ = (∑ k ∈ Finset.range (2 * m), (xs' k)^2) + (xs' (2 * m))^2 + (xs' (2 * m + 1))^2 := by ring
  have h_step25 : ∑ k ∈ Finset.range (2 * m), (xs' k)^2 ≤ 2 * m := by
    exact imo_2025_p5_0_3 lam alice bazza_strat xs' rfl m h_valid_lt
  have h_step26 : ∑ k ∈ Finset.range (2 * m + 2), (xs' k)^2 ≤ 2 * m + 2 := by
    calc
      ∑ k ∈ Finset.range (2 * m + 2), (xs' k)^2 = (∑ k ∈ Finset.range (2 * m), (xs' k)^2) + ((xs' (2 * m))^2 + (xs' (2 * m + 1))^2) := by rw [h_step23]; ring
      _ = (∑ k ∈ Finset.range (2 * m), (xs' k)^2) + 2 := by rw [h_step20]
      _ ≤ (2 * m : ℝ) + 2 := by linarith [h_step25]
  have h_step27_odd : ¬ Even (2 * m + 1) := by rintro ⟨k, hk⟩; omega
  have h_step27 : ValidMove lam (play alice bazza_strat) (2 * m + 1) := by
    rw [ValidMove, if_neg h_step27_odd]
    have h_leq_real : (∑ k ∈ Finset.range (2 * m + 2), (play alice bazza_strat k : ℝ)^2) ≤ ((2 * m + 1 : ℕ) : ℝ) + 1 := by
      have h_eq_rhs : ((2 * m + 1 : ℕ) : ℝ) + 1 = (2 * m : ℝ) + 2 := by push_cast; ring
      linarith [h_step26, h_eq_rhs]
    have h_Iic_eq : Finset.Iic (2 * m + 1) = Finset.range (2 * m + 2) := by ext x; simp only [Finset.mem_Iic, Finset.mem_range]; omega
    rw [← h_Iic_eq] at h_leq_real
    exact_mod_cast h_leq_real
  exact hn_least.1 h_step27

lemma imo_2025_p5_2_8 (lam : ℝ) (y : ℕ → NNReal) (F : Set ℕ)
  (h_F : F = ({m : ℕ | ¬ValidMove lam y m} : Set ℕ))
  (hy0 : (y (0 : ℕ) : ℝ) = lam) :
  (0 : ℕ) ∉ F := by
  subst h_F
  simp only [Set.mem_setOf_eq, not_not]
  unfold ValidMove
  have h_even : Even (0 : ℕ) := ⟨0, rfl⟩
  rw [if_pos h_even]
  have h_sum : ∑ k ∈ Finset.Iic (0 : ℕ), y k = y 0 := by
    refine Finset.sum_eq_single 0 ?_ ?_
    .
      intro b hb hneq
      simp only [Finset.mem_Iic] at hb
      exfalso
      omega
    .
      intro h
      simp only [Finset.mem_Iic] at h
      exfalso
      omega
  rw [h_sum]
  rw [hy0]
  push_cast
  simp

lemma imo_2025_p5_2_5 (lam : ℝ)
  (hlam_gt : (1 : ℝ) / Real.sqrt (2 : ℝ) < lam)
  (h0 : (0 : ℝ) < (1 : ℝ) / Real.sqrt (2 : ℝ))
  (hlam_pos : (0 : ℝ) < lam)
  (y : ℕ → NNReal)
  (hy0 : (y (0 : ℕ) : ℝ) = lam)
  (A_odd : ∀ (n_1 : ℕ), (1 : ℕ) ≤ n_1 → (ValidMove lam y ((2 : ℕ) * n_1 - (1 : ℕ)) ↔ ∑ k ∈ Finset.range ((2 : ℕ) * n_1), (y k : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) * (n_1 : ℝ)))
  (A_even : ∀ (m : ℕ), ValidMove lam y ((2 : ℕ) * m) ↔ ∑ k ∈ Finset.range ((2 : ℕ) * m + (1 : ℕ)), (y k : ℝ) ≤ lam * ((2 : ℝ) * (m : ℝ) + (1 : ℝ)))
  (H_lt : ∀ (n_1 : ℕ), (1 : ℕ) ≤ n_1 → ∑ j ∈ Finset.range n_1, (y ((2 : ℕ) * j + (1 : ℕ)) : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) * (n_1 : ℝ) - lam ^ (2 : ℕ) → ∑ j ∈ Finset.range n_1, (y ((2 : ℕ) * j + (1 : ℕ)) : ℝ) < (2 : ℝ) * (n_1 : ℝ) * lam)
  (n : ℕ)
  (hn_pos : (1 : ℕ) ≤ n)
  (h_prev : ValidMove lam y ((2 : ℕ) * n - (1 : ℕ)))
  (h_odd_true : lam ^ (2 : ℕ) + ∑ j ∈ Finset.range n, (y ((2 : ℕ) * j + (1 : ℕ)) : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) * (n : ℝ))
  (h_sum_odd_bound : ∑ k ∈ Finset.range ((2 : ℕ) * n), (y k : ℝ) ^ (2 : ℕ) = lam ^ (2 : ℕ) + ∑ j ∈ Finset.range n, (y ((2 : ℕ) * j + (1 : ℕ)) : ℝ) ^ (2 : ℕ))
  (hm_sq : ∑ j ∈ Finset.range n, (y ((2 : ℕ) * j + (1 : ℕ)) : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) * (n : ℝ) - lam ^ (2 : ℕ))
  (S_odds : ℝ)
  (h_S_odds : S_odds = ∑ j ∈ Finset.range n, (y ((2 : ℕ) * j + (1 : ℕ)) : ℝ))
  (h_sum_lt : S_odds < (2 : ℝ) * (n : ℝ) * lam)
  (hN_pos : (0 : ℕ) < n)
  (hN_prop : (2 : ℝ) * ((n : ℝ) + (1 : ℝ)) ^ (2 : ℕ) / ((4 : ℝ) * (n : ℝ) ^ (2 : ℕ) + (n : ℝ) + (1 : ℝ)) < lam ^ (2 : ℕ))
  (ym_eq_0 : ∀ (m : ℕ), (0 : ℕ) < m → m < n → (y ((2 : ℕ) * m) : ℝ) = (0 : ℝ))
  (yN_eq : (y ((2 : ℕ) * n) : ℝ) = max (0 : ℝ) (lam * ((2 : ℝ) * (n : ℝ) + (1 : ℝ)) - ∑ j ∈ Finset.range ((2 : ℕ) * n), (y j : ℝ)))
  (sum_evens_fn : ∀ (m : ℕ) (F_fn : ℝ → ℝ), F_fn (0 : ℝ) = (0 : ℝ) → (1 : ℕ) ≤ m → m ≤ n → ∑ j ∈ Finset.range m, F_fn (y ((2 : ℕ) * j) : ℝ) = F_fn lam)
  (sum_evens_sq : ∀ (m : ℕ), (1 : ℕ) ≤ m → m ≤ n → ∑ j ∈ Finset.range m, (y ((2 : ℕ) * j) : ℝ) ^ (2 : ℕ) = lam ^ (2 : ℕ))
  (sum_evens_lin : ∀ (m : ℕ), (1 : ℕ) ≤ m → m ≤ n → ∑ j ∈ Finset.range m, (y ((2 : ℕ) * j) : ℝ) = lam)
  (hn_le_N : n ≤ n) :
  ValidMove lam y ((2 : ℕ) * n) := by
  have step1 : ValidMove lam y (2 * n) ↔ ∑ k ∈ Finset.range (2 * n + 1), (y k : ℝ) ≤ lam * (2 * (n : ℝ) + 1) := A_even n
  have step2_gen : ∀ m, ∑ k ∈ Finset.range (2 * m), (y k : ℝ) = ∑ j ∈ Finset.range m, (y (2 * j) : ℝ) + ∑ j ∈ Finset.range m, (y (2 * j + 1) : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ d ih =>
      have eq1 : 2 * (d + 1) = 2 * d + 1 + 1 := by omega
      have sum1 : ∑ k ∈ Finset.range (2 * d + 1 + 1), (y k : ℝ) = ∑ k ∈ Finset.range (2 * d + 1), (y k : ℝ) + (y (2 * d + 1) : ℝ) := Finset.sum_range_succ (fun k => (y k : ℝ)) (2 * d + 1)
      have sum2 : ∑ k ∈ Finset.range (2 * d + 1), (y k : ℝ) = ∑ k ∈ Finset.range (2 * d), (y k : ℝ) + (y (2 * d) : ℝ) := Finset.sum_range_succ (fun k => (y k : ℝ)) (2 * d)
      have sum3 : ∑ j ∈ Finset.range (d + 1), (y (2 * j) : ℝ) = ∑ j ∈ Finset.range d, (y (2 * j) : ℝ) + (y (2 * d) : ℝ) := Finset.sum_range_succ (fun j => (y (2 * j) : ℝ)) d
      have sum4 : ∑ j ∈ Finset.range (d + 1), (y (2 * j + 1) : ℝ) = ∑ j ∈ Finset.range d, (y (2 * j + 1) : ℝ) + (y (2 * d + 1) : ℝ) := Finset.sum_range_succ (fun j => (y (2 * j + 1) : ℝ)) d
      calc
        ∑ k ∈ Finset.range (2 * (d + 1)), (y k : ℝ)
          = ∑ k ∈ Finset.range (2 * d + 1 + 1), (y k : ℝ) := by rw [eq1]
        _ = ∑ k ∈ Finset.range (2 * d + 1), (y k : ℝ) + (y (2 * d + 1) : ℝ) := by rw [sum1]
        _ = ∑ k ∈ Finset.range (2 * d), (y k : ℝ) + (y (2 * d) : ℝ) + (y (2 * d + 1) : ℝ) := by rw [sum2]
        _ = ∑ j ∈ Finset.range d, (y (2 * j) : ℝ) + ∑ j ∈ Finset.range d, (y (2 * j + 1) : ℝ) + (y (2 * d) : ℝ) + (y (2 * d + 1) : ℝ) := by rw [ih]
        _ = (∑ j ∈ Finset.range d, (y (2 * j) : ℝ) + (y (2 * d) : ℝ)) + (∑ j ∈ Finset.range d, (y (2 * j + 1) : ℝ) + (y (2 * d + 1) : ℝ)) := by ring
        _ = ∑ j ∈ Finset.range (d + 1), (y (2 * j) : ℝ) + ∑ j ∈ Finset.range (d + 1), (y (2 * j + 1) : ℝ) := by rw [←sum3, ←sum4]
  have step2 : ∑ k ∈ Finset.range (2 * n), (y k : ℝ) = ∑ j ∈ Finset.range n, (y (2 * j) : ℝ) + ∑ j ∈ Finset.range n, (y (2 * j + 1) : ℝ) := step2_gen n
  have step3 : ∑ j ∈ Finset.range n, (y (2 * j) : ℝ) = lam := sum_evens_lin n hn_pos hn_le_N
  have step4 : ∑ j ∈ Finset.range n, (y (2 * j + 1) : ℝ) = S_odds := h_S_odds.symm
  have step5 : ∑ k ∈ Finset.range (2 * n), (y k : ℝ) = lam + S_odds := by
    rw [step2, step3, step4]
  have step6 : lam + S_odds < lam + 2 * (n : ℝ) * lam := by linarith [h_sum_lt]
  have step7 : lam + 2 * (n : ℝ) * lam = lam * (2 * (n : ℝ) + 1) := by ring
  have step8 : ∑ k ∈ Finset.range (2 * n), (y k : ℝ) < lam * (2 * (n : ℝ) + 1) := by
    calc
      ∑ k ∈ Finset.range (2 * n), (y k : ℝ) = lam + S_odds := step5
      _ < lam + 2 * (n : ℝ) * lam := step6
      _ = lam * (2 * (n : ℝ) + 1) := step7
  have step9 : (0 : ℝ) < lam * (2 * (n : ℝ) + 1) - ∑ k ∈ Finset.range (2 * n), (y k : ℝ) := sub_pos.mpr step8
  have step10 : (y (2 * n) : ℝ) = max (0 : ℝ) (lam * (2 * (n : ℝ) + 1) - ∑ j ∈ Finset.range (2 * n), (y j : ℝ)) := yN_eq
  have step11 : (y (2 * n) : ℝ) = lam * (2 * (n : ℝ) + 1) - ∑ j ∈ Finset.range (2 * n), (y j : ℝ) := by
    rw [step10]
    exact max_eq_right (le_of_lt step9)
  have step12 : ∑ k ∈ Finset.range (2 * n + 1), (y k : ℝ) = ∑ j ∈ Finset.range (2 * n), (y j : ℝ) + (y (2 * n) : ℝ) := Finset.sum_range_succ (fun (k : ℕ) => (y k : ℝ)) (2 * n)
  have step13 : ∑ k ∈ Finset.range (2 * n + 1), (y k : ℝ) = ∑ j ∈ Finset.range (2 * n), (y j : ℝ) + (lam * (2 * (n : ℝ) + 1) - ∑ j ∈ Finset.range (2 * n), (y j : ℝ)) := by
    rw [step12, step11]
  have step14 : ∑ k ∈ Finset.range (2 * n + 1), (y k : ℝ) = lam * (2 * (n : ℝ) + 1) := by
    calc
      ∑ k ∈ Finset.range (2 * n + 1), (y k : ℝ)
        = ∑ j ∈ Finset.range (2 * n), (y j : ℝ) + (lam * (2 * (n : ℝ) + 1) - ∑ j ∈ Finset.range (2 * n), (y j : ℝ)) := step13
      _ = lam * (2 * (n : ℝ) + 1) := by ring
  have step15 : ∑ k ∈ Finset.range (2 * n + 1), (y k : ℝ) ≤ lam * (2 * (n : ℝ) + 1) := le_of_eq step14
  have step16 : ValidMove lam y (2 * n) := by
    rw [step1]
    exact step15
  exact step16

lemma imo_2025_p5_2_1 (lam : ℝ)
  (hlam_gt : (1 : ℝ) / Real.sqrt (2 : ℝ) < lam)
  (h0 : (0 : ℝ) < (1 : ℝ) / Real.sqrt (2 : ℝ))
  (hlam_pos : (0 : ℝ) < lam)
  (N : ℕ)
  (hN_pos : (0 : ℕ) < N)
  (hN_prop : (2 : ℝ) * ((N : ℝ) + (1 : ℝ)) ^ 2 / ((4 : ℝ) * (N : ℝ) ^ 2 + (N : ℝ) + (1 : ℝ)) < lam ^ 2)
  (alice_strat : AliceStrategy)
  (h_alice_strat : alice_strat = fun (n : ℕ) (xs : Fin (2 * n) → NNReal) =>
    if hn : n = 0 then ⟨max (0 : ℝ) lam, le_max_left (0 : ℝ) lam⟩
    else if hn2 : n < N then ⟨(0 : ℝ), le_refl (0 : ℝ)⟩
    else if hn3 : n = N then
      let S := ∑ j : Fin (2 * n), (xs j : ℝ);
      ⟨max (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S), le_max_left (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S)⟩
    else ⟨(0 : ℝ), le_refl (0 : ℝ)⟩)
  (bazza : BazzaStrategy)
  (y : ℕ → NNReal)
  (hy_def : y = play alice_strat bazza)
  (hy0 : (y (0 : ℕ) : ℝ) = lam) :
  ∀ (m : ℕ), (0 : ℕ) < m → m < N → (y ((2 : ℕ) * m) : ℝ) = (0 : ℝ) := by
  intro m hm0 hmN
  rw [hy_def]
  unfold play
  have hmod : (2 * m) % 2 = 0 := by omega
  rw [if_pos hmod]
  have hdiv : (2 * m) / 2 = m := by omega
  have hm_neq_0 : m ≠ 0 := by omega
  have hm_lt_N : m < N := hmN
  simp [hdiv, h_alice_strat, hm_neq_0, hm_lt_N]

lemma imo_2025_p5_2_4 (lam : ℝ) (y : ℕ → NNReal) :
  ∀ (n : ℕ),
    (1 : ℕ) ≤ n →
      (ValidMove lam y ((2 : ℕ) * n - (1 : ℕ)) ↔ ∑ k ∈ Finset.range ((2 : ℕ) * n), (y k : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) * (n : ℝ)) := by
  intro n hn
  have h_ne : ¬ Even ((2 : ℕ) * n - (1 : ℕ)) := by
    rintro ⟨k, hk⟩
    omega
  have h_range : Finset.Iic ((2 : ℕ) * n - (1 : ℕ)) = Finset.range ((2 : ℕ) * n) := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_range]
    omega
  rw [ValidMove, if_neg h_ne, h_range]
  have h_succ : (((((2 : ℕ) * n - (1 : ℕ) : ℕ) : NNReal) + (1 : NNReal))) = (((2 : ℕ) * n : ℕ) : NNReal) := by
    exact_mod_cast (by omega : (2 : ℕ) * n - 1 + 1 = (2 : ℕ) * n)
  rw [h_succ]
  rw [← NNReal.coe_le_coe]
  push_cast
  rfl

lemma imo_2025_p5_2_2 (lam : ℝ)
  (hlam_gt : (1 : ℝ) / Real.sqrt (2 : ℝ) < lam)
  (h0 : (0 : ℝ) < (1 : ℝ) / Real.sqrt (2 : ℝ))
  (hlam_pos : (0 : ℝ) < lam)
  (N : ℕ)
  (hN_pos : (0 : ℕ) < N)
  (hN_prop : (2 : ℝ) * ((N : ℝ) + (1 : ℝ)) ^ 2 / ((4 : ℝ) * (N : ℝ) ^ 2 + (N : ℝ) + (1 : ℝ)) < lam ^ 2)
  (alice_strat : AliceStrategy)
  (h_alice_strat : alice_strat = fun (n : ℕ) (xs : Fin (2 * n) → NNReal) =>
    if hn : n = 0 then ⟨max (0 : ℝ) lam, le_max_left (0 : ℝ) lam⟩
    else if hn2 : n < N then ⟨(0 : ℝ), le_refl (0 : ℝ)⟩
    else if hn3 : n = N then
      let S := ∑ j : Fin (2 * n), (xs j : ℝ);
      ⟨max (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S), le_max_left (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S)⟩
    else ⟨(0 : ℝ), le_refl (0 : ℝ)⟩)
  (bazza : BazzaStrategy)
  (y : ℕ → NNReal)
  (hy : y = play alice_strat bazza) :
  (y ((2 : ℕ) * N) : ℝ) = max (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - ∑ j ∈ Finset.range ((2 : ℕ) * N), (y j : ℝ)) := by
  have step2 : y ((2 : ℕ) * N) = play alice_strat bazza ((2 : ℕ) * N) := by
    rw [hy]
  have step3 : ((2 : ℕ) * N) % 2 = 0 := by
    omega
  have step4 : play alice_strat bazza ((2 : ℕ) * N) = alice_strat (((2 : ℕ) * N) / 2) (fun k ↦ play alice_strat bazza k) := by
    calc play alice_strat bazza ((2 : ℕ) * N)
      _ = if ((2 : ℕ) * N) % 2 = 0 then alice_strat (((2 : ℕ) * N) / 2) fun k ↦ play alice_strat bazza k
          else bazza (((2 : ℕ) * N) / 2) fun k ↦ play alice_strat bazza k := by rw [play]
      _ = alice_strat (((2 : ℕ) * N) / 2) (fun k ↦ play alice_strat bazza k) := by rw [if_pos step3]
  have step5_div : ((2 : ℕ) * N) / 2 = N := by
    omega
  have step6 : alice_strat N (fun k ↦ play alice_strat bazza k) = alice_strat N (fun k ↦ y k) := by
    have h_fun : (fun (k : Fin ((2 : ℕ) * N)) ↦ play alice_strat bazza k) = (fun (k : Fin ((2 : ℕ) * N)) ↦ y k) := by
      ext k
      rw [hy]
    rw [h_fun]
  have step7 : alice_strat N (fun k ↦ y k) =
      if hn : N = 0 then ⟨max (0 : ℝ) lam, le_max_left (0 : ℝ) lam⟩
      else if hn2 : N < N then ⟨(0 : ℝ), le_refl (0 : ℝ)⟩
      else if hn3 : N = N then
        let S := ∑ j : Fin ((2 : ℕ) * N), ((fun k ↦ y k) j : ℝ);
        ⟨max (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S), le_max_left (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S)⟩
      else ⟨(0 : ℝ), le_refl (0 : ℝ)⟩ := by
    calc alice_strat N (fun k ↦ y k)
      _ = (fun (n : ℕ) (xs : Fin (2 * n) → NNReal) =>
            if hn : n = 0 then ⟨max (0 : ℝ) lam, le_max_left (0 : ℝ) lam⟩
            else if hn2 : n < N then ⟨(0 : ℝ), le_refl (0 : ℝ)⟩
            else if hn3 : n = N then
              let S := ∑ j : Fin (2 * n), (xs j : ℝ);
              ⟨max (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S), le_max_left (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S)⟩
            else ⟨(0 : ℝ), le_refl (0 : ℝ)⟩) N (fun k ↦ y k) := by rw [h_alice_strat]
      _ = if hn : N = 0 then ⟨max (0 : ℝ) lam, le_max_left (0 : ℝ) lam⟩
          else if hn2 : N < N then ⟨(0 : ℝ), le_refl (0 : ℝ)⟩
          else if hn3 : N = N then
            let S := ∑ j : Fin ((2 : ℕ) * N), ((fun k ↦ y k) j : ℝ);
            ⟨max (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S), le_max_left (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S)⟩
          else ⟨(0 : ℝ), le_refl (0 : ℝ)⟩ := rfl
  have step8 : ¬ (N = 0) := Nat.ne_of_gt hN_pos
  have step9 : ¬ (N < N) := lt_irrefl N
  have step10 : N = N := rfl
  have step11 : alice_strat N (fun k ↦ y k) =
      let S := ∑ j : Fin ((2 : ℕ) * N), ((fun k ↦ y k) j : ℝ);
      ⟨max (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S), le_max_left (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S)⟩ := by
    calc alice_strat N (fun k ↦ y k)
      _ = if hn : N = 0 then ⟨max (0 : ℝ) lam, le_max_left (0 : ℝ) lam⟩
          else if hn2 : N < N then ⟨(0 : ℝ), le_refl (0 : ℝ)⟩
          else if hn3 : N = N then
            let S := ∑ j : Fin ((2 : ℕ) * N), ((fun k ↦ y k) j : ℝ);
            ⟨max (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S), le_max_left (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S)⟩
          else ⟨(0 : ℝ), le_refl (0 : ℝ)⟩ := step7
      _ = if hn2 : N < N then ⟨(0 : ℝ), le_refl (0 : ℝ)⟩
          else if hn3 : N = N then
            let S := ∑ j : Fin ((2 : ℕ) * N), ((fun k ↦ y k) j : ℝ);
            ⟨max (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S), le_max_left (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S)⟩
          else ⟨(0 : ℝ), le_refl (0 : ℝ)⟩ := by rw [dif_neg step8]
      _ = if hn3 : N = N then
            let S := ∑ j : Fin ((2 : ℕ) * N), ((fun k ↦ y k) j : ℝ);
            ⟨max (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S), le_max_left (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S)⟩
          else ⟨(0 : ℝ), le_refl (0 : ℝ)⟩ := by rw [dif_neg step9]
      _ = let S := ∑ j : Fin ((2 : ℕ) * N), ((fun k ↦ y k) j : ℝ);
          ⟨max (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S), le_max_left (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S)⟩ := by rw [dif_pos step10]
  have step12 : alice_strat N (fun k ↦ y k) =
      ⟨max (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - ∑ j : Fin ((2 : ℕ) * N), (y j : ℝ)), le_max_left (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - ∑ j : Fin ((2 : ℕ) * N), (y j : ℝ))⟩ := by
    calc alice_strat N (fun k ↦ y k)
      _ = let S := ∑ j : Fin ((2 : ℕ) * N), ((fun k ↦ y k) j : ℝ);
          ⟨max (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S), le_max_left (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S)⟩ := step11
      _ = ⟨max (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - ∑ j : Fin ((2 : ℕ) * N), (y j : ℝ)), le_max_left (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - ∑ j : Fin ((2 : ℕ) * N), (y j : ℝ))⟩ := rfl
  have step13 : (∑ j : Fin ((2 : ℕ) * N), (y j : ℝ)) = ∑ j ∈ Finset.range ((2 : ℕ) * N), (y j : ℝ) := by
    exact Fin.sum_univ_eq_sum_range (fun (j : ℕ) ↦ (y j : ℝ)) ((2 : ℕ) * N)
  have step14 : alice_strat N (fun k ↦ y k) =
      ⟨max (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - ∑ j ∈ Finset.range ((2 : ℕ) * N), (y j : ℝ)), le_max_left (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - ∑ j ∈ Finset.range ((2 : ℕ) * N), (y j : ℝ))⟩ := by
    rw [step12]
    rw [step13]
  have step15 : y ((2 : ℕ) * N) = ⟨max (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - ∑ j ∈ Finset.range ((2 : ℕ) * N), (y j : ℝ)), le_max_left (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - ∑ j ∈ Finset.range ((2 : ℕ) * N), (y j : ℝ))⟩ := by
    calc y ((2 : ℕ) * N)
      _ = play alice_strat bazza ((2 : ℕ) * N) := step2
      _ = alice_strat (((2 : ℕ) * N) / 2) (fun k ↦ play alice_strat bazza k) := step4
      _ = alice_strat N (fun k ↦ play alice_strat bazza k) := by rw [step5_div]
      _ = alice_strat N (fun k ↦ y k) := step6
      _ = ⟨max (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - ∑ j ∈ Finset.range ((2 : ℕ) * N), (y j : ℝ)), le_max_left (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - ∑ j ∈ Finset.range ((2 : ℕ) * N), (y j : ℝ))⟩ := step14
  have step16 : (y ((2 : ℕ) * N) : ℝ) = max (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - ∑ j ∈ Finset.range ((2 : ℕ) * N), (y j : ℝ)) := by
    rw [step15]
    rfl
  exact step16

lemma imo_2025_p5_2_0 (lam : ℝ)
  (hlam_pos : (0 : ℝ) < lam)
  (N : ℕ)
  (alice_strat : AliceStrategy)
  (h_alice_strat : alice_strat = fun (n : ℕ) (xs : Fin (2 * n) → NNReal) =>
    if hn : n = 0 then ⟨max (0 : ℝ) lam, le_max_left (0 : ℝ) lam⟩
    else if hn2 : n < N then ⟨(0 : ℝ), le_refl (0 : ℝ)⟩
    else if hn3 : n = N then
      let S := ∑ j : Fin (2 * n), (xs j : ℝ);
      ⟨max (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S), le_max_left (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S)⟩
    else ⟨(0 : ℝ), le_refl (0 : ℝ)⟩)
  (bazza : BazzaStrategy)
  (y : ℕ → NNReal)
  (hy : y = play alice_strat bazza) :
  (y (0 : ℕ) : ℝ) = lam := by
  subst hy
  unfold play
  rw [h_alice_strat]
  have h_lam_nonneg : (0 : ℝ) ≤ lam := le_of_lt hlam_pos
  simp [max_eq_right h_lam_nonneg]

lemma imo_2025_p5_2_9
  (lam : ℝ)
  (N : ℕ)
  (y : ℕ → NNReal)
  (A_impl : ∀ (n : ℕ), 1 ≤ n → n ≤ N → ValidMove lam y (2 * n - 1) → ValidMove lam y (2 * n))
  (hA_2N1_false : ∀ (a : (k : ℕ) → k ≤ 2 * N → ValidMove lam y k), ¬ValidMove lam y (2 * N + 1))
  (h0_notin : 0 ∉ ({m : ℕ | ¬ValidMove lam y m} : Set ℕ))
  (hF_nonempty : ({m : ℕ | ¬ValidMove lam y m} : Set ℕ).Nonempty)
  (m : ℕ)
  (hm_eq : m = Nat.find hF_nonempty)
  (hm_mem : m ∈ ({m : ℕ | ¬ValidMove lam y m} : Set ℕ))
  (hm_least : IsLeast ({m : ℕ | ¬ValidMove lam y m} : Set ℕ) m) :
  Odd m := by
  by_contra h_not_odd
  have h_even : m % 2 = 0 := by
    by_contra h
    have h_mod : m % 2 = 1 := by omega
    have h_odd : Odd m := ⟨m / 2, by omega⟩
    exact h_not_odd h_odd
  obtain ⟨k, rfl⟩ : ∃ x, m = 2 * x := ⟨m / 2, by omega⟩
  have hm_neq_zero : 2 * k ≠ 0 := by
    rintro h_zero
    have hm_copy := hm_mem
    rw [h_zero] at hm_copy
    exact h0_notin hm_copy
  have hk_neq_zero : k ≠ 0 := by omega
  have hk_pos : 1 ≤ k := by omega
  have h_valid : ∀ j < 2 * k, ValidMove lam y j := by
    intro j hj
    by_contra h_invalid
    have hj_in : j ∈ ({m : ℕ | ¬ValidMove lam y m} : Set ℕ) := by
      exact h_invalid
    have hm_le_j := hm_least.right hj_in
    omega
  have hk_gt_N : N < k := by
    by_contra! hk_le
    have h_2k_min_1_ge_1 : 1 ≤ 2 * k - 1 := by omega
    have h_2k_min_1_lt_m : 2 * k - 1 < 2 * k := by omega
    have h_valid_2k_min_1 : ValidMove lam y (2 * k - 1) := h_valid (2 * k - 1) h_2k_min_1_lt_m
    have h_valid_2k : ValidMove lam y (2 * k) := A_impl k hk_pos hk_le h_valid_2k_min_1
    have h_in_F : 2 * k ∈ ({m : ℕ | ¬ValidMove lam y m} : Set ℕ) := hm_mem
    exact h_in_F h_valid_2k
  have hk_ge_N1 : N + 1 ≤ k := hk_gt_N
  have h_2N1_lt_m : 2 * N + 1 < 2 * k := by omega
  have h_forall_valid : ∀ j ≤ 2 * N, ValidMove lam y j := by
    intro j hj
    have hj_lt_m : j < 2 * k := by omega
    exact h_valid j hj_lt_m
  have h_2N1_invalid : ¬ValidMove lam y (2 * N + 1) := hA_2N1_false h_forall_valid
  have h_2N1_in : 2 * N + 1 ∈ ({m : ℕ | ¬ValidMove lam y m} : Set ℕ) := by
    exact h_2N1_invalid
  have hm_le_2N1 : 2 * k ≤ 2 * N + 1 := hm_least.right h_2N1_in
  omega

lemma imo_2025_p5_2_7
  (lam : ℝ)
  (hlam_gt : (1 : ℝ) / Real.sqrt (2 : ℝ) < lam)
  (h0 : (0 : ℝ) < (1 : ℝ) / Real.sqrt (2 : ℝ))
  (hlam_pos : (0 : ℝ) < lam)
  (N : ℕ)
  (hN_pos : (0 : ℕ) < N)
  (hN_prop : (2 : ℝ) * ((N : ℝ) + (1 : ℝ)) ^ (2 : ℕ) / ((4 : ℝ) * (N : ℝ) ^ (2 : ℕ) + (N : ℝ) + (1 : ℝ)) < lam ^ (2 : ℕ))
  (y : ℕ → NNReal)
  (h_sum_odd : ∑ k ∈ Finset.range ((2 : ℕ) * N), (y k : ℝ) ^ (2 : ℕ) = lam ^ (2 : ℕ) + ∑ j ∈ Finset.range N, (y ((2 : ℕ) * j + (1 : ℕ)) : ℝ) ^ (2 : ℕ))
  (S_tot : ℝ)
  (h_S_tot : S_tot = ∑ k ∈ Finset.range ((2 : ℕ) * N + (2 : ℕ)), (y k : ℝ) ^ (2 : ℕ)) :
  S_tot = lam ^ (2 : ℕ) + ∑ j ∈ Finset.range N, (y ((2 : ℕ) * j + (1 : ℕ)) : ℝ) ^ (2 : ℕ) + (y ((2 : ℕ) * N) : ℝ) ^ (2 : ℕ) + (y ((2 : ℕ) * N + (1 : ℕ)) : ℝ) ^ (2 : ℕ) := by
  let f : ℕ → ℝ := fun k ↦ (y k : ℝ) ^ (2 : ℕ)
  have h2 : S_tot = ∑ k ∈ Finset.range ((2 : ℕ) * N + (2 : ℕ)), f k := h_S_tot
  have h3 : (2 : ℕ) * N + (2 : ℕ) = (2 : ℕ) * N + (1 : ℕ) + (1 : ℕ) := by omega
  have h4 : ∑ k ∈ Finset.range ((2 : ℕ) * N + (1 : ℕ) + (1 : ℕ)), f k = (∑ k ∈ Finset.range ((2 : ℕ) * N + (1 : ℕ)), f k) + f ((2 : ℕ) * N + (1 : ℕ)) :=
    Finset.sum_range_succ f ((2 : ℕ) * N + (1 : ℕ))
  have h5 : ∑ k ∈ Finset.range ((2 : ℕ) * N + (1 : ℕ)), f k = (∑ k ∈ Finset.range ((2 : ℕ) * N), f k) + f ((2 : ℕ) * N) :=
    Finset.sum_range_succ f ((2 : ℕ) * N)
  have h6 : ∑ k ∈ Finset.range ((2 : ℕ) * N + (2 : ℕ)), f k = ((∑ k ∈ Finset.range ((2 : ℕ) * N), f k) + f ((2 : ℕ) * N)) + f ((2 : ℕ) * N + (1 : ℕ)) := by
    rw [h3]
    rw [h4]
    rw [h5]
  have h7 : S_tot = (∑ k ∈ Finset.range ((2 : ℕ) * N), f k) + f ((2 : ℕ) * N) + f ((2 : ℕ) * N + (1 : ℕ)) := by
    rw [h2]
    exact h6
  have h8 : ∑ k ∈ Finset.range ((2 : ℕ) * N), f k = lam ^ (2 : ℕ) + ∑ j ∈ Finset.range N, f ((2 : ℕ) * j + (1 : ℕ)) := h_sum_odd
  have h9 : S_tot = (lam ^ (2 : ℕ) + ∑ j ∈ Finset.range N, f ((2 : ℕ) * j + (1 : ℕ))) + f ((2 : ℕ) * N) + f ((2 : ℕ) * N + (1 : ℕ)) := by
    rw [h7]
    rw [h8]
  have h10 : S_tot = lam ^ (2 : ℕ) + ∑ j ∈ Finset.range N, f ((2 : ℕ) * j + (1 : ℕ)) + f ((2 : ℕ) * N) + f ((2 : ℕ) * N + (1 : ℕ)) := by
    exact h9
  exact h10

lemma imo_2025_p5_2_6 (lam : ℝ) (N : ℕ) (y : ℕ → NNReal)
  (h_valid : ValidMove lam y ((2 : ℕ) * N + (1 : ℕ)))
  (h_odd' : ValidMove lam y ((2 : ℕ) * N + (1 : ℕ)) ↔ ∑ k ∈ Finset.range ((2 : ℕ) * N + (2 : ℕ)), (y k : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) * ((N + 1 : ℕ) : ℝ)) :
  ∑ k ∈ Finset.range ((2 : ℕ) * N + (2 : ℕ)), (y k : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) * (N : ℝ) + (2 : ℝ) := by
  have h := h_odd'.mp h_valid
  push_cast at h ⊢
  linarith

lemma imo_2025_p5_2_3 (f : ℕ → ℝ) (d : ℕ) :
  ∑ k ∈ Finset.range ((2 : ℕ) * d + (2 : ℕ)), f k =
    ∑ k ∈ Finset.range ((2 : ℕ) * d), f k + f ((2 : ℕ) * d) + f ((2 : ℕ) * d + (1 : ℕ)) := by
  have sum_rule : ∀ (m : ℕ) (g : ℕ → ℝ), ∑ k ∈ Finset.range (m + (1 : ℕ)), g k = (∑ k ∈ Finset.range m, g k) + g m := by
    intro m g
    exact Finset.sum_range_succ g m
  have id1 : (2 : ℕ) * d + (2 : ℕ) = ((2 : ℕ) * d + (1 : ℕ)) + (1 : ℕ) := by omega
  have step4 : ∑ k ∈ Finset.range ((2 : ℕ) * d + (2 : ℕ)), f k = ∑ k ∈ Finset.range (((2 : ℕ) * d + (1 : ℕ)) + (1 : ℕ)), f k := by
    rw [id1]
  have step5 : ∑ k ∈ Finset.range (((2 : ℕ) * d + (1 : ℕ)) + (1 : ℕ)), f k = (∑ k ∈ Finset.range ((2 : ℕ) * d + (1 : ℕ)), f k) + f ((2 : ℕ) * d + (1 : ℕ)) :=
    sum_rule ((2 : ℕ) * d + (1 : ℕ)) f
  have step6 : ∑ k ∈ Finset.range ((2 : ℕ) * d + (2 : ℕ)), f k = (∑ k ∈ Finset.range ((2 : ℕ) * d + (1 : ℕ)), f k) + f ((2 : ℕ) * d + (1 : ℕ)) :=
    Eq.trans step4 step5
  have id2 : (2 : ℕ) * d + (1 : ℕ) = (2 : ℕ) * d + (1 : ℕ) := rfl
  have step8 : ∑ k ∈ Finset.range (((2 : ℕ) * d) + (1 : ℕ)), f k = (∑ k ∈ Finset.range ((2 : ℕ) * d), f k) + f ((2 : ℕ) * d) :=
    sum_rule ((2 : ℕ) * d) f
  have step9 : ∑ k ∈ Finset.range ((2 : ℕ) * d + (1 : ℕ)), f k = (∑ k ∈ Finset.range ((2 : ℕ) * d), f k) + f ((2 : ℕ) * d) := by
    exact step8
  have step10 : ∑ k ∈ Finset.range ((2 : ℕ) * d + (2 : ℕ)), f k = ((∑ k ∈ Finset.range ((2 : ℕ) * d), f k) + f ((2 : ℕ) * d)) + f ((2 : ℕ) * d + (1 : ℕ)) := by
    rw [step6]
    rw [step9]
  have assoc : ∀ a b c : ℝ, (a + b) + c = a + b + c := fun a b c => rfl
  have step12 : ((∑ k ∈ Finset.range ((2 : ℕ) * d), f k) + f ((2 : ℕ) * d)) + f ((2 : ℕ) * d + (1 : ℕ)) = ∑ k ∈ Finset.range ((2 : ℕ) * d), f k + f ((2 : ℕ) * d) + f ((2 : ℕ) * d + (1 : ℕ)) :=
    assoc (∑ k ∈ Finset.range ((2 : ℕ) * d), f k) (f ((2 : ℕ) * d)) (f ((2 : ℕ) * d + (1 : ℕ)))
  have step13 : ∑ k ∈ Finset.range ((2 : ℕ) * d + (2 : ℕ)), f k = ∑ k ∈ Finset.range ((2 : ℕ) * d), f k + f ((2 : ℕ) * d) + f ((2 : ℕ) * d + (1 : ℕ)) :=
    Eq.trans step10 step12
  exact step13

lemma imo_2025_p5_2 (lam : ℝ)
  (hlam_gt : (1 : ℝ) / Real.sqrt (2 : ℝ) < lam)
  (h0 : (0 : ℝ) < (1 : ℝ) / Real.sqrt (2 : ℝ))
  (hlam_pos : (0 : ℝ) < lam)
  (N : ℕ)
  (hN_pos : (0 : ℕ) < N)
  (hN_prop : (2 : ℝ) * ((N : ℝ) + (1 : ℝ)) ^ 2 / ((4 : ℝ) * (N : ℝ) ^ 2 + (N : ℝ) + (1 : ℝ)) < lam ^ 2)
  (alice_strat : AliceStrategy)
  (h_alice_strat : alice_strat = fun (n : ℕ) (xs : Fin (2 * n) → NNReal) =>
    if hn : n = 0 then ⟨max (0 : ℝ) lam, le_max_left (0 : ℝ) lam⟩
    else if hn2 : n < N then ⟨(0 : ℝ), le_refl (0 : ℝ)⟩
    else if hn3 : n = N then
      let S := ∑ j : Fin (2 * n), (xs j : ℝ);
      ⟨max (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S), le_max_left (0 : ℝ) (lam * ((2 : ℝ) * (N : ℝ) + (1 : ℝ)) - S)⟩
    else ⟨(0 : ℝ), le_refl (0 : ℝ)⟩)
  (bazza : BazzaStrategy) :
  ∃ (n : ℕ), IsLeast ({m : ℕ | ¬ValidMove lam (play alice_strat bazza) m} : Set ℕ) n ∧ Odd n := by
  let y := play alice_strat bazza
  let F := {m : ℕ | ¬ ValidMove lam y m}
  have hy0 : (y 0 : ℝ) = lam := by
    exact imo_2025_p5_2_0 lam hlam_pos N alice_strat h_alice_strat bazza y rfl
  have ym_eq_0 : ∀ m, 0 < m → m < N → (y (2 * m) : ℝ) = 0 := by
    exact imo_2025_p5_2_1 lam hlam_gt h0 hlam_pos N hN_pos hN_prop alice_strat h_alice_strat bazza
      y rfl hy0
  have yN_eq : (y (2 * N) : ℝ) = max 0 (lam * (2 * (N : ℝ) + 1) - ∑ j ∈ Finset.range (2 * N), (y j : ℝ)) := by
    exact
      imo_2025_p5_2_2 lam hlam_gt h0 hlam_pos N hN_pos hN_prop alice_strat h_alice_strat bazza y rfl
  have sum_even_odd : ∀ (m : ℕ) (f : ℕ → ℝ), ∑ k ∈ Finset.range (2 * m), f k = (∑ j ∈ Finset.range m, f (2 * j)) + ∑ j ∈ Finset.range m, f (2 * j + 1) := by
    intro m f; induction' m with d hd
    .
      simp
    .
      have h1 : 2 * (d + 1) = 2 * d + 2 := by omega
      rw [h1]
      have h2 : ∑ k ∈ Finset.range (2 * d + 2), f k = (∑ k ∈ Finset.range (2 * d), f k) + f (2 * d) + f (2 * d + 1) := by
        exact imo_2025_p5_2_3 f d
      have h3 : ∑ j ∈ Finset.range (d + 1), f (2 * j) = (∑ j ∈ Finset.range d, f (2 * j)) + f (2 * d) := Finset.sum_range_succ (fun j ↦ f (2 * j)) d
      have h4 : ∑ j ∈ Finset.range (d + 1), f (2 * j + 1) = (∑ j ∈ Finset.range d, f (2 * j + 1)) + f (2 * d + 1) := Finset.sum_range_succ (fun j ↦ f (2 * j + 1)) d
      rw [h2, hd, h3, h4]
      ring
  have sum_evens_fn : ∀ (m : ℕ) (F_fn : ℝ → ℝ), F_fn 0 = 0 → 1 ≤ m → m ≤ N → ∑ j ∈ Finset.range m, F_fn (y (2 * j) : ℝ) = F_fn lam := by
    intro m F_fn hF hm hmN
    have ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    subst hm'
    have h_sum := Finset.sum_range_succ' (fun j ↦ F_fn (y (2 * j) : ℝ)) m'
    rw [h_sum]
    have hy0_eval : (y (2 * 0) : ℝ) = lam := by
      have : 2 * 0 = 0 := rfl
      rw [this, hy0]
    rw [hy0_eval]
    have h_zero : ∑ j ∈ Finset.range m', F_fn (y (2 * (j + 1)) : ℝ) = 0 := by
      have h_inner : ∀ j ∈ Finset.range m', F_fn (y (2 * (j + 1)) : ℝ) = 0 := by
        intro j hj
        have hj_lt : j + 1 < N := by
          have : j < m' := Finset.mem_range.mp hj
          omega
        rw [ym_eq_0 (j + 1) (Nat.succ_pos j) hj_lt, hF]
      rw [Finset.sum_congr rfl h_inner, Finset.sum_const_zero]
    rw [h_zero]
    ring
  have sum_evens_sq : ∀ m, 1 ≤ m → m ≤ N → ∑ j ∈ Finset.range m, (y (2 * j) : ℝ) ^ 2 = lam ^ 2 := fun m hm hN ↦ sum_evens_fn m (fun x ↦ x ^ 2) (by ring) hm hN
  have sum_evens_lin : ∀ m, 1 ≤ m → m ≤ N → ∑ j ∈ Finset.range m, (y (2 * j) : ℝ) = lam := fun m hm hN ↦ sum_evens_fn m id rfl hm hN
  have CS : ∀ (m : ℕ) (f : ℕ → ℝ), (∑ j ∈ Finset.range m, f j) ^ 2 ≤ (m : ℝ) * ∑ j ∈ Finset.range m, f j ^ 2 := by
    intro m f
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun _ ↦ (1 : ℝ)) f
    have h_ones : ∑ j ∈ Finset.range m, (1 : ℝ) ^ 2 = (m : ℝ) := by simp
    have h_lhs : (∑ i ∈ Finset.range m, 1 * f i) ^ 2 = (∑ j ∈ Finset.range m, f j) ^ 2 := by
      congr 1; apply Finset.sum_congr rfl; intro x _; exact one_mul (f x)
    rw [h_ones, h_lhs] at h1
    exact h1
  have A_odd : ∀ n, 1 ≤ n → (ValidMove lam y (2 * n - 1) ↔ ∑ k ∈ Finset.range (2 * n), (y k : ℝ) ^ 2 ≤ 2 * (n : ℝ)) := by
    exact fun (n : ℕ) (a : (1 : ℕ) ≤ n) ↦ imo_2025_p5_2_4 lam y n a
  have A_even : ∀ m, ValidMove lam y (2 * m) ↔ ∑ k ∈ Finset.range (2 * m + 1), (y k : ℝ) ≤ lam * (2 * (m : ℝ) + 1) := by
    intro m
    unfold ValidMove
    have h_even : Even (2 * m) := even_two_mul m
    rw [if_pos h_even]
    have h_Iic : Finset.Iic (2 * m) = Finset.range (2 * m + 1) := by ext x; simp; omega
    rw [h_Iic]
    push_cast
    rfl
  have H_lt : ∀ n, 1 ≤ n → ∑ j ∈ Finset.range n, (y (2 * j + 1) : ℝ) ^ 2 ≤ 2 * (n : ℝ) - lam ^ 2 → ∑ j ∈ Finset.range n, (y (2 * j + 1) : ℝ) < 2 * (n : ℝ) * lam := by
    intro n hn_pos hm_sq
    let S_odds := ∑ j ∈ Finset.range n, (y (2 * j + 1) : ℝ)
    have h_cs : S_odds ^ 2 ≤ (n : ℝ) * ∑ j ∈ Finset.range n, (y (2 * j + 1) : ℝ) ^ 2 := CS n _
    have h_lam2 : (1 / 2 : ℝ) < lam ^ 2 := by
      have h1 : (1 : ℝ) / Real.sqrt 2 < lam := hlam_gt
      have h2 : 0 ≤ (1 : ℝ) / Real.sqrt 2 := le_of_lt h0
      have hs : ((1 : ℝ) / Real.sqrt 2) ^ 2 < lam ^ 2 := by nlinarith [h1, h2]
      have h_sq : ((1 : ℝ) / Real.sqrt 2) ^ 2 = 1 / 2 := by
        calc ((1 : ℝ) / Real.sqrt 2) ^ 2 = 1 ^ 2 / (Real.sqrt 2) ^ 2 := div_pow _ _ _
             _ = 1 / 2 := by rw [one_pow, Real.sq_sqrt (by positivity)]
      rwa [h_sq] at hs
    have hn_pos_R : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have h_sq_lt : S_odds ^ 2 < (2 * (n : ℝ) * lam) ^ 2 := by
      calc S_odds ^ 2 ≤ (n : ℝ) * ∑ j ∈ Finset.range n, (y (2 * j + 1) : ℝ) ^ 2 := h_cs
           _ ≤ (n : ℝ) * (2 * (n : ℝ) - lam ^ 2) := mul_le_mul_of_nonneg_left hm_sq (by positivity)
           _ < (n : ℝ) * (4 * (n : ℝ) * lam ^ 2) := by
             have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
             have h_pos : (0 : ℝ) < 4 * (n : ℝ) + 1 := by positivity
             have H_mul : (1 / 2 : ℝ) * (4 * (n : ℝ) + 1) < lam ^ 2 * (4 * (n : ℝ) + 1) := mul_lt_mul_of_pos_right h_lam2 h_pos
             have h_ineq : (2 * (n : ℝ) : ℝ) - lam ^ 2 < 4 * (n : ℝ) * lam ^ 2 := by linarith [H_mul]
             exact mul_lt_mul_of_pos_left h_ineq hn_pos_R
           _ = (2 * (n : ℝ) * lam) ^ 2 := by ring
    have H_diff : 0 < (2 * (n : ℝ) * lam + S_odds) * (2 * (n : ℝ) * lam - S_odds) := by
      calc 0 < (2 * (n : ℝ) * lam) ^ 2 - S_odds ^ 2 := sub_pos.mpr h_sq_lt
           _ = (2 * (n : ℝ) * lam + S_odds) * (2 * (n : ℝ) * lam - S_odds) := by ring
    have H_sum : 0 ≤ 2 * (n : ℝ) * lam + S_odds := by
      have h2 : 0 ≤ S_odds := Finset.sum_nonneg (fun i _ ↦ NNReal.coe_nonneg (y (2 * i + 1)))
      have h1 : 0 ≤ 2 * (n : ℝ) * lam := mul_nonneg (by positivity) (le_of_lt hlam_pos)
      linarith
    have H_diff_pos := pos_of_mul_pos_right H_diff H_sum
    linarith
  have A_impl : ∀ n, 1 ≤ n → n ≤ N → ValidMove lam y (2 * n - 1) → ValidMove lam y (2 * n) := by
    intro n hn_pos hn_le_N h_prev
    have h_odd_true : ∑ k ∈ Finset.range (2 * n), (y k : ℝ) ^ 2 ≤ 2 * (n : ℝ) := (A_odd n hn_pos).mp h_prev
    have h_sum_odd_bound : ∑ k ∈ Finset.range (2 * n), (y k : ℝ) ^ 2 = (lam ^ 2 : ℝ) + ∑ j ∈ Finset.range n, (y (2 * j + 1) : ℝ) ^ 2 := by
      rw [sum_even_odd n (fun k ↦ (y k : ℝ) ^ 2), sum_evens_sq n hn_pos hn_le_N]
    rw [h_sum_odd_bound] at h_odd_true
    have hm_sq : ∑ j ∈ Finset.range n, (y (2 * j + 1) : ℝ) ^ 2 ≤ 2 * (n : ℝ) - lam ^ 2 := by linarith
    let S_odds := ∑ j ∈ Finset.range n, (y (2 * j + 1) : ℝ)
    have h_sum_lt : S_odds < 2 * (n : ℝ) * lam := H_lt n hn_pos hm_sq
    by_cases hn_eq : n = N
    .
      subst hn_eq
      exact
        imo_2025_p5_2_5 lam hlam_gt h0 hlam_pos y hy0 A_odd A_even H_lt n hn_pos h_prev h_odd_true
          h_sum_odd_bound hm_sq (∑ j ∈ Finset.range n, ↑(y ((2 : ℕ) * j + (1 : ℕ)))) rfl
          (H_lt n hn_pos hm_sq) hn_pos hN_prop ym_eq_0 yN_eq sum_evens_fn sum_evens_sq sum_evens_lin
          hn_le_N
    .
      have hn_lt_N : n < N := by omega
      have hA_even : ValidMove lam y (2 * n) ↔ ∑ k ∈ Finset.range (2 * n + 1), (y k : ℝ) ≤ lam * (2 * (n : ℝ) + 1) := A_even n
      apply hA_even.mpr
      have h_sum : ∑ k ∈ Finset.range (2 * n + 1), (y k : ℝ) = (∑ k ∈ Finset.range (2 * n), (y k : ℝ)) + y (2 * n) := Finset.sum_range_succ (fun k ↦ (y k : ℝ)) (2 * n)
      have h_y2n_zero : (y (2 * n) : ℝ) = 0 := ym_eq_0 n hn_pos hn_lt_N
      rw [h_sum, h_y2n_zero, add_zero]
      have h_sum_2n : ∑ k ∈ Finset.range (2 * n), (y k : ℝ) = lam + S_odds := by
        rw [sum_even_odd n (fun j ↦ (y j : ℝ)), sum_evens_lin n hn_pos hn_le_N]
      rw [h_sum_2n]
      linarith
  have hA_2N1_false : (∀ k ≤ 2 * N, ValidMove lam y k) → ¬ ValidMove lam y (2 * N + 1) := by
    intro h_all h_valid
    have h_odd' := A_odd (N + 1) (by omega)
    have h_eq_idx : 2 * (N + 1) - 1 = 2 * N + 1 := by omega
    have h_eq_rng : 2 * (N + 1) = 2 * N + 2 := by omega
    rw [h_eq_idx, h_eq_rng] at h_odd'
    have h_le : ∑ k ∈ Finset.range (2 * N + 2), (y k : ℝ) ^ 2 ≤ 2 * (N : ℝ) + 2 := by
      apply imo_2025_p5_2_6 lam N y h_valid h_odd'
    have h_prev_valid : ValidMove lam y (2 * N - 1) := h_all (2 * N - 1) (by omega)
    have h_odd_true : ∑ k ∈ Finset.range (2 * N), (y k : ℝ) ^ 2 ≤ 2 * (N : ℝ) := (A_odd N hN_pos).mp h_prev_valid
    have h_sum_odd : ∑ k ∈ Finset.range (2 * N), (y k : ℝ) ^ 2 = lam ^ 2 + ∑ j ∈ Finset.range N, (y (2 * j + 1) : ℝ) ^ 2 := by
      rw [sum_even_odd N (fun k ↦ (y k : ℝ) ^ 2), sum_evens_sq N hN_pos (le_refl N)]
    rw [h_sum_odd] at h_odd_true
    have hm_sq : ∑ j ∈ Finset.range N, (y (2 * j + 1) : ℝ) ^ 2 ≤ 2 * (N : ℝ) - lam ^ 2 := by linarith
    let S_odds := ∑ j ∈ Finset.range N, (y (2 * j + 1) : ℝ)
    have h_sum_lt : S_odds < 2 * (N : ℝ) * lam := H_lt N hN_pos hm_sq
    have h_Sum : ∑ j ∈ Finset.range (2 * N), (y j : ℝ) = lam + S_odds := by rw [sum_even_odd N (fun j ↦ (y j : ℝ)), sum_evens_lin N hN_pos (le_refl N)]
    have H_pos : 0 < lam * (2 * (N : ℝ) + 1) - (lam + S_odds) := by
      calc 0 < 2 * (N : ℝ) * lam - S_odds := sub_pos.mpr h_sum_lt
           _ = lam * (2 * (N : ℝ) + 1) - (lam + S_odds) := by ring
    have h_y2N : (y (2 * N) : ℝ) = 2 * (N : ℝ) * lam - S_odds := by
      rw [yN_eq]
      have H_inner : lam * (2 * (N : ℝ) + 1) - ∑ j ∈ Finset.range (2 * N), (y j : ℝ) = lam * (2 * (N : ℝ) + 1) - (lam + S_odds) := by rw [h_Sum]
      rw [H_inner]
      have H_max : max 0 (lam * (2 * (N : ℝ) + 1) - (lam + S_odds)) = lam * (2 * (N : ℝ) + 1) - (lam + S_odds) := max_eq_right (le_of_lt H_pos)
      rw [H_max]
      ring
    let S_tot := ∑ k ∈ Finset.range (2 * N + 2), (y k : ℝ) ^ 2
    have h_expand : S_tot = lam ^ 2 + ∑ j ∈ Finset.range N, (y (2 * j + 1) : ℝ) ^ 2 + (y (2 * N) : ℝ) ^ 2 + (y (2 * N + 1) : ℝ) ^ 2 := by
      exact imo_2025_p5_2_7 lam hlam_gt h0 hlam_pos N hN_pos hN_prop y h_sum_odd S_tot rfl
    have h_cs : S_odds ^ 2 ≤ (N : ℝ) * ∑ j ∈ Finset.range N, (y (2 * j + 1) : ℝ) ^ 2 := CS N (fun j ↦ (y (2 * j + 1) : ℝ))
    have h_algebraic_ident : (N : ℝ) * ((N : ℝ) + 1) * S_tot = (N : ℝ) * ((N : ℝ) + 1) * lam ^ 2 + (N : ℝ) * ((N : ℝ) + 1) * ∑ j ∈ Finset.range N, (y (2 * j + 1) : ℝ) ^ 2 + (N : ℝ) * ((N : ℝ) + 1) * (y (2 * N) : ℝ) ^ 2 + (N : ℝ) * ((N : ℝ) + 1) * (y (2 * N + 1) : ℝ) ^ 2 := by rw [h_expand]; ring
    have H_no_div : (2 * (N : ℝ) * lam) ^ 2 * (N : ℝ) ≤ S_odds ^ 2 * ((N : ℝ) + 1) + (2 * (N : ℝ) * lam - S_odds) ^ 2 * (N : ℝ) * ((N : ℝ) + 1) := by
      have : (S_odds ^ 2 + (2 * (N : ℝ) * lam - S_odds) ^ 2 * (N : ℝ)) * ((N : ℝ) + 1) - (2 * (N : ℝ) * lam) ^ 2 * (N : ℝ) = (S_odds * ((N : ℝ) + 1) - 2 * (N : ℝ) * lam * (N : ℝ)) ^ 2 := by ring
      nlinarith
    have H_den : 0 < 4 * (N : ℝ) ^ 2 + (N : ℝ) + 1 := by positivity
    have h_prop1 : 2 * ((N : ℝ) + 1) ^ 2 < lam ^ 2 * (4 * (N : ℝ) ^ 2 + (N : ℝ) + 1) := by
      have : 2 * ((N : ℝ) + 1) ^ 2 / (4 * (N : ℝ) ^ 2 + (N : ℝ) + 1) * (4 * (N : ℝ) ^ 2 + (N : ℝ) + 1) < lam ^ 2 * (4 * (N : ℝ) ^ 2 + (N : ℝ) + 1) := mul_lt_mul_of_pos_right hN_prop H_den
      rwa [div_mul_cancel₀ _ (ne_of_gt H_den)] at this
    have h_ineq2 : (N : ℝ) * ((N : ℝ) + 1) * lam ^ 2 + ((N : ℝ) + 1) * S_odds ^ 2 + (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) * lam - S_odds) ^ 2 ≤ (N : ℝ) * ((N : ℝ) + 1) * S_tot := by
      rw [h_algebraic_ident, h_y2N]
      have : ((N : ℝ) + 1) * S_odds ^ 2 ≤ (N : ℝ) * ((N : ℝ) + 1) * ∑ j ∈ Finset.range N, (y (2 * j + 1) : ℝ) ^ 2 := by
        calc ((N : ℝ) + 1) * S_odds ^ 2 = ((N : ℝ) + 1) * (S_odds ^ 2) := by ring
             _ ≤ ((N : ℝ) + 1) * ((N : ℝ) * ∑ j ∈ Finset.range N, (y (2 * j + 1) : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h_cs (by positivity)
             _ = (N : ℝ) * ((N : ℝ) + 1) * ∑ j ∈ Finset.range N, (y (2 * j + 1) : ℝ) ^ 2 := by ring
      have H_y2N1_pos : 0 ≤ (N : ℝ) * ((N : ℝ) + 1) * (y (2 * N + 1) : ℝ) ^ 2 := by positivity
      linarith
    have h_N_posR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have h_ineq : (N : ℝ) * (2 * ((N : ℝ) + 1) ^ 2) < (N : ℝ) * ((N : ℝ) + 1) * S_tot := calc
      (N : ℝ) * (2 * ((N : ℝ) + 1) ^ 2) < (N : ℝ) * (lam ^ 2 * (4 * (N : ℝ) ^ 2 + (N : ℝ) + 1)) := mul_lt_mul_of_pos_left h_prop1 h_N_posR
      _ = (N : ℝ) * ((N : ℝ) + 1) * lam ^ 2 + (2 * (N : ℝ) * lam) ^ 2 * (N : ℝ) := by ring
      _ ≤ (N : ℝ) * ((N : ℝ) + 1) * lam ^ 2 + ((N : ℝ) + 1) * S_odds ^ 2 + (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) * lam - S_odds) ^ 2 := by linarith [H_no_div]
      _ ≤ (N : ℝ) * ((N : ℝ) + 1) * S_tot := h_ineq2
    have h_alg1 : (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 2) = (N : ℝ) * (2 * ((N : ℝ) + 1) ^ 2) := by ring
    have h_ineq_le : (N : ℝ) * ((N : ℝ) + 1) * S_tot ≤ (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 2) := mul_le_mul_of_nonneg_left h_le (by positivity)
    linarith [h_alg1, h_ineq_le, h_ineq]
  have h0_notin : 0 ∉ F := by
    exact imo_2025_p5_2_8 lam y F rfl hy0
  have hF_nonempty : Set.Nonempty F := by
    by_contra h_empty
    have h_all : ∀ k ≤ 2 * N, ValidMove lam y k := by
      intro k _
      by_contra h_not
      exact h_empty ⟨k, h_not⟩
    exact h_empty ⟨2 * N + 1, hA_2N1_false h_all⟩
  let m := Nat.find hF_nonempty
  have hm_mem : m ∈ F := Nat.find_spec hF_nonempty
  have hm_least : IsLeast F m := ⟨hm_mem, fun x hx ↦ le_of_not_lt (fun hlt ↦ Nat.find_min hF_nonempty hlt hx)⟩
  have hm_odd : Odd m := by
    apply imo_2025_p5_2_9 lam N y A_impl hA_2N1_false h0_notin hF_nonempty m rfl hm_mem hm_least
  exact ⟨m, hm_least, hm_odd⟩

lemma imo_2025_p5_3_9
  (lam : ℝ)
  (bazza : BazzaStrategy)
  (alice_draw_strat : AliceStrategy)
  (n : ℕ)
  (x : ℕ → ℝ)
  (hx : x = fun (k : ℕ) => (play alice_draw_strat bazza k : ℝ))
  (M : ℕ)
  (hM_eq : n = M + M)
  (h_sum_le_lam : ∑ k ∈ Finset.Iic n, x k ≤ lam * ((n + 1 : ℕ) : ℝ)) :
  ValidMove lam (play alice_draw_strat bazza) n :=
by
  have h_even : Even n := by
    rw [hM_eq]
    exact ⟨M, by omega⟩
  unfold ValidMove
  rw [if_pos h_even]
  push_cast at h_sum_le_lam ⊢
  rw [hx] at h_sum_le_lam
  exact h_sum_le_lam

lemma imo_2025_p5_3_6 (lam : ℝ) (hge : (1 : ℝ) / √(2 : ℝ) ≤ lam) (n m : ℕ)
    (h_m : m = n / (2 : ℕ)) (hm_eq : n = (2 : ℕ) * m) :
  ((2 : ℝ) * (m : ℝ) + (1 : ℝ)) / √(2 : ℝ) ≤ lam * ((n : ℝ) + (1 : ℝ)) :=
by
  have step2 : (n : ℝ) = ↑((2 : ℕ) * m) := congrArg (fun (x : ℕ) => (x : ℝ)) hm_eq
  have step3 : (n : ℝ) = (2 : ℝ) * (m : ℝ) := by
    calc (n : ℝ) = ↑((2 : ℕ) * m) := step2
      _ = (2 : ℝ) * (m : ℝ) := by push_cast; rfl
  have step4 : (n : ℝ) + (1 : ℝ) = (2 : ℝ) * (m : ℝ) + (1 : ℝ) := congrArg (fun x => x + (1 : ℝ)) step3
  have step5 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have step6 : (0 : ℝ) ≤ (2 : ℝ) * (m : ℝ) := mul_nonneg (by norm_num) step5
  have step7 : (1 : ℝ) ≤ (2 : ℝ) * (m : ℝ) + (1 : ℝ) := by
    have h : (0 : ℝ) + (1 : ℝ) ≤ (2 : ℝ) * (m : ℝ) + (1 : ℝ) := add_le_add step6 (le_refl (1 : ℝ))
    rwa [zero_add] at h
  have step8 : (0 : ℝ) ≤ (2 : ℝ) * (m : ℝ) + (1 : ℝ) := by
    have hz : (0 : ℝ) ≤ (1 : ℝ) := by norm_num
    exact le_trans hz step7
  have step9 : ((1 : ℝ) / √(2 : ℝ)) * ((2 : ℝ) * (m : ℝ) + (1 : ℝ)) ≤ lam * ((2 : ℝ) * (m : ℝ) + (1 : ℝ)) :=
    mul_le_mul_of_nonneg_right hge step8
  have step10 : ((1 : ℝ) / √(2 : ℝ)) * ((2 : ℝ) * (m : ℝ) + (1 : ℝ)) = ((2 : ℝ) * (m : ℝ) + (1 : ℝ)) / √(2 : ℝ) := by
    ring
  have step11 : ((2 : ℝ) * (m : ℝ) + (1 : ℝ)) / √(2 : ℝ) ≤ lam * ((2 : ℝ) * (m : ℝ) + (1 : ℝ)) := by
    rw [← step10]
    exact step9
  have step12 : (2 : ℝ) * (m : ℝ) + (1 : ℝ) = (n : ℝ) + (1 : ℝ) := step4.symm
  calc ((2 : ℝ) * (m : ℝ) + (1 : ℝ)) / √(2 : ℝ)
    _ ≤ lam * ((2 : ℝ) * (m : ℝ) + (1 : ℝ)) := step11
    _ = lam * ((n : ℝ) + (1 : ℝ)) := by rw [step12]

lemma imo_2025_p5_3_5 (m : ℕ) :
  (1 : ℝ) / √(2 : ℝ) + (m : ℝ) * √(2 : ℝ) = ((2 : ℝ) * (m : ℝ) + (1 : ℝ)) / √(2 : ℝ) := by
  have h_sqrt_nonzero : √(2 : ℝ) ≠ 0 := by
    intro h
    have h_sq : √(2 : ℝ) * √(2 : ℝ) = 0 * 0 := by rw [h]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) := by norm_num
    rw [Real.mul_self_sqrt hpos] at h_sq
    revert h_sq
    norm_num
  have step3 : (m : ℝ) * √(2 : ℝ) = (((m : ℝ) * √(2 : ℝ)) * √(2 : ℝ)) / √(2 : ℝ) := by
    have h_cancel := mul_div_cancel_right₀ ((m : ℝ) * √(2 : ℝ)) h_sqrt_nonzero
    exact h_cancel.symm
  have step4 : (((m : ℝ) * √(2 : ℝ)) * √(2 : ℝ)) = (m : ℝ) * (√(2 : ℝ) * √(2 : ℝ)) := by
    exact mul_assoc (m : ℝ) (√(2 : ℝ)) (√(2 : ℝ))
  have hpos : (0 : ℝ) ≤ (2 : ℝ) := by norm_num
  have step5 : √(2 : ℝ) * √(2 : ℝ) = (2 : ℝ) := by
    exact Real.mul_self_sqrt hpos
  have step6 : (((m : ℝ) * √(2 : ℝ)) * √(2 : ℝ)) / √(2 : ℝ) = ((m : ℝ) * (2 : ℝ)) / √(2 : ℝ) := by
    rw [step4, step5]
  have step7 : ((m : ℝ) * (2 : ℝ)) / √(2 : ℝ) = ((2 : ℝ) * (m : ℝ)) / √(2 : ℝ) := by
    rw [mul_comm (m : ℝ) (2 : ℝ)]
  have step8 : (1 : ℝ) / √(2 : ℝ) + (m : ℝ) * √(2 : ℝ) = (1 : ℝ) / √(2 : ℝ) + ((2 : ℝ) * (m : ℝ)) / √(2 : ℝ) := by
    rw [step3, step6, step7]
  have step9 : (1 : ℝ) / √(2 : ℝ) + ((2 : ℝ) * (m : ℝ)) / √(2 : ℝ) = ((1 : ℝ) + (2 : ℝ) * (m : ℝ)) / √(2 : ℝ) := by
    exact (add_div (1 : ℝ) ((2 : ℝ) * (m : ℝ)) (√(2 : ℝ))).symm
  have step10 : (1 : ℝ) + (2 : ℝ) * (m : ℝ) = (2 : ℝ) * (m : ℝ) + (1 : ℝ) := by
    exact add_comm (1 : ℝ) ((2 : ℝ) * (m : ℝ))
  have step11 : ((1 : ℝ) + (2 : ℝ) * (m : ℝ)) / √(2 : ℝ) = ((2 : ℝ) * (m : ℝ) + (1 : ℝ)) / √(2 : ℝ) := by
    rw [step10]
  rw [step8, step9, step11]

lemma imo_2025_p5_3_2
  (bazza : BazzaStrategy)
  (alice_draw_strat : AliceStrategy)
  (n : ℕ)
  (h_valid_n_sub1 : ∑ k ∈ Finset.Iic (n - (1 : ℕ)), play alice_draw_strat bazza k ^ (2 : ℕ) ≤ ((n - 1 : ℕ) : NNReal) + (1 : NNReal)) :
  ∑ k ∈ Finset.Iic (n - (1 : ℕ)), (play alice_draw_strat bazza k : ℝ) ^ (2 : ℕ) ≤ (((n - (1 : ℕ) + (1 : ℕ) : ℕ) : NNReal) : ℝ) :=
by
  let S : NNReal := ∑ k ∈ Finset.Iic (n - (1 : ℕ)), play alice_draw_strat bazza k ^ (2 : ℕ)
  have h2 : S ≤ ((n - 1 : ℕ) : NNReal) + (1 : NNReal) := h_valid_n_sub1
  have h3 : (S : ℝ) ≤ (((n - (1 : ℕ) : NNReal) + (1 : NNReal) : NNReal) : ℝ) := by
    exact_mod_cast h2
  have h4 : (S : ℝ) = ∑ k ∈ Finset.Iic (n - (1 : ℕ)), ((play alice_draw_strat bazza k ^ (2 : ℕ) : NNReal) : ℝ) := by
    show ((∑ k ∈ Finset.Iic (n - (1 : ℕ)), play alice_draw_strat bazza k ^ (2 : ℕ) : NNReal) : ℝ) = ∑ k ∈ Finset.Iic (n - (1 : ℕ)), ((play alice_draw_strat bazza k ^ (2 : ℕ) : NNReal) : ℝ)
    push_cast
    rfl
  have h5 : ∀ k, ((play alice_draw_strat bazza k ^ (2 : ℕ) : NNReal) : ℝ) = (play alice_draw_strat bazza k : ℝ) ^ (2 : ℕ) := by
    intro k
    push_cast
    rfl
  have h6 : (S : ℝ) = ∑ k ∈ Finset.Iic (n - (1 : ℕ)), (play alice_draw_strat bazza k : ℝ) ^ (2 : ℕ) := by
    rw [h4]
    apply Finset.sum_congr rfl
    intro k _
    exact h5 k
  have h7 : (1 : NNReal) = ((1 : ℕ) : NNReal) := by
    push_cast
    rfl
  have h8 : (n - (1 : ℕ) : NNReal) + (1 : NNReal) = (n - (1 : ℕ) : NNReal) + ((1 : ℕ) : NNReal) := by
    rw [h7]
  have h9 : (n - (1 : ℕ) : NNReal) + ((1 : ℕ) : NNReal) = (((n - (1 : ℕ) + (1 : ℕ) : ℕ) : NNReal)) := by
    push_cast
    rfl
  have h10 : (S : ℝ) ≤ (((n - (1 : ℕ) + (1 : ℕ) : ℕ) : NNReal) : ℝ) := by
    calc (S : ℝ) ≤ (((n - (1 : ℕ) : NNReal) + (1 : NNReal) : NNReal) : ℝ) := h3
      _ = (((n - (1 : ℕ) : NNReal) + ((1 : ℕ) : NNReal) : NNReal) : ℝ) := by rw [h8]
      _ = (((n - (1 : ℕ) + (1 : ℕ) : ℕ) : NNReal) : ℝ) := by rw [h9]
  rw [h6] at h10
  exact h10

lemma imo_2025_p5_3_1 (n m : ℕ) (h_m : m = n / (2 : ℕ)) (hm_eq : n = (2 : ℕ) * m) (hm_pos : (0 : ℕ) < m) :
  ¬Even (n - (1 : ℕ)) := by
  have h3 : 1 ≤ m := hm_pos
  have h4 : 2 * 1 ≤ 2 * m := Nat.mul_le_mul_left 2 h3
  have h5 : 2 ≤ 2 * m := by
    rw [← mul_one 2]
    exact h4
  have h6 : 2 ≤ n := by
    rw [hm_eq]
    exact h5
  have h7_a : 1 ≤ 2 := by decide
  have h7 : 1 ≤ n := le_trans h7_a h6
  intro h_even
  obtain ⟨k, hk⟩ : ∃ k, n - 1 = 2 * k := by
    rcases h_even with ⟨c, hc⟩
    exact ⟨c, by omega⟩
  have h10 : (n - 1) + 1 = 2 * k + 1 := by rw [hk]
  have h11 : (n - 1) + 1 = n := Nat.sub_add_cancel h7
  have h12 : n = 2 * k + 1 := by
    rw [← h11]
    exact h10
  have h13 : 2 * m = 2 * k + 1 := by
    rw [← hm_eq]
    exact h12
  have h14 : m ≤ k ∨ m > k := le_or_gt m k
  cases h14 with
  | inl h_le =>
    have h15 : 2 * m ≤ 2 * k := Nat.mul_le_mul_left 2 h_le
    have h16 : 2 * k < 2 * k + 1 := Nat.lt_succ_self (2 * k)
    have h17 : 2 * m < 2 * k + 1 := lt_of_le_of_lt h15 h16
    have h17a : 2 * m ≠ 2 * k + 1 := _root_.ne_of_lt h17
    exact h17a h13
  | inr h_gt =>
    have h18 : k + 1 ≤ m := h_gt
    have h19 : 2 * (k + 1) ≤ 2 * m := Nat.mul_le_mul_left 2 h18
    have h20 : 2 * (k + 1) = 2 * k + 2 := by ring
    have h21 : 2 * k + 2 ≤ 2 * m := by
      rw [← h20]
      exact h19
    have h22 : 2 * k + 1 < 2 * k + 2 := by omega
    have h23 : 2 * k + 1 < 2 * m := lt_of_lt_of_le h22 h21
    have h23a : 2 * m ≠ 2 * k + 1 := _root_.ne_of_gt h23
    exact h23a h13

lemma imo_2025_p5_3_3
  (bazza : BazzaStrategy)
  (alice_draw_strat : AliceStrategy)
  (h_alice_draw_strat : alice_draw_strat = fun (n : ℕ) (xs : Fin ((2 : ℕ) * n) → NNReal) => if n = (0 : ℕ) then (⟨(1 : ℝ) / √(2 : ℝ), div_nonneg (zero_le_one : (0 : ℝ) ≤ (1 : ℝ)) (Real.sqrt_nonneg (2 : ℝ))⟩ : NNReal) else (⟨(0 : ℝ), le_refl (0 : ℝ)⟩ : NNReal))
  (m : ℕ)
  (hm_pos : (0 : ℕ) < m)
  (x : ℕ → ℝ)
  (h_x_eq : x = fun (k : ℕ) => (play alice_draw_strat bazza k : ℝ))
  (hx0_val : x (0 : ℕ) = (1 : ℝ) / √(2 : ℝ))
  (hx_even_zero : ∀ j ∈ Finset.range (m - (1 : ℕ)), x ((2 : ℕ) * (j + (1 : ℕ))) = (0 : ℝ))
  (h_sum_even_zero : ∑ j ∈ Finset.range (m - (1 : ℕ)), x ((2 : ℕ) * (j + (1 : ℕ))) ^ (2 : ℕ) = (0 : ℝ))
  (hx0_sq : x (0 : ℕ) ^ (2 : ℕ) = (1 / 2 : ℝ))
  (hm_eq2 : m = m - (1 : ℕ) + (1 : ℕ)) :
  ∑ j ∈ Finset.range m, x ((2 : ℕ) * j) ^ (2 : ℕ) = (1 / 2 : ℝ) :=
by
  calc
    ∑ j ∈ Finset.range m, x ((2 : ℕ) * j) ^ (2 : ℕ)
      = ∑ j ∈ Finset.range (m - (1 : ℕ) + (1 : ℕ)), x ((2 : ℕ) * j) ^ (2 : ℕ) := by
        rw [← hm_eq2]
      _ = x ((2 : ℕ) * (0 : ℕ)) ^ (2 : ℕ) + ∑ j ∈ Finset.range (m - (1 : ℕ)), x ((2 : ℕ) * (j + (1 : ℕ))) ^ (2 : ℕ) := by
        rw [Finset.sum_range_succ', add_comm]
      _ = x (0 : ℕ) ^ (2 : ℕ) + ∑ j ∈ Finset.range (m - (1 : ℕ)), x ((2 : ℕ) * (j + (1 : ℕ))) ^ (2 : ℕ) := by
        rw [mul_zero]
      _ = (1 / 2 : ℝ) + ∑ j ∈ Finset.range (m - (1 : ℕ)), x ((2 : ℕ) * (j + (1 : ℕ))) ^ (2 : ℕ) := by
        rw [hx0_sq]
      _ = (1 / 2 : ℝ) + (0 : ℝ) := by
        rw [h_sum_even_zero]
      _ = (1 / 2 : ℝ) := by
        rw [add_zero]

lemma imo_2025_p5_3_8 (lam : ℝ) (n m : ℕ) (x : ℕ → ℝ)
  (h_total_bound : ∑ k ∈ Finset.Iic n, x k ≤ (1 : ℝ) / √(2 : ℝ) + (m : ℝ) * √(2 : ℝ))
  (h_bound_simplify : (1 : ℝ) / √(2 : ℝ) + (m : ℝ) * √(2 : ℝ) = ((2 : ℝ) * (m : ℝ) + (1 : ℝ)) / √(2 : ℝ))
  (h_lam_bound : ((2 : ℝ) * (m : ℝ) + (1 : ℝ)) / √(2 : ℝ) ≤ lam * ((n : ℝ) + (1 : ℝ))) :
  ∑ k ∈ Finset.Iic n, x k ≤ lam * ((n + 1 : ℕ) : ℝ) :=
by
  have step1 : ∑ k ∈ Finset.Iic n, x k ≤ (1 : ℝ) / √(2 : ℝ) + (m : ℝ) * √(2 : ℝ) :=
    h_total_bound
  have step2 : (1 : ℝ) / √(2 : ℝ) + (m : ℝ) * √(2 : ℝ) = ((2 : ℝ) * (m : ℝ) + (1 : ℝ)) / √(2 : ℝ) :=
    h_bound_simplify
  have step3 : ∑ k ∈ Finset.Iic n, x k ≤ ((2 : ℝ) * (m : ℝ) + (1 : ℝ)) / √(2 : ℝ) := by
    rw [← step2]
    exact step1
  have step4 : ((2 : ℝ) * (m : ℝ) + (1 : ℝ)) / √(2 : ℝ) ≤ lam * ((n : ℝ) + (1 : ℝ)) :=
    h_lam_bound
  have step5 : ∑ k ∈ Finset.Iic n, x k ≤ lam * ((n : ℝ) + (1 : ℝ)) :=
    le_trans step3 step4
  have step6 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + (1 : ℝ) := by
    push_cast
    rfl
  have step7 : (n : ℝ) + (1 : ℝ) = ((n + 1 : ℕ) : ℝ) :=
    step6.symm
  have step8 : ∑ k ∈ Finset.Iic n, x k ≤ lam * ((n + 1 : ℕ) : ℝ) := by
    rw [← step7]
    exact step5
  exact step8

lemma imo_2025_p5_3_7
  (n m : ℕ)
  (x : ℕ → ℝ)
  (hx0_val : x (0 : ℕ) = (1 : ℝ) / √(2 : ℝ))
  (h_sum_odd_bound : ∑ j ∈ Finset.range m, x ((2 : ℕ) * j + (1 : ℕ)) ≤ (m : ℝ) * √(2 : ℝ))
  (h_sum_n : ∑ k ∈ Finset.Iic n, x k = x (0 : ℕ) + ∑ j ∈ Finset.range m, x ((2 : ℕ) * j + (1 : ℕ))) :
  ∑ k ∈ Finset.Iic n, x k ≤ (1 : ℝ) / √(2 : ℝ) + (m : ℝ) * √(2 : ℝ) :=
by
  have step2 : ∑ k ∈ Finset.Iic n, x k = x (0 : ℕ) + ∑ j ∈ Finset.range m, x ((2 : ℕ) * j + (1 : ℕ)) :=
    h_sum_n
  have step3 : x (0 : ℕ) = (1 : ℝ) / √(2 : ℝ) :=
    hx0_val
  have step4 : ∑ k ∈ Finset.Iic n, x k = (1 : ℝ) / √(2 : ℝ) + ∑ j ∈ Finset.range m, x ((2 : ℕ) * j + (1 : ℕ)) := by
    rw [step2, step3]
  have step5 : ∑ j ∈ Finset.range m, x ((2 : ℕ) * j + (1 : ℕ)) ≤ (m : ℝ) * √(2 : ℝ) :=
    h_sum_odd_bound
  have step6 : (1 : ℝ) / √(2 : ℝ) + ∑ j ∈ Finset.range m, x ((2 : ℕ) * j + (1 : ℕ)) ≤ (1 : ℝ) / √(2 : ℝ) + (m : ℝ) * √(2 : ℝ) := by
    linarith [step5]
  have step7 : ∑ k ∈ Finset.Iic n, x k ≤ (1 : ℝ) / √(2 : ℝ) + (m : ℝ) * √(2 : ℝ) := by
    calc
      ∑ k ∈ Finset.Iic n, x k = (1 : ℝ) / √(2 : ℝ) + ∑ j ∈ Finset.range m, x ((2 : ℕ) * j + (1 : ℕ)) := step4
      _ ≤ (1 : ℝ) / √(2 : ℝ) + (m : ℝ) * √(2 : ℝ) := step6
  exact step7

lemma imo_2025_p5_3_4
  (m : ℕ)
  (x : ℕ → ℝ)
  (hm_pos : (0 : ℕ) < m)
  (hx_even_zero : ∀ j ∈ Finset.range (m - (1 : ℕ)), x ((2 : ℕ) * (j + (1 : ℕ))) = (0 : ℝ))
  (hm_eq2 : m = m - (1 : ℕ) + (1 : ℕ)) :
  ∑ j ∈ Finset.range m, x ((2 : ℕ) * j) = x (0 : ℕ) :=
by
  rw [hm_eq2, Finset.sum_range_succ', Finset.sum_eq_zero hx_even_zero]
  simp

lemma imo_2025_p5_3_0_1
  (lam : ℝ)
  (bazza : BazzaStrategy)
  (hge : (1 : ℝ) / √(2 : ℝ) ≤ lam)
  (alice_draw_strat : AliceStrategy)
  (h_alice_draw_strat : alice_draw_strat = fun (n : ℕ) (xs : Fin ((2 : ℕ) * n) → NNReal) => if n = (0 : ℕ) then (⟨(1 : ℝ) / √(2 : ℝ), div_nonneg (zero_le_one : (0 : ℝ) ≤ (1 : ℝ)) (Real.sqrt_nonneg (2 : ℝ))⟩ : NNReal) else (⟨(0 : ℝ), le_refl (0 : ℝ)⟩ : NNReal)) :
  ((play alice_draw_strat bazza (0 : ℕ)) : ℝ) ≤ lam * (((0 : ℕ) : ℝ) + (1 : ℝ)) :=
by
  subst h_alice_draw_strat
  rw [play]
  simp
  rw [← one_div]
  exact hge

lemma imo_2025_p5_3_0_0 :
  Even (0 : ℕ) :=
by
  let k : ℕ := 0
  have h_val : k + k = (0 : ℕ) := rfl
  have h_symm : (0 : ℕ) = k + k := h_val.symm
  exact ⟨k, h_symm⟩

lemma imo_2025_p5_3_0
  (lam : ℝ)
  (bazza : BazzaStrategy)
  (hge : (1 : ℝ) / √(2 : ℝ) ≤ lam)
  (alice_draw_strat : AliceStrategy)
  (h_alice_draw_strat : alice_draw_strat = fun (n : ℕ) (xs : Fin ((2 : ℕ) * n) → NNReal) => if n = (0 : ℕ) then (⟨(1 : ℝ) / √(2 : ℝ), div_nonneg (zero_le_one : (0 : ℝ) ≤ (1 : ℝ)) (Real.sqrt_nonneg (2 : ℝ))⟩ : NNReal) else (⟨(0 : ℝ), le_refl (0 : ℝ)⟩ : NNReal)) :
  ValidMove lam (play alice_draw_strat bazza) (0 : ℕ) := by
  unfold ValidMove
  have hz_even : Even (0 : ℕ) := by exact imo_2025_p5_3_0_0
  rw [if_pos hz_even]
  have h_sum : (∑ k ∈ Finset.Iic (0 : ℕ), play alice_draw_strat bazza k) = play alice_draw_strat bazza 0 := by
    apply Finset.sum_eq_single (0 : ℕ)
    .
      intro b hb hneq
      have h_le : b ≤ 0 := Finset.mem_Iic.mp hb
      omega
    .
      intro h
      have h0 : (0 : ℕ) ≤ 0 := le_refl 0
      exact False.elim (h (Finset.mem_Iic.mpr h0))
  rw [h_sum]
  have h_rhs : lam * (((0 : ℕ) + 1 : ℕ) : ℝ) = lam := by
    push_cast
    ring
  exact imo_2025_p5_3_0_1 lam bazza hge alice_draw_strat h_alice_draw_strat

lemma imo_2025_p5_3
  (lam : ℝ)
  (hlam_pos : (0 : ℝ) < lam)
  (bazza : BazzaStrategy)
  (hwins : BazzaStrategy.Wins lam bazza)
  (hc : ¬((0 : ℝ) < lam ∧ lam < (1 : ℝ) / √(2 : ℝ)))
  (hc2 : ¬lam < (1 : ℝ) / √(2 : ℝ))
  (hge : (1 : ℝ) / √(2 : ℝ) ≤ lam)
  (alice_draw_strat : AliceStrategy)
  (h_alice_draw_strat : alice_draw_strat = fun (n : ℕ) (xs : Fin ((2 : ℕ) * n) → NNReal) => if n = (0 : ℕ) then (⟨(1 : ℝ) / √(2 : ℝ), div_nonneg (zero_le_one : (0 : ℝ) ≤ (1 : ℝ)) (Real.sqrt_nonneg (2 : ℝ))⟩ : NNReal) else (⟨(0 : ℝ), le_refl (0 : ℝ)⟩ : NNReal)) :
  ¬∃ (n : ℕ), IsLeast ({m : ℕ | ¬ValidMove lam (play alice_draw_strat bazza) m} : Set ℕ) n ∧ Even n := by
  intro h_contra
  rcases h_contra with ⟨n, hn_least, hn_even⟩
  let x := fun k => (play alice_draw_strat bazza k : ℝ)
  have hn_in : ¬ ValidMove lam (play alice_draw_strat bazza) n := hn_least.1
  have hn_min : ∀ m_idx < n, ValidMove lam (play alice_draw_strat bazza) m_idx := by
    intro m_idx hm_idx
    by_contra h_invalid
    have : n ≤ m_idx := hn_least.right h_invalid
    omega
  have hx0_val : x 0 = (1 : ℝ) / √(2 : ℝ) := by
    dsimp only [x]
    have h_play : play alice_draw_strat bazza 0 = alice_draw_strat 0 (fun k => play alice_draw_strat bazza k) := by
      calc play alice_draw_strat bazza 0
        _ = if 0 % 2 = 0 then alice_draw_strat (0 / 2) (fun k => play alice_draw_strat bazza k) else bazza (0 / 2) (fun k => play alice_draw_strat bazza k) := by rw [play]
        _ = alice_draw_strat (0 / 2) (fun k => play alice_draw_strat bazza k) := by rw [if_pos rfl]
        _ = alice_draw_strat 0 (fun k => play alice_draw_strat bazza k) := rfl
    rw [h_play, h_alice_draw_strat]
    dsimp only
    rw [if_pos rfl]
    rfl
  have hn_not_zero : n ≠ 0 := by
    intro hn0
    subst hn0
    have hn_in' : ¬ ValidMove lam (play alice_draw_strat bazza) 0 := hn_in
    have h_valid : ValidMove lam (play alice_draw_strat bazza) 0 := by
      exact imo_2025_p5_3_0 lam bazza hge alice_draw_strat h_alice_draw_strat
    exact hn_in' h_valid
  obtain ⟨M, hM_eq⟩ := hn_even
  let m := n / 2
  have hm_eq : n = 2 * m := by omega
  have hm_pos : 0 < m := by omega
  have h_not_even_n_sub1 : ¬ Even (n - 1) := by
    exact imo_2025_p5_3_1 n (n / (2 : ℕ)) rfl hm_eq hm_pos
  have h_lt : n - 1 < n := by omega
  have h_valid_n_sub1 := hn_min (n - 1) h_lt
  have h_sum_sq : ∑ k ∈ Finset.Iic (n - 1), x k ^ 2 ≤ (n : ℝ) := by
    unfold ValidMove at h_valid_n_sub1
    rw [if_neg h_not_even_n_sub1] at h_valid_n_sub1
    have h1_real_nn : ((∑ k ∈ Finset.Iic (n - 1), (play alice_draw_strat bazza k) ^ 2) : ℝ) ≤ (((n - 1 + 1 : ℕ) : NNReal) : ℝ) := by
      exact imo_2025_p5_3_2 bazza alice_draw_strat n h_valid_n_sub1
    have h_lhs : ((∑ k ∈ Finset.Iic (n - 1), (play alice_draw_strat bazza k) ^ 2) : ℝ) = ∑ k ∈ Finset.Iic (n - 1), x k ^ 2 := by
      push_cast
      rfl
    have h_rhs : (((n - 1 + 1 : ℕ) : NNReal) : ℝ) = (n : ℝ) := by
      have eq1 : n - 1 + 1 = n := by omega
      rw [eq1]
      rfl
    rw [h_lhs, h_rhs] at h1_real_nn
    exact h1_real_nn
  have h_sum_sq_2m : ∑ k ∈ Finset.range (2 * m), x k ^ 2 ≤ 2 * (m : ℝ) := by
    have h_Iic_eq : Finset.Iic (n - 1) = Finset.range (2 * m) := by
      ext i
      simp only [Finset.mem_Iic, Finset.mem_range]
      omega
    have h_eq : ∑ k ∈ Finset.Iic (n - 1), x k ^ 2 = ∑ k ∈ Finset.range (2 * m), x k ^ 2 := by rw [h_Iic_eq]
    rw [←h_eq]
    have h_n_cast : (n : ℝ) = 2 * (m : ℝ) := by
      have h1 : (n : ℝ) = ((2 * m : ℕ) : ℝ) := by rw [hm_eq]
      rw [h1]
      push_cast
      ring
    rw [h_n_cast] at h_sum_sq
    exact h_sum_sq
  have hl_split : ∀ (f : ℕ → ℝ) (m' : ℕ), ∑ k ∈ Finset.range (2 * m'), f k =
    (∑ j ∈ Finset.range m', f (2 * j)) + (∑ j ∈ Finset.range m', f (2 * j + 1)) := by
    intro f m'
    induction' m' with d hd
    .
      simp
    .
      have h_2d1 : 2 * (d + 1) = 2 * d + 2 := by omega
      rw [h_2d1]
      have h_split1 : ∑ k ∈ Finset.range (2 * d + 2), f k = (∑ k ∈ Finset.range (2 * d + 1), f k) + f (2 * d + 1) := Finset.sum_range_succ _ _
      have h_split2 : ∑ k ∈ Finset.range (2 * d + 1), f k = (∑ k ∈ Finset.range (2 * d), f k) + f (2 * d) := Finset.sum_range_succ _ _
      rw [h_split1, h_split2, hd]
      have eq1 : ∑ k ∈ Finset.range (d + 1), f (2 * k) = (∑ k ∈ Finset.range d, f (2 * k)) + f (2 * d) := Finset.sum_range_succ _ _
      have eq2 : ∑ k ∈ Finset.range (d + 1), f (2 * k + 1) = (∑ k ∈ Finset.range d, f (2 * k + 1)) + f (2 * d + 1) := Finset.sum_range_succ _ _
      rw [eq1, eq2]
      ring
  have h_sum_sq_2m_split : (∑ j ∈ Finset.range m, x (2 * j) ^ 2) + (∑ j ∈ Finset.range m, x (2 * j + 1) ^ 2) ≤ 2 * (m : ℝ) := by
    have eq_sq := hl_split (fun k => x k ^ 2) m
    rw [←eq_sq]
    exact h_sum_sq_2m
  have hx_even_zero : ∀ j ∈ Finset.range (m - 1), x (2 * (j + 1)) = 0 := by
    intro j hj
    dsimp only [x]
    have h_play : play alice_draw_strat bazza (2 * (j + 1)) = alice_draw_strat (j + 1) (fun k => play alice_draw_strat bazza k) := by
      calc play alice_draw_strat bazza (2 * (j + 1))
        _ = if (2 * (j + 1)) % 2 = 0 then alice_draw_strat ((2 * (j + 1)) / 2) (fun k => play alice_draw_strat bazza k) else bazza ((2 * (j + 1)) / 2) (fun k => play alice_draw_strat bazza k) := by rw [play]
        _ = alice_draw_strat ((2 * (j + 1)) / 2) (fun k => play alice_draw_strat bazza k) := by
          have mod_eq : (2 * (j + 1)) % 2 = 0 := by omega
          rw [if_pos mod_eq]
        _ = alice_draw_strat (j + 1) (fun k => play alice_draw_strat bazza k) := by
          have div_eq : (2 * (j + 1)) / 2 = j + 1 := by omega
          rw [div_eq]
    rw [h_play, h_alice_draw_strat]
    dsimp only
    have ne_zero : j + 1 ≠ 0 := by omega
    rw [if_neg ne_zero]
    rfl
  have h_sum_even_zero : ∑ j ∈ Finset.range (m - 1), x (2 * (j + 1)) ^ 2 = 0 := by
    have h_all_zero : ∀ j ∈ Finset.range (m - 1), x (2 * (j + 1)) ^ 2 = 0 := by
      intro j hj
      have h1 : x (2 * (j + 1)) = 0 := hx_even_zero j hj
      rw [h1, zero_pow]
      norm_num
    exact Finset.sum_eq_zero h_all_zero
  have hx0_sq : x 0 ^ 2 = 1 / 2 := by
    rw [hx0_val]
    have h2 : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by positivity)
    calc ((1 : ℝ) / √(2 : ℝ)) ^ 2
      _ = (1 : ℝ) ^ 2 / (√(2 : ℝ)) ^ 2 := div_pow _ _ _
      _ = 1 / 2 := by rw [one_pow, h2]
  have h_even_val : ∑ j ∈ Finset.range m, x (2 * j) ^ 2 = 1 / 2 := by
    have hm_eq2 : m = m - 1 + 1 := by omega
    exact
      imo_2025_p5_3_3 bazza alice_draw_strat h_alice_draw_strat m hm_pos x rfl hx0_val hx_even_zero
        h_sum_even_zero hx0_sq hm_eq2
  have h_sum_odd_sq : ∑ j ∈ Finset.range m, x (2 * j + 1) ^ 2 ≤ 2 * (m : ℝ) - 1 / 2 := by
    have h1 : 1 / 2 + ∑ j ∈ Finset.range m, x (2 * j + 1) ^ 2 ≤ 2 * (m : ℝ) := by
      calc 1 / 2 + ∑ j ∈ Finset.range m, x (2 * j + 1) ^ 2
        _ = (∑ j ∈ Finset.range m, x (2 * j) ^ 2) + ∑ j ∈ Finset.range m, x (2 * j + 1) ^ 2 := by rw [h_even_val]
        _ ≤ 2 * (m : ℝ) := h_sum_sq_2m_split
    linarith
  have cauchy_schwarz : (∑ j ∈ Finset.range m, x (2 * j + 1)) ^ 2 ≤ (∑ j ∈ Finset.range m, x (2 * j + 1) ^ 2) * (m : ℝ) := by
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun j ↦ x (2 * j + 1)) (fun _ ↦ (1 : ℝ))
    have h_sum_one : ∑ j ∈ Finset.range m, (1 : ℝ) ^ 2 = m := by
      have : ∀ j ∈ Finset.range m, (1 : ℝ) ^ 2 = 1 := fun _ _ => by norm_num
      rw [Finset.sum_congr rfl this]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_one _
    have h_sum_fx : ∑ j ∈ Finset.range m, (x (2 * j + 1) * 1) = ∑ j ∈ Finset.range m, x (2 * j + 1) := by
      have : ∀ j ∈ Finset.range m, x (2 * j + 1) * 1 = x (2 * j + 1) := fun _ _ => mul_one _
      exact Finset.sum_congr rfl this
    rw [h_sum_one, h_sum_fx] at hCS
    exact hCS
  have h_bound_sq : (∑ j ∈ Finset.range m, x (2 * j + 1)) ^ 2 ≤ (2 * (m : ℝ) - 1 / 2) * (m : ℝ) := by
    have hpos_m : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have h_bound := mul_le_mul_of_nonneg_right h_sum_odd_sq hpos_m
    exact le_trans cauchy_schwarz h_bound
  have h_sum_odd_nonneg : 0 ≤ ∑ j ∈ Finset.range m, x (2 * j + 1) := by
    apply Finset.sum_nonneg
    intro j _
    dsimp only [x]
    exact NNReal.coe_nonneg _
  have h_inside_le : (2 * (m : ℝ) - 1 / 2) * (m : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
    have : 0 ≤ (m : ℝ) / 2 := div_nonneg (Nat.cast_nonneg m) (by norm_num)
    linarith
  have h_sqrt_le_sqrt : √( (2 * (m : ℝ) - 1 / 2) * (m : ℝ) ) ≤ √(2 * (m : ℝ) ^ 2) := Real.sqrt_le_sqrt h_inside_le
  have h_sqrt_2m2 : √(2 * (m : ℝ) ^ 2) = (m : ℝ) * √2 := by
    have eq1 : 2 * (m : ℝ) ^ 2 = (m : ℝ) ^ 2 * 2 := by ring
    rw [eq1]
    rw [Real.sqrt_mul (sq_nonneg (m : ℝ))]
    rw [Real.sqrt_sq (Nat.cast_nonneg m)]
  have h_sum_odd_bound : ∑ j ∈ Finset.range m, x (2 * j + 1) ≤ (m : ℝ) * √2 := by
    have hl1 : √( (∑ j ∈ Finset.range m, x (2 * j + 1)) ^ 2 ) ≤ √( (2 * (m : ℝ) - 1 / 2) * (m : ℝ) ) := Real.sqrt_le_sqrt h_bound_sq
    rw [Real.sqrt_sq h_sum_odd_nonneg] at hl1
    calc ∑ j ∈ Finset.range m, x (2 * j + 1)
      _ ≤ √( (2 * (m : ℝ) - 1 / 2) * (m : ℝ) ) := hl1
      _ ≤ √(2 * (m : ℝ) ^ 2) := h_sqrt_le_sqrt
      _ = (m : ℝ) * √2 := h_sqrt_2m2
  have h_sum_n : ∑ k ∈ Finset.Iic n, x k = x 0 + ∑ j ∈ Finset.range m, x (2 * j + 1) := by
    have h_Iic_n : Finset.Iic n = Finset.range (2 * m + 1) := by
      ext i
      simp only [Finset.mem_Iic, Finset.mem_range]
      omega
    rw [h_Iic_n]
    have h_split : ∑ k ∈ Finset.range (2 * m + 1), x k = ∑ k ∈ Finset.range (2 * m), x k + x (2 * m) := Finset.sum_range_succ x (2 * m)
    rw [h_split]
    have hx_2m_zero : x (2 * m) = 0 := by
      dsimp only [x]
      have h_play : play alice_draw_strat bazza (2 * m) = alice_draw_strat m (fun k => play alice_draw_strat bazza k) := by
        calc play alice_draw_strat bazza (2 * m)
          _ = if (2 * m) % 2 = 0 then alice_draw_strat ((2 * m) / 2) (fun k => play alice_draw_strat bazza k) else bazza ((2 * m) / 2) (fun k => play alice_draw_strat bazza k) := by rw [play]
          _ = alice_draw_strat ((2 * m) / 2) (fun k => play alice_draw_strat bazza k) := by
            have mod_eq : (2 * m) % 2 = 0 := by omega
            rw [if_pos mod_eq]
          _ = alice_draw_strat m (fun k => play alice_draw_strat bazza k) := by
            have div_eq : (2 * m) / 2 = m := by omega
            rw [div_eq]
      rw [h_play, h_alice_draw_strat]
      dsimp only
      have hm_not_zero : m ≠ 0 := by omega
      rw [if_neg hm_not_zero]
      rfl
    rw [hx_2m_zero, add_zero]
    rw [hl_split x m]
    have h_sum_even : ∑ j ∈ Finset.range m, x (2 * j) = x 0 := by
      have hm_eq2 : m = m - 1 + 1 := by omega
      exact imo_2025_p5_3_4 m x hm_pos hx_even_zero hm_eq2
    rw [h_sum_even]
  have h_bound_simplify : (1 : ℝ) / √2 + (m : ℝ) * √2 = (2 * (m : ℝ) + 1) / √2 := by
    have h_pos : (0 : ℝ) ≤ 2 := by norm_num
    have hj : √(2:ℝ) ≠ 0 := by positivity
    exact imo_2025_p5_3_5 m
  have h_lam_bound : (2 * (m : ℝ) + 1) / √2 ≤ lam * (n + 1 : ℝ) := by
    exact imo_2025_p5_3_6 lam hge n m rfl hm_eq
  have h_total_bound : ∑ k ∈ Finset.Iic n, x k ≤ (1 : ℝ) / √2 + (m : ℝ) * √2 := by
    exact imo_2025_p5_3_7 n m x hx0_val h_sum_odd_bound h_sum_n
  have h_sum_le_lam : ∑ k ∈ Finset.Iic n, x k ≤ lam * ((n + 1 : ℕ) : ℝ) := by
    exact imo_2025_p5_3_8 lam n m x h_total_bound h_bound_simplify h_lam_bound
  have h_valid_n : ValidMove lam (play alice_draw_strat bazza) n := by
    exact
      imo_2025_p5_3_9 lam bazza alice_draw_strat n (fun (k : ℕ) ↦ ↑(play alice_draw_strat bazza k))
        rfl M hM_eq h_sum_le_lam
  exact hn_in h_valid_n

lemma imo_2025_p5_4_8
  (k : ℕ)
  (h_k : ¬k = (0 : ℕ))
  (k' : ℕ)
  (h_k' : k' = k - (1 : ℕ))
  (h_k_eq : k = k' + (1 : ℕ)) :
  (2 : ℝ) * (k' : ℝ) + (2 : ℝ) = (2 : ℝ) * (k : ℝ) :=
by
  have step2 : (k : ℝ) = ((k' + (1 : ℕ) : ℕ) : ℝ) :=
    congrArg (fun (x : ℕ) => (x : ℝ)) h_k_eq
  have step3 : ((k' + (1 : ℕ) : ℕ) : ℝ) = (k' : ℝ) + (1 : ℝ) :=
    by push_cast; rfl
  have step4 : (k : ℝ) = (k' : ℝ) + (1 : ℝ) :=
    Eq.trans step2 step3
  have step5 : (2 : ℝ) * (k : ℝ) = (2 : ℝ) * ((k' : ℝ) + (1 : ℝ)) :=
    congrArg (fun (x : ℝ) => (2 : ℝ) * x) step4
  have step6 : (2 : ℝ) * ((k' : ℝ) + (1 : ℝ)) = (2 : ℝ) * (k' : ℝ) + (2 : ℝ) * (1 : ℝ) :=
    mul_add (2 : ℝ) (k' : ℝ) (1 : ℝ)
  have step7 : (2 : ℝ) * (1 : ℝ) = (2 : ℝ) :=
    mul_one (2 : ℝ)
  have step8_aux : (2 : ℝ) * (k' : ℝ) + (2 : ℝ) * (1 : ℝ) = (2 : ℝ) * (k' : ℝ) + (2 : ℝ) :=
    congrArg (fun (x : ℝ) => (2 : ℝ) * (k' : ℝ) + x) step7
  have step8 : (2 : ℝ) * ((k' : ℝ) + (1 : ℝ)) = (2 : ℝ) * (k' : ℝ) + (2 : ℝ) :=
    Eq.trans step6 step8_aux
  have step9 : (2 : ℝ) * (k : ℝ) = (2 : ℝ) * (k' : ℝ) + (2 : ℝ) :=
    Eq.trans step5 step8
  have step10 : (2 : ℝ) * (k' : ℝ) + (2 : ℝ) = (2 : ℝ) * (k : ℝ) :=
    Eq.symm step9
  exact step10

lemma imo_2025_p5_4_7 :
  ((1 : ℝ) / Real.sqrt (2 : ℝ)) ^ (2 : ℕ) * (2 : ℝ) = (1 : ℝ) :=
by
  have x : ℝ := 1
  have y : ℝ := 2
  have n : ℕ := 2
  have h_y_pos : (0 : ℝ) ≤ 2 := by norm_num
  have step2 : Real.sqrt (2 : ℝ) ^ (2 : ℕ) = (2 : ℝ) := Real.sq_sqrt h_y_pos
  have step3 : ((1 : ℝ) / Real.sqrt (2 : ℝ)) ^ (2 : ℕ) = (1 : ℝ) ^ (2 : ℕ) / Real.sqrt (2 : ℝ) ^ (2 : ℕ) :=
    div_pow (1 : ℝ) (Real.sqrt (2 : ℝ)) (2 : ℕ)
  have step4 : (1 : ℝ) ^ (2 : ℕ) = (1 : ℝ) := one_pow (2 : ℕ)
  have step5 : Real.sqrt (2 : ℝ) ^ (2 : ℕ) = (2 : ℝ) := step2
  have step6 : ((1 : ℝ) / Real.sqrt (2 : ℝ)) ^ (2 : ℕ) = (1 : ℝ) / (2 : ℝ) := by
    rw [step3, step4, step5]
  have step7 : ((1 : ℝ) / Real.sqrt (2 : ℝ)) ^ (2 : ℕ) * (2 : ℝ) = ((1 : ℝ) / (2 : ℝ)) * (2 : ℝ) := by
    rw [step6]
  have h_two_ne_zero : (2 : ℝ) ≠ 0 := by norm_num
  have step8 : ((1 : ℝ) / (2 : ℝ)) * (2 : ℝ) = (1 : ℝ) := div_mul_cancel₀ (1 : ℝ) h_two_ne_zero
  exact Eq.trans step7 step8

lemma imo_2025_p5_4_2
  (x : ℕ → NNReal)
  (k : ℕ) :
  ∑ i ∈ Finset.Iic ((2 : ℕ) * k + (1 : ℕ)), (x i : ℝ) ^ (2 : ℕ) =
    ∑ i ∈ Finset.range ((2 : ℕ) * k + (2 : ℕ)), (x i : ℝ) ^ (2 : ℕ) :=
by
  have step2 : ∀ i : ℕ, i ∈ Finset.Iic ((2 : ℕ) * k + (1 : ℕ)) ↔ i ≤ (2 : ℕ) * k + (1 : ℕ) := by
    intro i
    exact Finset.mem_Iic
  have step3 : ∀ i : ℕ, i ∈ Finset.range ((2 : ℕ) * k + (2 : ℕ)) ↔ i < (2 : ℕ) * k + (2 : ℕ) := by
    intro i
    exact Finset.mem_range
  have step4 : ∀ a b : ℕ, a < b + 1 ↔ a ≤ b := by
    intro a b
    omega
  have step5 : ∀ i : ℕ, i < ((2 : ℕ) * k + (1 : ℕ)) + 1 ↔ i ≤ (2 : ℕ) * k + (1 : ℕ) := by
    intro i
    exact step4 i ((2 : ℕ) * k + (1 : ℕ))
  have step6 : ((2 : ℕ) * k + (1 : ℕ)) + 1 = (2 : ℕ) * k + (2 : ℕ) := by
    calc
      ((2 : ℕ) * k + (1 : ℕ)) + 1 = (2 : ℕ) * k + ((1 : ℕ) + 1) := by rw [add_assoc]
      _ = (2 : ℕ) * k + (2 : ℕ) := by rfl
  have step7 : ∀ i : ℕ, i < (2 : ℕ) * k + (2 : ℕ) ↔ i ≤ (2 : ℕ) * k + (1 : ℕ) := by
    intro i
    have h := step5 i
    rw [step6] at h
    exact h
  have step8 : ∀ i : ℕ, i ∈ Finset.Iic ((2 : ℕ) * k + (1 : ℕ)) ↔ i ∈ Finset.range ((2 : ℕ) * k + (2 : ℕ)) := by
    intro i
    calc
      i ∈ Finset.Iic ((2 : ℕ) * k + (1 : ℕ)) ↔ i ≤ (2 : ℕ) * k + (1 : ℕ) := step2 i
      _ ↔ i < (2 : ℕ) * k + (2 : ℕ) := Iff.symm (step7 i)
      _ ↔ i ∈ Finset.range ((2 : ℕ) * k + (2 : ℕ)) := Iff.symm (step3 i)
  have step9 : Finset.Iic ((2 : ℕ) * k + (1 : ℕ)) = Finset.range ((2 : ℕ) * k + (2 : ℕ)) := by
    ext i
    exact step8 i
  rw [step9]

lemma imo_2025_p5_4_1 (k : ℕ) :
  ¬Even ((2 : ℕ) * k + (1 : ℕ)) :=
by
  intro h_even
  rcases h_even with ⟨m, hm⟩
  have h_eq : 2 * k + 1 = 2 * m := by omega
  have h_or : m ≤ k ∨ m > k := le_or_lt m k
  cases h_or with
  | inl hle =>
    have h2m_le_2k : 2 * m ≤ 2 * k := Nat.mul_le_mul_left 2 hle
    have h1_gt_0 : (1 : ℕ) > 0 := by omega
    have h2k_lt_2k_plus_1 : 2 * k < 2 * k + 1 := by
      calc
        2 * k = 2 * k + 0 := by omega
        _ < 2 * k + 1 := Nat.add_lt_add_left h1_gt_0 (2 * k)
    have h2m_lt_2k_plus_1 : 2 * m < 2 * k + 1 := lt_of_le_of_lt h2m_le_2k h2k_lt_2k_plus_1
    have h_contra : 2 * m < 2 * m := by
      have h_temp := h2m_lt_2k_plus_1
      rw [h_eq] at h_temp
      exact h_temp
    exact lt_irrefl (2 * m) h_contra
  | inr hlt =>
    have hm_ge_k_plus_1 : k + 1 ≤ m := hlt
    have h2m_ge_2_k_plus_1 : 2 * (k + 1) ≤ 2 * m := Nat.mul_le_mul_left 2 hm_ge_k_plus_1
    have h_distrib : 2 * (k + 1) = 2 * k + 2 := by ring
    have h2m_ge_2k_plus_2 : 2 * k + 2 ≤ 2 * m := by
      have h_temp := h2m_ge_2_k_plus_1
      rw [h_distrib] at h_temp
      exact h_temp
    have h2_gt_1 : (2 : ℕ) > 1 := by omega
    have h2k_plus_2_gt_2k_plus_1 : 2 * k + 1 < 2 * k + 2 := Nat.add_lt_add_left h2_gt_1 (2 * k)
    have h2m_gt_2k_plus_1 : 2 * k + 1 < 2 * m := lt_of_lt_of_le h2k_plus_2_gt_2k_plus_1 h2m_ge_2k_plus_2
    have h_contra : 2 * m < 2 * m := by
      have h_temp := h2m_gt_2k_plus_1
      rw [h_eq] at h_temp
      exact h_temp
    exact lt_irrefl (2 * m) h_contra

lemma imo_2025_p5_4_4 (x : ℕ → NNReal) (k : ℕ) :
  ∑ i ∈ Finset.Iic ((2 : ℕ) * k + (1 : ℕ)), (x i : ℝ) ^ (2 : ℕ) =
    ∑ i ∈ Finset.range ((2 : ℕ) * k + (2 : ℕ)), (x i : ℝ) ^ (2 : ℕ) :=
by
  have step4 : ∀ i n : ℕ, i ≤ n ↔ i < n + 1 := by
    intro i n
    omega
  have step6 : ∀ n : ℕ, Finset.Iic n = Finset.range (n + 1) := by
    intro n
    ext i
    rw [Finset.mem_Iic, Finset.mem_range]
    exact step4 i n
  have step7 : Finset.Iic ((2 : ℕ) * k + (1 : ℕ)) = Finset.range (((2 : ℕ) * k + (1 : ℕ)) + 1) := by
    exact step6 ((2 : ℕ) * k + (1 : ℕ))
  have step8 : ((2 : ℕ) * k + (1 : ℕ)) + 1 = (2 : ℕ) * k + ((1 : ℕ) + 1) := by
    omega
  have step9 : (1 : ℕ) + 1 = (2 : ℕ) := by
    rfl
  have step10 : ((2 : ℕ) * k + (1 : ℕ)) + 1 = (2 : ℕ) * k + (2 : ℕ) := by
    rw [step8, step9]
  have step11 : Finset.Iic ((2 : ℕ) * k + (1 : ℕ)) = Finset.range ((2 : ℕ) * k + (2 : ℕ)) := by
    rw [step7, step10]
  have step12 : ∀ (A B : Finset ℕ) (f : ℕ → ℝ), A = B → ∑ i ∈ A, f i = ∑ i ∈ B, f i := by
    intro A B f h
    rw [h]
  have step14 : ∑ i ∈ Finset.Iic ((2 : ℕ) * k + (1 : ℕ)), (x i : ℝ) ^ (2 : ℕ) = ∑ i ∈ Finset.range ((2 : ℕ) * k + (2 : ℕ)), (x i : ℝ) ^ (2 : ℕ) := by
    exact step12 (Finset.Iic ((2 : ℕ) * k + (1 : ℕ))) (Finset.range ((2 : ℕ) * k + (2 : ℕ))) (fun i ↦ (x i : ℝ) ^ (2 : ℕ)) step11
  exact step14

lemma imo_2025_p5_4_3 (k : ℕ) :
  ¬Even ((2 : ℕ) * k + (1 : ℕ)) :=
by
  intro hEven
  rcases hEven with ⟨m, hm⟩
  rcases le_or_gt m k with hle | hlt
  ·
    have h5 : 2 * m ≤ 2 * k := Nat.mul_le_mul_left 2 hle
    have h6 : 2 * k < 2 * k + 1 := Nat.lt_succ_self (2 * k)
    have h7 : 2 * m < 2 * k + 1 := lt_of_le_of_lt h5 h6
    have h8 : 2 * k + 1 < 2 * k + 1 := by
      calc 2 * k + 1 = 2 * m := by omega
        _ < 2 * k + 1 := h7
    exact lt_irrefl (2 * k + 1) h8
  ·
    have h11 : k + 1 ≤ m := hlt
    have h12 : 2 * (k + 1) ≤ 2 * m := Nat.mul_le_mul_left 2 h11
    have h13 : 2 * (k + 1) = 2 * k + 2 := by rw [mul_add, mul_one]
    have h14 : 2 * k + 2 ≤ 2 * m := by
      calc 2 * k + 2 = 2 * (k + 1) := h13.symm
        _ ≤ 2 * m := h12
    have h15 : 2 * k + 1 < 2 * k + 2 := Nat.lt_succ_self (2 * k + 1)
    have h16 : 2 * k + 1 < 2 * m := lt_of_lt_of_le h15 h14
    have h17 : 2 * k + 1 < 2 * k + 1 := by
      calc 2 * k + 1 < 2 * m := h16
        _ = 2 * k + 1 := by omega
    exact lt_irrefl (2 * k + 1) h17

lemma imo_2025_p5_4_0 (x : ℕ → NNReal) (k : ℕ) :
  ∑ i ∈ Finset.Iic ((2 : ℕ) * k), (x i : ℝ) = ∑ i ∈ Finset.range ((2 : ℕ) * k + (1 : ℕ)), (x i : ℝ) :=
by
  let N := (2 : ℕ) * k
  have step_5 : ∀ i n : ℕ, i < n + (1 : ℕ) ↔ i ≤ n := by
    intro i n
    constructor
    .
      intro h; omega
    .
      intro h; omega
  have step_7 : Finset.Iic N = Finset.range (N + (1 : ℕ)) := by
    ext i
    rw [Finset.mem_Iic, Finset.mem_range]
    exact (step_5 i N).symm
  have step_8 : Finset.Iic ((2 : ℕ) * k) = Finset.range ((2 : ℕ) * k + (1 : ℕ)) := step_7
  have step_9 : ∀ (A B : Finset ℕ) (f : ℕ → ℝ), A = B → ∑ i ∈ A, f i = ∑ i ∈ B, f i := by
    intro A B f hAB
    rw [hAB]
  have step_10_11 : ∑ i ∈ Finset.Iic ((2 : ℕ) * k), (x i : ℝ) = ∑ i ∈ Finset.range ((2 : ℕ) * k + (1 : ℕ)), (x i : ℝ) := by
    have h_subst := step_9 (Finset.Iic ((2 : ℕ) * k)) (Finset.range ((2 : ℕ) * k + (1 : ℕ))) (fun i ↦ (x i : ℝ)) step_8
    exact h_subst
  exact step_10_11

lemma imo_2025_p5_4_6 (k' : ℕ) :
  (1 : ℝ) / Real.sqrt (2 : ℝ) * ((2 : ℝ) * (k' : ℝ) + (1 : ℝ)) - (k' : ℝ) * Real.sqrt (2 : ℝ) = (1 : ℝ) / Real.sqrt (2 : ℝ) := by
  let x : ℝ := (k' : ℝ)
  let s : ℝ := Real.sqrt (2 : ℝ)
  have hs_sq : s * s = (2 : ℝ) := by
    change Real.sqrt (2 : ℝ) * Real.sqrt (2 : ℝ) = (2 : ℝ)
    exact Real.mul_self_sqrt (by norm_num)
  have hs_neq_zero : s ≠ 0 := by
    intro h
    have h_zero : s * s = 0 := by
      calc s * s = 0 * s := by rw [h]
        _ = 0 := zero_mul s
    rw [hs_sq] at h_zero
    revert h_zero
    norm_num
  calc (1 : ℝ) / s * ((2 : ℝ) * x + (1 : ℝ)) - x * s
    _ = ((1 / s) * ((2 : ℝ) * x) + (1 / s) * (1 : ℝ)) - x * s := by
      rw [mul_add (1 / s) ((2 : ℝ) * x) (1 : ℝ)]
    _ = ((1 / s) * ((2 : ℝ) * x) + 1 / s) - x * s := by
      rw [mul_one (1 / s)]
    _ = (((1 / s) * (2 : ℝ)) * x + 1 / s) - x * s := by
      rw [← mul_assoc (1 / s) (2 : ℝ) x]
    _ = (((1 / s) * (s * s)) * x + 1 / s) - x * s := by
      rw [← hs_sq]
    _ = ((((1 / s) * s) * s) * x + 1 / s) - x * s := by
      rw [← mul_assoc (1 / s) s s]
    _ = ((1 * s) * x + 1 / s) - x * s := by
      have h_inv : (1 / s) * s = 1 := by
        rw [one_div]
        exact inv_mul_cancel₀ hs_neq_zero
      rw [h_inv]
    _ = (s * x + 1 / s) - x * s := by
      rw [one_mul s]
    _ = (s * x + 1 / s) - s * x := by
      rw [mul_comm x s]
    _ = (1 / s + s * x) - s * x := by
      rw [add_comm (s * x) (1 / s)]
    _ = (1 / s + s * x) + -(s * x) := by
      rw [sub_eq_add_neg (1 / s + s * x) (s * x)]
    _ = 1 / s + (s * x + -(s * x)) := by
      rw [add_assoc (1 / s) (s * x) (-(s * x))]
    _ = 1 / s + 0 := by
      rw [add_neg_cancel (s * x)]
    _ = 1 / s := by
      rw [add_zero (1 / s)]

lemma imo_2025_p5_4_5
  (lam : ℝ)
  (x : ℕ → NNReal)
  (k' : ℕ)
  (A : Set ℕ)
  (h_A : A = ({m : ℕ | ¬ValidMove lam x m} : Set ℕ))
  (h_2k_not_A : (2 : ℕ) * k' ∉ A) :
  ValidMove lam x ((2 : ℕ) * k') :=
by
  have step1 : (2 : ℕ) * k' ∉ A := h_2k_not_A
  have step2 : A = ({m : ℕ | ¬ValidMove lam x m} : Set ℕ) := h_A
  have step3 : (2 : ℕ) * k' ∉ ({m : ℕ | ¬ValidMove lam x m} : Set ℕ) := by
    rw [step2] at step1
    exact step1
  have step6 : ¬(¬ValidMove lam x ((2 : ℕ) * k')) := step3
  have step8 : ValidMove lam x ((2 : ℕ) * k') := by
    by_contra h
    exact step6 h
  exact step8

lemma imo_2025_p5_4
  (lam : ℝ)
  (hlam_pos : (0 : ℝ) < lam)
  (hlam_lt : lam < (1 : ℝ) / Real.sqrt (2 : ℝ))
  (bazza_strat : BazzaStrategy)
  (h_bazza_strat : bazza_strat = fun (n : ℕ) (xs : Fin ((2 : ℕ) * n + (1 : ℕ)) → NNReal) =>
    ⟨Real.sqrt (max (0 : ℝ) ((2 : ℝ) - (xs ⟨(2 : ℕ) * n, Nat.lt_add_one ((2 : ℕ) * n)⟩ : ℝ) ^ (2 : ℕ))), Real.sqrt_nonneg _⟩)
  (alice : AliceStrategy) :
  ∃ (n : ℕ), IsLeast {m : ℕ | ¬ValidMove lam (play alice bazza_strat) m} n ∧ Even n := by
  let x := play alice bazza_strat
  have hpos : ∀ (n : ℕ), 0 ≤ (x n : ℝ) := fun n => NNReal.coe_nonneg (x n)
  have h_valid_even : ∀ (k : ℕ), ValidMove lam x (2 * k) → ∑ i ∈ Finset.range (2 * k + 1), (x i : ℝ) ≤ lam * (2 * (k : ℝ) + 1) := by
    intro k hk
    unfold ValidMove at hk
    have heven : Even (2 * k) := even_two_mul k
    rw [if_pos heven] at hk
    have hk_R : ((∑ i ∈ Finset.Iic (2 * k), x i) : ℝ) ≤ lam * (2 * (k : ℝ) + 1) := by exact_mod_cast hk
    have H_sum : ((∑ i ∈ Finset.Iic (2 * k), x i) : ℝ) = ∑ i ∈ Finset.range (2 * k + 1), (x i : ℝ) := by
      exact imo_2025_p5_4_0 x k
    rw [← H_sum]
    exact hk_R
  have h_invalid_odd : ∀ (k : ℕ), ¬ ValidMove lam x (2 * k + 1) → (∑ i ∈ Finset.range (2 * k + 2), (x i : ℝ) ^ 2) > 2 * (k : ℝ) + 2 := by
    intro k hk
    unfold ValidMove at hk
    have hodd : ¬ Even (2 * k + 1) := by exact imo_2025_p5_4_1 k
    rw [if_neg hodd] at hk
    have hk_gt : 2 * (k : ℝ) + 2 < ((∑ i ∈ Finset.Iic (2 * k + 1), (x i)^2) : ℝ) := by
      push_neg at hk
      have h1 : ((2 * k + 2 : ℕ) : ℝ) < ((∑ i ∈ Finset.Iic (2 * k + 1), (x i) ^ 2) : ℝ) := by exact_mod_cast hk
      have h2 : ((2 * k + 2 : ℕ) : ℝ) = 2 * (k : ℝ) + 2 := by push_cast; ring
      rw [h2] at h1
      exact h1
    have H_sum : ((∑ i ∈ Finset.Iic (2 * k + 1), (x i)^2) : ℝ) = ∑ i ∈ Finset.range (2 * k + 2), (x i : ℝ)^2 := by
      exact imo_2025_p5_4_4 x k
    rw [H_sum] at hk_gt
    exact hk_gt
  have h_valid_odd : ∀ (k : ℕ), ValidMove lam x (2 * k + 1) → ∑ i ∈ Finset.range (2 * k + 2), (x i : ℝ) ^ 2 ≤ 2 * (k : ℝ) + 2 := by
    intro k hk
    unfold ValidMove at hk
    have hodd : ¬ Even (2 * k + 1) := by exact imo_2025_p5_4_1 k
    rw [if_neg hodd] at hk
    have hk_le : ((∑ i ∈ Finset.Iic (2 * k + 1), (x i) ^ 2) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast hk
    have h2 : ((2 * k + 2 : ℕ) : ℝ) = 2 * (k : ℝ) + 2 := by push_cast; ring
    rw [h2] at hk_le
    have H_sum : ((∑ i ∈ Finset.Iic (2 * k + 1), (x i)^2) : ℝ) = ∑ i ∈ Finset.range (2 * k + 2), (x i : ℝ)^2 := by
      exact imo_2025_p5_4_4 x k
    rw [← H_sum]
    exact hk_le
  have H_play : ∀ (k : ℕ), x (2 * k + 1) = bazza_strat k (fun m => x m.val) := by
    intro k
    change play alice bazza_strat (2 * k + 1) = _
    rw [play]
    have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    rw [if_neg h1, h2]
  have H2 : ∀ (k : ℕ), (x (2 * k + 1) : ℝ) = Real.sqrt (max 0 (2 - (x (2 * k) : ℝ) ^ 2)) := by
    intro k
    have hk := H_play k
    have hk_coe : (x (2 * k + 1) : ℝ) = ↑(bazza_strat k (fun m => x m.val)) := congrArg (fun m : NNReal => (m : ℝ)) hk
    rw [hk_coe, h_bazza_strat]
    rfl
  have H3 : ∀ (k : ℕ), ((x (2 * k + 1) : ℝ) ^ 2) = max 0 (2 - (x (2 * k) : ℝ) ^ 2) := by
    intro k
    rw [H2 k]
    exact Real.sq_sqrt (le_max_left 0 _)
  have H_pair_ge : ∀ (k : ℕ), Real.sqrt 2 ≤ (x (2 * k) : ℝ) + x (2 * k + 1) := by
    intro k
    have h_sq_ge_2 : 2 ≤ (x (2 * k) : ℝ) ^ 2 + (x (2 * k + 1) : ℝ) ^ 2 := by
      have h3k := H3 k
      have h_max := le_max_right (0 : ℝ) (2 - (x (2 * k) : ℝ) ^ 2)
      linarith
    have h_sq_add : (x (2 * k) : ℝ) ^ 2 + (x (2 * k + 1) : ℝ) ^ 2 ≤ ((x (2 * k) : ℝ) + x (2 * k + 1)) ^ 2 := by
      have h_expand : ((x (2 * k) : ℝ) + x (2 * k + 1)) ^ 2 = (x (2 * k) : ℝ) ^ 2 + (x (2 * k + 1) : ℝ) ^ 2 + 2 * (x (2 * k) : ℝ) * x (2 * k + 1) := by ring
      have h1 : 0 ≤ (x (2 * k) : ℝ) := hpos (2 * k)
      have h2 : 0 ≤ (x (2 * k + 1) : ℝ) := hpos (2 * k + 1)
      have h_prod : 0 ≤ 2 * (x (2 * k) : ℝ) * x (2 * k + 1) := by positivity
      linarith
    have H_sq_ge_2 : 2 ≤ ((x (2 * k) : ℝ) + x (2 * k + 1)) ^ 2 := by linarith
    have H_sqrt : Real.sqrt 2 ≤ Real.sqrt (((x (2 * k) : ℝ) + x (2 * k + 1)) ^ 2) := Real.sqrt_le_sqrt H_sq_ge_2
    have h_sum_pos : 0 ≤ (x (2 * k) : ℝ) + x (2 * k + 1) := by
      have h1 : 0 ≤ (x (2 * k) : ℝ) := hpos (2 * k)
      have h2 : 0 ≤ (x (2 * k + 1) : ℝ) := hpos (2 * k + 1)
      linarith
    rw [Real.sqrt_sq h_sum_pos] at H_sqrt
    exact H_sqrt
  have H_sum_pair : ∀ (k : ℕ), ∑ i ∈ Finset.range (2 * k), (x i : ℝ) = ∑ i ∈ Finset.range k, ((x (2 * i) : ℝ) + x (2 * i + 1)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hz1 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [hz1, Finset.sum_range_succ, Finset.sum_range_succ]
      have step2 : ∑ i ∈ Finset.range (k + 1), ((x (2 * i) : ℝ) + x (2 * i + 1)) = ∑ i ∈ Finset.range k, ((x (2 * i) : ℝ) + x (2 * i + 1)) + ((x (2 * k) : ℝ) + x (2 * k + 1)) := by
        rw [Finset.sum_range_succ]
      rw [step2, ih]
      ring
  have H_sum_split2 : ∀ (k : ℕ), ∑ i ∈ Finset.range (2 * k + 1), (x i : ℝ) = (x (2 * k) : ℝ) + ∑ i ∈ Finset.range k, ((x (2 * i) : ℝ) + x (2 * i + 1)) := by
    intro k
    have hz1 : 2 * k + 1 = 2 * k + 1 := rfl
    rw [hz1, Finset.sum_range_succ, ← H_sum_pair k]
    ring
  have H_sum_lower : ∀ (k : ℕ), ∑ i ∈ Finset.range k, (Real.sqrt 2) ≤ ∑ i ∈ Finset.range k, ((x (2 * i) : ℝ) + x (2 * i + 1)) := by
    intro k
    apply Finset.sum_le_sum
    intro i _
    exact H_pair_ge i
  have H_S2k_lower : ∀ (k : ℕ), (x (2 * k) : ℝ) + (k : ℝ) * Real.sqrt 2 ≤ ∑ i ∈ Finset.range (2 * k + 1), (x i : ℝ) := by
    intro k
    rw [H_sum_split2 k]
    have h_lower := H_sum_lower k
    have hk_sq : ∑ i ∈ Finset.range k, (Real.sqrt 2) = (k : ℝ) * Real.sqrt 2 := by simp [mul_comm]
    rw [hk_sq] at h_lower
    linarith
  let A := {m : ℕ | ¬ ValidMove lam x m}
  have H_A_nonempty : A.Nonempty := by
    by_contra hc
    have h_all_valid : ∀ (m : ℕ), ValidMove lam x m := by
      intro m
      by_contra hc_val
      have : m ∈ A := hc_val
      exact hc ⟨m, this⟩
    have H_k_bound : ∀ (k : ℕ), (k : ℝ) * Real.sqrt 2 ≤ lam * (2 * (k : ℝ) + 1) := by
      intro k
      have hv := h_valid_even k (h_all_valid (2 * k))
      have hl := H_S2k_lower k
      have hxpos : 0 ≤ (x (2 * k) : ℝ) := hpos (2 * k)
      linarith
    have h_sqrt2_pos : 0 < Real.sqrt 2 := by positivity
    have h_lam_sqrt2 : lam * Real.sqrt 2 < (1 / Real.sqrt 2) * Real.sqrt 2 := mul_lt_mul_of_pos_right hlam_lt h_sqrt2_pos
    have h_inv_mul : (1 / Real.sqrt 2) * Real.sqrt 2 = 1 := div_mul_cancel₀ 1 (by positivity)
    rw [h_inv_mul] at h_lam_sqrt2
    have h_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h_lam_2 : lam * 2 < Real.sqrt 2 := by
      calc lam * 2
        _ = lam * (Real.sqrt 2 * Real.sqrt 2) := by rw [h_sq]
        _ = (lam * Real.sqrt 2) * Real.sqrt 2 := by ring
        _ < 1 * Real.sqrt 2 := mul_lt_mul_of_pos_right h_lam_sqrt2 h_sqrt2_pos
        _ = Real.sqrt 2 := by ring
    have hlam_bound : Real.sqrt 2 - 2 * lam > 0 := by linarith
    have H_k_bound2 : ∀ (k : ℕ), (k : ℝ) * (Real.sqrt 2 - 2 * lam) ≤ lam := by
      intro k
      have hk1 := H_k_bound k
      have h_distrib : lam * (2 * (k : ℝ) + 1) = lam * 2 * (k : ℝ) + lam := by ring
      rw [h_distrib] at hk1
      have h_expand : (k : ℝ) * (Real.sqrt 2 - 2 * lam) = (k : ℝ) * Real.sqrt 2 - lam * 2 * (k : ℝ) := by ring
      rw [h_expand]
      linarith
    have H_k_le : ∀ (k : ℕ), (k : ℝ) ≤ lam / (Real.sqrt 2 - 2 * lam) := by
      intro k; exact (le_div_iff₀ hlam_bound).mpr (H_k_bound2 k)
    have h_arch : ∃ k : ℕ, lam / (Real.sqrt 2 - 2 * lam) < (k : ℝ) := exists_nat_gt (lam / (Real.sqrt 2 - 2 * lam))
    rcases h_arch with ⟨k_bad, hk_bad⟩
    have hk_le := H_k_le k_bad
    linarith
  have h_ex : ∃ n, n ∈ A := H_A_nonempty
  let N := Nat.find h_ex
  have hN : N ∈ A := Nat.find_spec h_ex
  have hN_least : ∀ (m : ℕ), m ∈ A → N ≤ m := fun m hm => Nat.find_min' h_ex hm
  have h_sq_sum_eq_2_all : ∀ (k : ℕ), 2 * k < N → (x (2 * k) : ℝ) ^ 2 + (x (2 * k + 1) : ℝ) ^ 2 = 2 := by
    intro k' hk_lt
    have h_2k_not_A : 2 * k' ∉ A := fun h_in => by have := hN_least (2 * k') h_in; linarith
    have hv : ValidMove lam x (2 * k') := by
      exact imo_2025_p5_4_5 lam x k' {m : ℕ | ¬ValidMove lam x m} rfl h_2k_not_A
    have h_2k_le := h_valid_even k' hv
    have h_x2k_bound1 : (x (2 * k') : ℝ) + (k' : ℝ) * Real.sqrt 2 ≤ lam * (2 * (k' : ℝ) + 1) := by
      have h1 := H_S2k_lower k'
      linarith
    have h_strict : lam * (2 * (k' : ℝ) + 1) < (1 / Real.sqrt 2) * (2 * (k' : ℝ) + 1) := mul_lt_mul_of_pos_right hlam_lt (by positivity)
    have h_x2k_lt : (x (2 * k') : ℝ) < 1 / Real.sqrt 2 := by
      have h_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have h_rhs_simp : (1 / Real.sqrt 2) * (2 * (k' : ℝ) + 1) - (k' : ℝ) * Real.sqrt 2 = 1 / Real.sqrt 2 := by
        exact imo_2025_p5_4_6 k'
      linarith
    have h_x2k_sq_lt : (x (2 * k') : ℝ) ^ 2 < 1 / 2 := by
      have h_sq1 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        have H_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have eq1 : ((1 / Real.sqrt 2 : ℝ) ^ 2) * 2 = 1 := by
          exact imo_2025_p5_4_7
        calc (1 / Real.sqrt 2) ^ 2
          _ = ((1 / Real.sqrt 2 : ℝ) ^ 2) * 2 / 2 := by rw [mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
          _ = 1 / 2 := by rw [eq1]
      have ha : 0 ≤ (x (2 * k') : ℝ) := hpos (2 * k')
      have hb : 0 ≤ 1 / Real.sqrt 2 := by positivity
      have hs : (x (2 * k') : ℝ) ^ 2 < (1 / Real.sqrt 2) ^ 2 := by nlinarith
      linarith
    have h_bz : (x (2 * k' + 1) : ℝ) ^ 2 = max 0 (2 - (x (2 * k') : ℝ) ^ 2) := H3 k'
    have h_max_simp : max (0 : ℝ) (2 - (x (2 * k') : ℝ) ^ 2) = 2 - (x (2 * k') : ℝ) ^ 2 := max_eq_right (by linarith)
    rw [h_max_simp] at h_bz
    linarith
  have H_Q_split : ∀ (k : ℕ), ∑ i ∈ Finset.range (2 * k + 2), (x i : ℝ) ^ 2 =
    ∑ i ∈ Finset.range (2 * k), (x i : ℝ) ^ 2 + ((x (2 * k) : ℝ) ^ 2 + (x (2 * k + 1) : ℝ) ^ 2) := by
    intro m
    have hz1 : 2 * m + 2 = 2 * m + 1 + 1 := by omega
    have hz2 : 2 * m + 1 = 2 * m + 1 := rfl
    rw [hz1, Finset.sum_range_succ, hz2, Finset.sum_range_succ]
    ring
  have hN_even : Even N := by
    by_contra hc_odd_N
    have hN_odd : Odd N := by
      have h_or := Nat.even_or_odd N
      cases h_or with
      | inl he => exact False.elim (hc_odd_N he)
      | inr ho => exact ho
    rcases hN_odd with ⟨k, hk⟩
    have H_N_sum_sq_gt : 2 * (k : ℝ) + 2 < ∑ i ∈ Finset.range (2 * k + 2), (x i : ℝ) ^ 2 := by
      have hn : ¬ ValidMove lam x (2 * k + 1) := by
        have h_eq : N = 2 * k + 1 := hk
        have hN_A := hN
        rw [h_eq] at hN_A
        exact hN_A
      exact h_invalid_odd k hn
    have hk_split := H_Q_split k
    have H_sq_2k := h_sq_sum_eq_2_all k (by rw [hk]; omega)
    rw [H_sq_2k] at hk_split
    have h_bound_k : (∑ i ∈ Finset.range (2 * k), (x i : ℝ) ^ 2) ≤ 2 * (k : ℝ) := by
      by_cases h_k : k = 0
      .
        rw [h_k]
        simp only [Nat.zero_eq, mul_zero, Finset.range_zero, Finset.sum_empty, CharP.cast_eq_zero, le_refl]
      .
        let k' := k - 1
        have h_k_eq : k = k' + 1 := by omega
        let m := 2 * k - 1
        have hm_eq : m = 2 * k' + 1 := by omega
        have hm_lt : m < N := by rw [hk]; omega
        have hm_valid : ValidMove lam x m := by
          by_contra hc_in
          have h_le := hN_least m hc_in
          omega
        have hm_valid' : ValidMove lam x (2 * k' + 1) := by
          rw [← hm_eq]
          exact hm_valid
        have hm_le := h_valid_odd k' hm_valid'
        have h_m_plus_1 : 2 * k' + 2 = 2 * k := by omega
        have h_R_eq : (2 * k' + 2 : ℝ) = 2 * (k : ℝ) := by
          have : ((2 * k' + 2 : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) := congrArg _ h_m_plus_1
          have hz1 : ((2 * k' + 2 : ℕ) : ℝ) = 2 * (k' : ℝ) + 2 := by push_cast; ring
          have hz2 : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
          rw [hz1, hz2] at this
          exact this
        have h_R_eq2 : 2 * (k' : ℝ) + 2 = 2 * (k : ℝ) := by exact h_R_eq
        rw [h_m_plus_1] at hm_le
        rw [h_R_eq2] at hm_le
        exact hm_le
    linarith [h_bound_k, hk_split, H_N_sum_sq_gt]
  have hN_IsLeast : IsLeast A N := ⟨hN, hN_least⟩
  exact ⟨N, hN_IsLeast, hN_even⟩

theorem imo_2025_p5 :
  {lam : ℝ | 0 < lam ∧ ∃ alice : AliceStrategy, alice.Wins lam} = {lam : ℝ | 1 / Real.sqrt 2 < lam} ∧
  {lam : ℝ | 0 < lam ∧ ∃ bazza : BazzaStrategy, bazza.Wins lam} = {lam : ℝ | 0 < lam ∧ lam < 1 / Real.sqrt 2} := by
  constructor
  .
    ext lam
    simp only [Set.mem_setOf_eq]
    constructor
    ·
      rintro ⟨hlam_pos, alice, hwins⟩
      by_contra hc
      have hle : lam ≤ 1 / Real.sqrt 2 := le_of_not_lt hc
      let bazza_strat : BazzaStrategy := fun n xs =>
        let x_prev := (xs ⟨2 * n, lt_add_one (2 * n)⟩ : ℝ)
        ⟨Real.sqrt (max (0 : ℝ) (2 - x_prev ^ 2)), Real.sqrt_nonneg (max (0 : ℝ) (2 - x_prev ^ 2))⟩
      have hobstacle : ¬ ∃ n, IsLeast {m | ¬ValidMove lam (play alice bazza_strat) m} n ∧ Odd n := by
        exact imo_2025_p5_0 lam hlam_pos alice hwins hc hle bazza_strat rfl
      exact hobstacle (hwins bazza_strat)
    ·
      intro hlam_gt
      have h0 : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
      have hlam_pos : 0 < lam := lt_trans h0 hlam_gt
      have hN_exists : ∃ N : ℕ, 0 < N ∧ (2 : ℝ) * ((N : ℝ) + 1) ^ 2 / (4 * (N : ℝ) ^ 2 + (N : ℝ) + 1) < lam ^ 2 := by
        exact imo_2025_p5_1 lam hlam_gt hlam_pos
      obtain ⟨N, hN_pos, hN_prop⟩ := hN_exists
      let alice_strat : AliceStrategy := fun n xs =>
        if hn : n = 0 then (⟨max (0 : ℝ) lam, le_max_left (0 : ℝ) lam⟩ : NNReal)
        else if hn2 : n < N then (⟨0, le_refl 0⟩ : NNReal)
        else if hn3 : n = N then
          let S := ∑ j : Fin (2 * n), (xs j : ℝ)
          (⟨max (0 : ℝ) (lam * (2 * (N : ℝ) + 1) - S), le_max_left (0 : ℝ) (lam * (2 * (N : ℝ) + 1) - S)⟩ : NNReal)
        else (⟨0, le_refl 0⟩ : NNReal)
      use hlam_pos, alice_strat
      intro bazza
      have halice_wins : ∃ n, IsLeast {m | ¬ValidMove lam (play alice_strat bazza) m} n ∧ Odd n := by
        exact imo_2025_p5_2 lam hlam_gt h0 hlam_pos N hN_pos hN_prop alice_strat rfl bazza
      exact halice_wins
  .
    ext lam
    simp only [Set.mem_setOf_eq]
    constructor
    ·
      rintro ⟨hlam_pos, bazza, hwins⟩
      by_contra hc
      have hc2 : ¬ (lam < 1 / Real.sqrt 2) := fun h => hc ⟨hlam_pos, h⟩
      have hge : 1 / Real.sqrt 2 ≤ lam := le_of_not_lt hc2
      let alice_draw_strat : AliceStrategy := fun n xs =>
        if n = 0 then ⟨(1 : ℝ) / Real.sqrt 2, by positivity⟩
        else ⟨0, le_refl 0⟩
      have hoc : ¬ ∃ n, IsLeast {m | ¬ValidMove lam (play alice_draw_strat bazza) m} n ∧ Even n := by
        exact imo_2025_p5_3 lam hlam_pos bazza hwins hc hc2 hge alice_draw_strat rfl
      exact hoc (hwins alice_draw_strat)
    ·
      rintro ⟨hlam_pos, hlam_lt⟩
      let bazza_strat : BazzaStrategy := fun n xs =>
        let x_prev := (xs ⟨2 * n, lt_add_one (2 * n)⟩ : ℝ)
        ⟨Real.sqrt (max (0 : ℝ) (2 - x_prev ^ 2)), Real.sqrt_nonneg (max (0 : ℝ) (2 - x_prev ^ 2))⟩
      use hlam_pos, bazza_strat
      intro alice
      have hbazza_wins : ∃ n, IsLeast {m | ¬ValidMove lam (play alice bazza_strat) m} n ∧ Even n := by
        exact imo_2025_p5_4 lam hlam_pos hlam_lt bazza_strat rfl alice
      exact hbazza_wins

#print axioms imo_2025_p5
