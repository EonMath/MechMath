import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 0
set_option pp.showLetValues true
open Real

lemma putnam_2025_b6_8 (r : ℝ) (hr_pos : (0 : ℝ) < r) (K : ℝ) (hK_ge_2 : (2 : ℝ) ≤ K)
  (hK_r2 : (1 : ℝ) ≤ K * r ^ (2 : ℕ)) (B : ℕ) (H_B_ge_1 : (1 : ℝ) ≤ (B : ℝ)) :
  (B : ℝ) ^ (1 : ℝ) ≤ (B : ℝ) ^ (K * (r * r)) := by
  have hr2 : K * r ^ (2 : ℕ) = K * (r * r) := by ring
  have h_exponent : (1 : ℝ) ≤ K * (r * r) := by
    rw [← hr2]
    exact hK_r2
  exact Real.rpow_le_rpow_of_exponent_le H_B_ge_1 h_exponent

lemma putnam_2025_b6_7 (r : ℝ) (g : ℕ → ℕ)
  (hg_pos : ∀ (n : ℕ), (0 : ℕ) < n → (0 : ℕ) < g n)
  (hg_gap : ∀ (n : ℕ), (0 : ℕ) < n → (g (g n) : ℝ) ^ r ≤ (g (n + (1 : ℕ)) : ℝ) - (g n : ℝ))
  (hr_pos : (0 : ℝ) < r)
  (hg_gn_pos : ∀ (n : ℕ), (1 : ℕ) ≤ n → (1 : ℕ) ≤ g n)
  (hg_strict_mono : ∀ (n : ℕ), (1 : ℕ) ≤ n → g n < g (n + (1 : ℕ)))
  (hg_mono : ∀ (n m : ℕ), (1 : ℕ) ≤ n → n ≤ m → g n ≤ g m)
  (hg_ge_n : ∀ (n : ℕ), (1 : ℕ) ≤ n → n ≤ g n)
  (x : ℕ)
  (hx_ge_2 : (2 : ℕ) ≤ x)
  (hx_ge_1 : (1 : ℕ) ≤ x)
  (B : ℕ)
  (hB : B = g (x + (1 : ℕ)))
  (D : ℝ)
  (hD : D = (g B : ℝ) ^ r) :
  ∀ (j : ℕ), (B : ℝ) + (j : ℝ) * D ≤ (g (x + (1 : ℕ) + j) : ℝ) := by
  intro j
  induction j with
  | zero =>
    have h_eq : (B : ℝ) + (↑(0 : ℕ) : ℝ) * D = (g (x + (1 : ℕ) + 0) : ℝ) := by
      calc (B : ℝ) + (↑(0 : ℕ) : ℝ) * D = (B : ℝ) := by push_cast; ring
           _ = (g (x + (1 : ℕ)) : ℝ) := by rw [hB]
           _ = (g (x + (1 : ℕ) + 0) : ℝ) := by
             have h : x + 1 = x + 1 + 0 := by omega
             rw [h]
    exact le_of_eq h_eq
  | succ k hk =>
    have eq_lhs : (B : ℝ) + (↑(k + 1) : ℝ) * D = (B : ℝ) + (↑k : ℝ) * D + D := by
      push_cast
      ring
    have h1 : (1 : ℕ) ≤ x + 1 := by omega
    have h2 : x + 1 ≤ x + 1 + k := by omega
    have h_B_le : B ≤ g (x + 1 + k) := by
      have temp : g (x + 1) ≤ g (x + 1 + k) := hg_mono (x + 1) (x + 1 + k) h1 h2
      rw [← hB] at temp
      exact temp
    have h1_le_B : (1 : ℕ) ≤ B := by
      have temp : (1 : ℕ) ≤ g (x + 1) := hg_gn_pos (x + 1) h1
      rw [← hB] at temp
      exact temp
    have hgB_le : g B ≤ g (g (x + 1 + k)) := hg_mono B (g (x + 1 + k)) h1_le_B h_B_le
    have h_gB_ge_0 : (0 : ℝ) ≤ (g B : ℝ) := Nat.cast_nonneg (g B)
    have h_g_le_cast : (g B : ℝ) ≤ (g (g (x + 1 + k)) : ℝ) := Nat.cast_le.mpr hgB_le
    have h_rpow : (g B : ℝ) ^ r ≤ (g (g (x + 1 + k)) : ℝ) ^ r :=
      Real.rpow_le_rpow h_gB_ge_0 h_g_le_cast (le_of_lt hr_pos)
    have h_pos : (0 : ℕ) < x + 1 + k := by omega
    have h_gap_apply : (g (g (x + 1 + k)) : ℝ) ^ r ≤ (g (x + 1 + k + 1) : ℝ) - (g (x + 1 + k) : ℝ) :=
      hg_gap (x + 1 + k) h_pos
    have hD_le : D ≤ (g (x + 1 + k + 1) : ℝ) - (g (x + 1 + k) : ℝ) := by
      have temp : (g B : ℝ) ^ r ≤ (g (x + 1 + k + 1) : ℝ) - (g (x + 1 + k) : ℝ) := by linarith [h_rpow, h_gap_apply]
      rw [← hD] at temp
      exact temp
    have h_step20 : (g (x + 1 + k) : ℝ) + D ≤ (g (x + 1 + k + 1) : ℝ) := by linarith [hD_le]
    have h_step21 : (B : ℝ) + (↑k : ℝ) * D + D ≤ (g (x + 1 + k + 1) : ℝ) := by linarith [hk, h_step20]
    have eq_rhs : (g (x + 1 + k + 1) : ℝ) = (g (x + 1 + (k + 1)) : ℝ) := by
      have h : x + 1 + k + 1 = x + 1 + (k + 1) := by omega
      rw [h]
    rw [eq_lhs]
    rw [← eq_rhs]
    exact h_step21

lemma putnam_2025_b6_6 (K : ℝ) (x y : ℕ)
  (hy_ge : (x : ℝ) ^ K ≤ (y : ℝ))
  (h1 : (x : ℝ) ^ (2 : ℝ) ≤ (x : ℝ) ^ K)
  (h2_eq : (x : ℝ) ^ (2 : ℝ) = (x : ℝ) * (x : ℝ))
  (h3 : (x : ℝ) + (2 : ℝ) ≤ (x : ℝ) * (x : ℝ)) :
  (x : ℝ) + (2 : ℝ) ≤ (y : ℝ) := by
  calc
    (x : ℝ) + (2 : ℝ) ≤ (x : ℝ) * (x : ℝ) := h3
    _ = (x : ℝ) ^ (2 : ℝ) := h2_eq.symm
    _ ≤ (x : ℝ) ^ K := h1
    _ ≤ (y : ℝ) := hy_ge

lemma putnam_2025_b6_1 (r : ℝ) (g : ℕ → ℕ) (k : ℝ) (M : ℕ) (j : ℕ)
  (ih : (g M : ℝ) + (j : ℝ) * (M : ℝ) ^ (r * k ^ (2 : ℕ)) ≤ (g (M + j) : ℝ))
  (H_gap : (M : ℝ) ^ (r * k ^ (2 : ℕ)) ≤ (g (M + j + (1 : ℕ)) : ℝ) - (g (M + j) : ℝ)) :
  (g M : ℝ) + ((j + (1 : ℕ)) : ℝ) * (M : ℝ) ^ (r * k ^ (2 : ℕ)) ≤ (g (M + (j + (1 : ℕ))) : ℝ) := by
  have h1 : M + (j + (1 : ℕ)) = M + j + (1 : ℕ) := by
    omega
  rw [h1]
  have h2 : ((j + (1 : ℕ)) : ℝ) = (j : ℝ) + (1 : ℝ) := by
    push_cast
    ring
  rw [h2]
  have h3 : ((j : ℝ) + (1 : ℝ)) * (M : ℝ) ^ (r * k ^ (2 : ℕ)) =
            (j : ℝ) * (M : ℝ) ^ (r * k ^ (2 : ℕ)) + (M : ℝ) ^ (r * k ^ (2 : ℕ)) := by
    ring
  rw [h3]
  linarith

lemma putnam_2025_b6_5
  (r : ℝ)
  (hr_gt : (1 / 4 : ℝ) < r)
  (hr_pos : (0 : ℝ) < r)
  (δ : ℝ)
  (h_δ : δ = (1 : ℝ) - (1 : ℝ) / ((4 : ℝ) * r))
  (hδ_pos : (0 : ℝ) < δ)
  (m_arch : ℕ)
  (K : ℝ)
  (h_K : K = (1 : ℝ) + (m_arch : ℝ) * (δ / (2 : ℝ)))
  (h3 : ((1 : ℝ) / r ^ (2 : ℕ) - (1 : ℝ)) / (δ / (2 : ℝ)) ≤ (m_arch : ℝ))
  (h4 : (0 : ℝ) < δ / (2 : ℝ)) :
  (1 : ℝ) + ((1 : ℝ) / r ^ (2 : ℕ) - (1 : ℝ)) / (δ / (2 : ℝ)) * (δ / (2 : ℝ)) ≤ K := by
  rw [h_K]
  have h5 : (0 : ℝ) ≤ δ / (2 : ℝ) := le_of_lt h4
  have h6 := mul_le_mul_of_nonneg_right h3 h5
  linarith

lemma putnam_2025_b6_4 (δ : ℝ) (m_arch : ℕ) (K : ℝ)
  (hK : K = (1 : ℝ) + (m_arch : ℝ) * (δ / (2 : ℝ)))
  (h3 : ((2 : ℝ) - (1 : ℝ)) / (δ / (2 : ℝ)) ≤ (m_arch : ℝ))
  (h4 : (0 : ℝ) < δ / (2 : ℝ)) :
  (2 : ℝ) ≤ K :=
by
  have eq1 : (2 : ℝ) - (1 : ℝ) = (1 : ℝ) := by norm_num
  rw [eq1] at h3
  rw [div_le_iff₀ h4] at h3
  linarith

lemma putnam_2025_b6_3 (r c : ℝ) (hr_pos : (0 : ℝ) < r) :
  (0 : ℝ) ≤ r * (c - (1 : ℝ) / ((2 : ℝ) * r)) * (c - (1 : ℝ) / ((2 : ℝ) * r)) := by
  let x := c - (1 : ℝ) / ((2 : ℝ) * r)
  have hr : (0 : ℝ) ≤ r := le_of_lt hr_pos
  have hx : (0 : ℝ) ≤ x * x := mul_self_nonneg x
  have h_mul : (0 : ℝ) ≤ r * (x * x) := mul_nonneg hr hx
  rw [← mul_assoc] at h_mul
  exact h_mul

lemma putnam_2025_b6_2 (r δ : ℝ) (h_δ : δ = (1 : ℝ) - (1 : ℝ) / ((4 : ℝ) * r))
  (hδ_pos : (0 : ℝ) < δ) (m : ℕ) (c : ℝ)
  (hc : c = (1 : ℝ) + (m : ℝ) * (δ / (2 : ℝ))) :
  (1 : ℝ) ≤ c := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hδ_nonneg : (0 : ℝ) ≤ δ := le_of_lt hδ_pos
  have h2_pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  have h_div : (0 : ℝ) ≤ δ / (2 : ℝ) := div_nonneg hδ_nonneg (le_of_lt h2_pos)
  have h_mul : (0 : ℝ) ≤ (m : ℝ) * (δ / (2 : ℝ)) := mul_nonneg hm h_div
  have h_add : (1 : ℝ) + (0 : ℝ) ≤ (1 : ℝ) + (m : ℝ) * (δ / (2 : ℝ)) := by linarith [h_mul]
  have h_add_simp : (1 : ℝ) ≤ (1 : ℝ) + (m : ℝ) * (δ / (2 : ℝ)) := by
    calc
      (1 : ℝ) = (1 : ℝ) + (0 : ℝ) := by ring
      _ ≤ (1 : ℝ) + (m : ℝ) * (δ / (2 : ℝ)) := h_add
  have hc_symm : (1 : ℝ) + (m : ℝ) * (δ / (2 : ℝ)) = c := hc.symm
  have h_final : (1 : ℝ) ≤ c := by
    calc
      (1 : ℝ) ≤ (1 : ℝ) + (m : ℝ) * (δ / (2 : ℝ)) := h_add_simp
      _ = c := hc_symm
  exact h_final

lemma putnam_2025_b6_0 (r : ℝ) (g : ℕ → ℕ)
  (hg_pos : ∀ (n : ℕ), (0 : ℕ) < n → (0 : ℕ) < g n)
  (hg_gap : ∀ (n : ℕ), (0 : ℕ) < n → (g (g n) : ℝ) ^ r ≤ (g (n + (1 : ℕ)) : ℝ) - (g n : ℝ))
  (h_contra : (1 / 4 : ℝ) < r)
  (hr_gt : (1 / 4 : ℝ) < r)
  (hr_pos : (0 : ℝ) < r)
  (hg_gn_pos : ∀ (n : ℕ), (1 : ℕ) ≤ n → (1 : ℕ) ≤ g n) :
  ∀ (n : ℕ), (1 : ℕ) ≤ n → g n < g (n + (1 : ℕ)) :=
by
  intro n hn
  have hn0 : (0 : ℕ) < n := hn
  have hgn : (1 : ℕ) ≤ g n := hg_gn_pos n hn
  have hggn : (1 : ℕ) ≤ g (g n) := hg_gn_pos (g n) hgn
  have hggnR : (1 : ℝ) ≤ (g (g n) : ℝ) := by exact_mod_cast hggn
  have hr_le : (0 : ℝ) ≤ r := le_of_lt hr_pos
  have h4 : (1 : ℝ) ≤ (g (g n) : ℝ) ^ r := by
    have h_eq : (1 : ℝ) = (1 : ℝ) ^ r := (Real.one_rpow r).symm
    rw [h_eq]
    exact Real.rpow_le_rpow zero_le_one hggnR hr_le
  have h_gap : (g (g n) : ℝ) ^ r ≤ (g (n + (1 : ℕ)) : ℝ) - (g n : ℝ) := hg_gap n hn0
  have h5 : (1 : ℝ) ≤ (g (n + (1 : ℕ)) : ℝ) - (g n : ℝ) := le_trans h4 h_gap
  have h6 : (g n : ℝ) + (1 : ℝ) ≤ (g (n + (1 : ℕ)) : ℝ) := by linarith
  have h7 : (((g n + (1 : ℕ)) : ℕ) : ℝ) ≤ (g (n + (1 : ℕ)) : ℝ) := by
    push_cast
    exact h6
  have h8 : g n + (1 : ℕ) ≤ g (n + (1 : ℕ)) := by exact_mod_cast h7
  exact h8

theorem putnam_2025_b6 :
    IsGreatest
      {r : ℝ | ∃ g : ℕ → ℕ, (∀ n : ℕ, 0 < n → 0 < g n) ∧
        ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ)} (1 / 4 : ℝ) := by
  constructor
  .
    simp only [Set.mem_setOf_eq]
    use fun n ↦ n * n
    constructor
    .
      intro n hn
      exact Nat.mul_pos hn hn
    .
      intro n hn
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have h_sq : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) * (n : ℝ) := by
        have e_two : (2 : ℝ) = 1 + 1 := by norm_num
        calc (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (1 + 1 : ℝ) := by rw [e_two]
          _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 : ℝ) := Real.rpow_add hn_pos 1 1
          _ = (n : ℝ) * (n : ℝ) := by rw [Real.rpow_one]
      have eq1 : (((n * n) * (n * n) : ℕ) : ℝ) = (n : ℝ) ^ (4 : ℝ) := by
        calc (((n * n) * (n * n) : ℕ) : ℝ) = ((n : ℝ) * (n : ℝ)) * ((n : ℝ) * (n : ℝ)) := by push_cast; ring
          _ = ((n : ℝ) ^ (2 : ℝ)) * ((n : ℝ) ^ (2 : ℝ)) := by rw [← h_sq]
          _ = (n : ℝ) ^ (2 + 2 : ℝ) := (Real.rpow_add hn_pos 2 2).symm
          _ = (n : ℝ) ^ (4 : ℝ) := by congr 1; norm_num
      have eq2 : ((((n * n) * (n * n)) : ℕ) : ℝ) ^ (1 / 4 : ℝ) = n := by
        calc ((((n * n) * (n * n)) : ℕ) : ℝ) ^ (1 / 4 : ℝ) = ((n : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by rw [eq1]
          _ = (n : ℝ) ^ ((4 : ℝ) * (1 / 4 : ℝ)) := (Real.rpow_mul hn_pos.le (4 : ℝ) (1 / 4 : ℝ)).symm
          _ = (n : ℝ) ^ (1 : ℝ) := by congr 1; norm_num
          _ = (n : ℝ) := Real.rpow_one _
      have eq3 : (((n + 1) * (n + 1) : ℕ) : ℝ) - (((n * n) : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by
        push_cast
        ring
      rw [eq2, eq3]
      linarith
  .
    rintro r ⟨g, hg_pos, hg_gap⟩
    by_contra h_contra
    push_neg at h_contra
    have hr_gt : 1 / 4 < r := h_contra
    have hr_pos : 0 < r := by linarith
    have hg_gn_pos : ∀ n, 1 ≤ n → 1 ≤ g n := by
      intro n hn
      exact hg_pos n (by omega)
    have hg_strict_mono : ∀ n, 1 ≤ n → g n < g (n + 1) := by
      exact fun (n : ℕ) (a : (1 : ℕ) ≤ n) ↦
        putnam_2025_b6_0 r g hg_pos hg_gap h_contra h_contra hr_pos hg_pos n a
    have hg_mono : ∀ n m, 1 ≤ n → n ≤ m → g n ≤ g m := by
      intro n m hn hnm
      induction' m, hnm using Nat.le_induction with k hk ih
      .
        rfl
      .
        exact ih.trans (hg_strict_mono k (by omega)).le
    have hg_ge_n : ∀ n, 1 ≤ n → n ≤ g n := by
      intro n
      induction' n with n ih
      .
        intro h; omega
      .
        intro hn
        if hn1 : n = 0 then
          subst hn1
          exact hg_gn_pos 1 hn
        else
          have hn_ge_1 : 1 ≤ n := by omega
          have ih_n := ih hn_ge_1
          have step := hg_strict_mono n hn_ge_1
          omega
    let P := fun (k : ℝ) ↦ ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ n, N0 ≤ n → (n : ℝ) ^ k ≤ (g n : ℝ)
    have P_1 : P 1 := by
      use 1, le_rfl
      intro n hn
      have step1 : (n : ℝ) ≤ (g n : ℝ) := by exact_mod_cast hg_ge_n n hn
      rw [Real.rpow_one]
      exact step1
    have lemma_P_step : ∀ k, 1 ≤ k → P k → ∀ k', k' < r * k^2 + 1 → P k' := by
      intro k hk ⟨N0, hN0_ge, hN0⟩ k' hk'
      let K := r * k^2 + 1
      have hp_pos : 0 < K - k' := sub_pos.mpr hk'
      have h_ex_N2 : ∃ N2 : ℕ, (((3 : ℝ) ^ K) ^ (1 / (K - k'))) ≤ (N2 : ℝ) := exists_nat_ge _
      rcases h_ex_N2 with ⟨N2, hN2⟩
      have h_ex_N1 : ∃ N1_sub : ℕ, ((N0 : ℝ) ^ (1 / k)) ≤ (N1_sub : ℝ) := exists_nat_ge _
      rcases h_ex_N1 with ⟨N1_sub, hN1_sub⟩
      let N1 := max (max N0 N1_sub) 1
      have h1_N1 : 1 ≤ N1 := le_max_right _ _
      have hN0_N1 : N0 ≤ N1 := (le_max_left _ _).trans (le_max_left _ _)
      have hN1sub_N1 : N1_sub ≤ N1 := (le_max_right _ _).trans (le_max_left _ _)
      have h_use_ge : 1 ≤ max (2 * N1) (max N2 6) := by omega
      use max (2 * N1) (max N2 6), h_use_ge
      intro N hN
      let M := N / 2
      let d := N - M
      have hM_ge_N1 : N1 ≤ M := by
        have h_bound : 2 * N1 ≤ max (2 * N1) (max N2 6) := le_max_left _ _
        omega
      have hM : (N : ℝ) / 3 ≤ (M : ℝ) := by
        have h6 : 6 ≤ max (2 * N1) (max N2 6) := (le_max_right _ _).trans (le_max_right _ _)
        have hN_ge_6 : 6 ≤ N := le_trans h6 hN
        have h_bound : N ≤ 3 * M := by omega
        calc (N : ℝ) / 3 ≤ ((3 * M : ℕ) : ℝ) / 3 := by exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h_bound) (by norm_num)
          _ = (M : ℝ) := by push_cast; ring
      have hd : (N : ℝ) / 3 ≤ (d : ℝ) := by
        have hd_bound : N ≤ 2 * d := by omega
        calc (N : ℝ) / 3 ≤ ((2 * d : ℕ) : ℝ) / 3 := by exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hd_bound) (by norm_num)
          _ = (d : ℝ) * (2 / 3) := by push_cast; ring
          _ ≤ (d : ℝ) := by
            have hd_pos : 0 ≤ (d : ℝ) := by positivity
            linarith
      have H_sum : ∀ j : ℕ, (g M : ℝ) + (j : ℝ) * (M : ℝ) ^ (r * k^2) ≤ (g (M + j) : ℝ) := by
        intro j
        induction' j with j ih
        .
          simp
        .
          have H_gap : (M : ℝ) ^ (r * k^2) ≤ (g (M + j + 1) : ℝ) - g (M + j) := by
            have H_mj1 : 1 ≤ M + j := by omega
            have H_mj_N0 : N0 ≤ M + j := by omega
            have H_mj_g : ((M + j : ℕ) : ℝ) ^ k ≤ (g (M + j) : ℝ) := hN0 (M + j) H_mj_N0
            have H_chain : (N0 : ℝ) ^ (1 / k) ≤ (N1 : ℝ) := by
              have h1 : (N1_sub : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast hN1sub_N1
              linarith [hN1_sub, h1]
            have hN0_pos : 0 < (N0 : ℝ) := by exact_mod_cast (by omega : 0 < N0)
            have hk_pos : 0 < k := by linarith
            have H_N1_k : ((N0 : ℝ) ^ (1 / k)) ^ k ≤ (N1 : ℝ) ^ k :=
              Real.rpow_le_rpow (by positivity) H_chain hk_pos.le
            have eq_N0 : ((N0 : ℝ) ^ (1 / k)) ^ k = (N0 : ℝ) ^ (1 / k * k) := (Real.rpow_mul hN0_pos.le (1 / k) k).symm
            rw [eq_N0] at H_N1_k
            have H_mul : 1 / k * k = 1 := div_mul_cancel₀ 1 (ne_of_gt hk_pos)
            rw [H_mul, Real.rpow_one] at H_N1_k
            have H_base : (N1 : ℝ) ≤ ((M + j : ℕ) : ℝ) := by exact_mod_cast (by omega : N1 ≤ M + j)
            have h_nonneg_N1 : 0 ≤ (N1 : ℝ) := by positivity
            have H_pow : (N1 : ℝ) ^ k ≤ ((M + j : ℕ) : ℝ) ^ k := Real.rpow_le_rpow h_nonneg_N1 H_base hk_pos.le
            have h_chain2 : (N0 : ℝ) ≤ (g (M + j) : ℝ) := by linarith [H_mj_g, H_pow, H_N1_k]
            have H_mj_g_N0 : N0 ≤ g (M + j) := by exact_mod_cast h_chain2
            have H_g_g : ((g (M + j)) : ℝ) ^ k ≤ (g (g (M + j)) : ℝ) := hN0 _ H_mj_g_N0
            have H_g_g_pow_eq : (((M + j : ℕ) : ℝ) ^ k) ^ k = ((M + j : ℕ) : ℝ) ^ (k * k) :=
              (Real.rpow_mul (by positivity : 0 ≤ ((M + j : ℕ) : ℝ)) k k).symm
            have H_g_g_pow : ((M + j : ℕ) : ℝ) ^ (k * k) ≤ (g (M + j) : ℝ) ^ k := by
              have h_base2 : (((M + j : ℕ) : ℝ) ^ k) ^ k ≤ (g (M + j) : ℝ) ^ k :=
                Real.rpow_le_rpow (by positivity) H_mj_g hk_pos.le
              linarith [h_base2, H_g_g_pow_eq]
            have H_gap_base : (g (g (M + j)) : ℝ) ^ r ≤ (g (M + j + 1) : ℝ) - g (M + j) := hg_gap _ (by omega)
            have h_m_le : (M : ℝ) ≤ ((M + j : ℕ) : ℝ) := by exact_mod_cast (by omega)
            have h_exp_nonneg : 0 ≤ k * k * r := mul_nonneg (mul_nonneg hk_pos.le hk_pos.le) hr_pos.le
            have hM_nonneg : 0 ≤ (M : ℝ) := by positivity
            have H_M_le : (M : ℝ) ^ (k * k * r) ≤ ((M + j : ℕ) : ℝ) ^ (k * k * r) := Real.rpow_le_rpow hM_nonneg h_m_le h_exp_nonneg
            have H_rpow : (((M + j : ℕ) : ℝ) ^ (k * k)) ^ r ≤ (g (g (M + j)) : ℝ) ^ r := by
              have H_base3 : ((M + j : ℕ) : ℝ) ^ (k * k) ≤ (g (g (M + j)) : ℝ) := by linarith [H_g_g, H_g_g_pow]
              have hMj2_nonneg : 0 ≤ ((M + j : ℕ) : ℝ) ^ (k * k) := by positivity
              exact Real.rpow_le_rpow hMj2_nonneg H_base3 hr_pos.le
            have h_nonneg_Mj : 0 ≤ ((M + j : ℕ) : ℝ) := by positivity
            have H_rpow_eq : (((M + j : ℕ) : ℝ) ^ (k * k)) ^ r = ((M + j : ℕ) : ℝ) ^ (k * k * r) :=
              (Real.rpow_mul h_nonneg_Mj (k * k) r).symm
            have H_exp_eq : (M : ℝ) ^ (r * k^2) = (M : ℝ) ^ (k * k * r) := by
              have eq_exp : r * k^2 = k * k * r := by ring
              rw [eq_exp]
            linarith [H_gap_base, H_rpow, H_rpow_eq, H_M_le, H_exp_eq]
          rw [Nat.cast_add]
          exact putnam_2025_b6_1 r g k M j ih H_gap
      have H_gN : (N : ℝ) ^ k' ≤ (g N : ℝ) := by
        have H_N_eq : M + d = N := by omega
        have H_val := H_sum d
        have H_val2 : (g M : ℝ) + (d : ℝ) * (M : ℝ) ^ (r * k^2) ≤ (g N : ℝ) := by
          have h_cast : (M + d : ℕ) = N := by omega
          rw [← h_cast]
          exact H_val
        have H_bound1 : (N / 3 : ℝ) * (N / 3 : ℝ) ^ (r * k^2) ≤ (g N : ℝ) := by
          have hN3_nonneg : 0 ≤ (N / 3 : ℝ) := by positivity
          have H_M_pow : (N / 3 : ℝ) ^ (r * k^2) ≤ (M : ℝ) ^ (r * k^2) :=
            Real.rpow_le_rpow hN3_nonneg hM (by positivity)
          have hd_mul : (N / 3 : ℝ) * (N / 3 : ℝ) ^ (r * k^2) ≤ (d : ℝ) * (M : ℝ) ^ (r * k^2) := by
            have h_pow_pos : 0 ≤ (N / 3 : ℝ) ^ (r * k^2) := by positivity
            have h_d_nonneg : 0 ≤ (d : ℝ) := by positivity
            exact mul_le_mul hd H_M_pow h_pow_pos h_d_nonneg
          have h_gM_pos : 0 ≤ (g M : ℝ) := by positivity
          linarith [H_val2, hd_mul, h_gM_pos]
        have H_rpow_add : (N / 3 : ℝ) * (N / 3 : ℝ) ^ (r * k^2) = (N / 3 : ℝ) ^ K := by
          calc (N / 3 : ℝ) * (N / 3 : ℝ) ^ (r * k^2)
            _ = (N / 3 : ℝ) ^ (1 : ℝ) * (N / 3 : ℝ) ^ (r * k^2) := by rw [Real.rpow_one]
            _ = (N / 3 : ℝ) ^ (1 + r * k^2) := by
              have hN3_pos : 0 < (N / 3 : ℝ) := by
                have h_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
                linarith
              have eq_add := (Real.rpow_add hN3_pos 1 (r * k^2)).symm
              rw [eq_add]
            _ = (N / 3 : ℝ) ^ K := by
              have eq_K : 1 + r * k^2 = K := by ring
              rw [eq_K]
        rw [H_rpow_add] at H_bound1
        have H_N2_val : (((3 : ℝ) ^ K) ^ (1 / (K - k'))) ≤ (N : ℝ) := by
          have H_N2_le : N2 ≤ N := by
            have h1 : max N2 6 ≤ max (2 * N1) (max N2 6) := le_max_right _ _
            have h2 : N2 ≤ max N2 6 := le_max_left _ _
            exact h2.trans (h1.trans hN)
          have h1 : (N2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast H_N2_le
          linarith [hN2]
        have H_N2_pow : (((3 : ℝ) ^ K) ^ (1 / (K - k'))) ^ (K - k') ≤ (N : ℝ) ^ (K - k') :=
          Real.rpow_le_rpow (by positivity) H_N2_val hp_pos.le
        have eq_3k := (Real.rpow_mul (by positivity : 0 ≤ (3 : ℝ) ^ K) (1 / (K - k')) (K - k')).symm
        rw [eq_3k] at H_N2_pow
        have H_mul_cancel : 1 / (K - k') * (K - k') = 1 := div_mul_cancel₀ 1 (ne_of_gt hp_pos)
        rw [H_mul_cancel, Real.rpow_one] at H_N2_pow
        have H_div_pow : (N / 3 : ℝ) ^ K = (N : ℝ) ^ K / (3 : ℝ) ^ K := by
          have hN_nonneg : 0 ≤ (N : ℝ) := by exact_mod_cast (by omega)
          have h3_nonneg : 0 ≤ (3 : ℝ) := by positivity
          exact Real.div_rpow hN_nonneg h3_nonneg K
        rw [H_div_pow] at H_bound1
        calc (N : ℝ) ^ k'
          _ = (N : ℝ) ^ k' * 1 := by ring
          _ = (N : ℝ) ^ k' * ((3 : ℝ) ^ K / (3 : ℝ) ^ K) := by
            have h_3_K_pos : 0 < (3 : ℝ) ^ K := by positivity
            rw [div_self (ne_of_gt h_3_K_pos)]
          _ ≤ (N : ℝ) ^ k' * ((N : ℝ) ^ (K - k') / (3 : ℝ) ^ K) := by
            have h_frac : (3 : ℝ) ^ K / (3 : ℝ) ^ K ≤ (N : ℝ) ^ (K - k') / (3 : ℝ) ^ K := div_le_div_of_nonneg_right H_N2_pow (by positivity)
            have h_k'_pos : 0 ≤ (N : ℝ) ^ k' := by positivity
            exact mul_le_mul_of_nonneg_left h_frac h_k'_pos
          _ = (N : ℝ) ^ k' * (N : ℝ) ^ (K - k') / (3 : ℝ) ^ K := by ring
          _ = (N : ℝ) ^ (k' + (K - k')) / (3 : ℝ) ^ K := by
            have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
            have eq_add := (Real.rpow_add hN_pos k' (K - k')).symm
            rw [eq_add]
          _ = (N : ℝ) ^ K / (3 : ℝ) ^ K := by
            have eq_exp : k' + (K - k') = K := by ring
            rw [eq_exp]
          _ ≤ (g N : ℝ) := H_bound1
      exact H_gN
    let δ := 1 - 1 / (4 * r)
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      have h1 : 1 < 4 * r := by linarith
      have h2 : 1 / (4 * r) < 1 := (div_lt_one (by linarith)).mpr h1
      linarith
    have h_f : ∀ k, r * (k - 1 / (2 * r)) * (k - 1 / (2 * r)) + (1 - 1 / (4 * r)) + k = r * k^2 + 1 := by
      intro k
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      calc r * (k - 1 / (2 * r)) * (k - 1 / (2 * r)) + (1 - 1 / (4 * r)) + k
        _ = r * (k^2 - k / r + 1 / (4 * r^2)) + 1 - 1 / (4 * r) + k := by ring
        _ = r * k^2 - r * (k / r) + r * (1 / (4 * r^2)) + 1 - 1 / (4 * r) + k := by ring
        _ = r * k^2 - k + 1 / (4 * r) + 1 - 1 / (4 * r) + k := by
          have e1 : r * (k / r) = k := mul_div_cancel₀ k hr_ne
          have e2 : r * (1 / (4 * r^2)) = 1 / (4 * r) := by
            calc r * (1 / (4 * r^2)) = r / (4 * r * r) := by ring
              _ = (r * 1) / (r * (4 * r)) := by ring
              _ = 1 / (4 * r) := by rw [mul_div_mul_left 1 (4 * r) hr_ne]
          rw [e1, e2]
        _ = r * k^2 + 1 := by ring
    have P_km : ∀ m : ℕ, P (1 + m * (δ / 2)) := by
      intro m
      induction' m with m ih
      .
        simp only [Nat.zero_eq, CharP.cast_eq_zero, zero_mul, add_zero]
        exact P_1
      .
        set c : ℝ := 1 + (m : ℝ) * (δ / 2) with hc
        have hk : 1 ≤ c := by exact putnam_2025_b6_2 r ((1 : ℝ) - (1 : ℝ) / ((4 : ℝ) * r)) rfl hδ_pos m c hc
        have H_next : 1 + ((m + 1 : ℕ) : ℝ) * (δ / 2) < r * c^2 + 1 := by
          have h_sq : 0 ≤ r * (c - 1 / (2 * r)) * (c - 1 / (2 * r)) := by exact putnam_2025_b6_3 r c hr_pos
          calc 1 + ((m + 1 : ℕ) : ℝ) * (δ / 2)
            _ = c + δ / 2 := by rw [hc]; push_cast; ring
            _ < c + δ := by linarith
            _ ≤ r * (c - 1 / (2 * r)) * (c - 1 / (2 * r)) + δ + c := by linarith
            _ = r * c^2 + 1 := by
               dsimp [δ]
               exact h_f c
        exact lemma_P_step c hk ih _ H_next
    have h_ex_m : ∃ m : ℕ, max ((2 - 1) / (δ / 2)) ((1 / r^2 - 1) / (δ / 2)) ≤ (m : ℝ) := exists_nat_ge _
    rcases h_ex_m with ⟨m_arch, hm_arch⟩
    let K := 1 + (m_arch : ℝ) * (δ / 2)
    have hK_P : P K := P_km m_arch
    rcases hK_P with ⟨NK, hNK_ge, hNK⟩
    have hK_ge_2 : 2 ≤ K := by
      have h2 : (2 - 1) / (δ / 2) ≤ max ((2 - 1) / (δ / 2)) ((1 / r^2 - 1) / (δ / 2)) := le_max_left _ _
      have h3 : (2 - 1) / (δ / 2) ≤ (m_arch : ℝ) := le_trans h2 hm_arch
      have h4 : 0 < δ / 2 := by linarith
      exact putnam_2025_b6_4 δ m_arch K rfl h3 h4
    have hK_r2 : 1 ≤ K * r^2 := by
      have h2 : (1 / r^2 - 1) / (δ / 2) ≤ max ((2 - 1) / (δ / 2)) ((1 / r^2 - 1) / (δ / 2)) := le_max_right _ _
      have h3 : (1 / r^2 - 1) / (δ / 2) ≤ (m_arch : ℝ) := le_trans h2 hm_arch
      have h4 : 0 < δ / 2 := by linarith
      have hp1 : 1 + ((1 / r^2 - 1) / (δ / 2)) * (δ / 2) ≤ K := by
        exact
          putnam_2025_b6_5 r h_contra hr_pos δ rfl hδ_pos m_arch K rfl h3 h4
      have hp2 : 1 + ((1 / r^2 - 1) / (δ / 2)) * (δ / 2) = 1 / r^2 := by
        rw [div_mul_cancel₀ _ (ne_of_gt h4)]
        ring
      have hp3 : 1 / r^2 ≤ K := by linarith [hp1, hp2]
      have hr2_pos : 0 < r^2 := by positivity
      calc 1 = (1 / r^2) * r^2 := by rw [div_mul_cancel₀ 1 (ne_of_gt hr2_pos)]
        _ ≤ K * r^2 := mul_le_mul_of_nonneg_right hp3 hr2_pos.le
    let x := max NK 2
    have hx_ge_NK : NK ≤ x := le_max_left _ _
    have hx_ge_2 : 2 ≤ x := le_max_right _ _
    have hx_ge_1 : 1 ≤ x := by omega
    let y := g x
    let B := g (x + 1)
    let C := g y
    let D := (g B : ℝ) ^ r
    have hy_ge : (x : ℝ) ^ K ≤ (y : ℝ) := hNK x hx_ge_NK
    have hy_val : x + 2 ≤ y := by
      have hx_pos_le : 1 ≤ (x : ℝ) := by exact_mod_cast hx_ge_1
      have hx_pos : 0 < (x : ℝ) := by linarith
      have h1 : (x : ℝ) ^ (2 : ℝ) ≤ (x : ℝ) ^ K := Real.rpow_le_rpow_of_exponent_le hx_pos_le hK_ge_2
      have h2_eq : (x : ℝ) ^ (2 : ℝ) = (x : ℝ) * (x : ℝ) := by
        have e_two : (2 : ℝ) = 1 + 1 := by norm_num
        calc (x : ℝ) ^ (2 : ℝ) = (x : ℝ) ^ (1 + 1 : ℝ) := by rw [e_two]
          _ = (x : ℝ) ^ (1 : ℝ) * (x : ℝ) ^ (1 : ℝ) := Real.rpow_add hx_pos 1 1
          _ = (x : ℝ) * (x : ℝ) := by rw [Real.rpow_one]
      have step1 : 2 * (x : ℝ) ≤ (x : ℝ) * (x : ℝ) := by
        have hx2 : 2 ≤ (x : ℝ) := by exact_mod_cast hx_ge_2
        exact mul_le_mul_of_nonneg_right hx2 hx_pos.le
      have h3 : (x : ℝ) + 2 ≤ (x : ℝ) * (x : ℝ) := by
        calc (x : ℝ) + 2 ≤ (x : ℝ) + (x : ℝ) := by linarith [show 2 ≤ (x : ℝ) by exact_mod_cast hx_ge_2]
          _ = 2 * (x : ℝ) := by ring
          _ ≤ (x : ℝ) * (x : ℝ) := step1
      have h4 : (x + 2 : ℝ) ≤ (y : ℝ) := by
        exact
          putnam_2025_b6_6 K x y (hNK x hx_ge_NK) h1 h2_eq h3
      exact_mod_cast h4
    let d := y - (x + 1)
    have hd_ge_1 : 1 ≤ d := by omega
    have hy_eq : y = x + 1 + d := by omega
    have H_sum_C : (B : ℝ) + (d : ℝ) * D ≤ (C : ℝ) := by
      have H_ind : ∀ j : ℕ, (B : ℝ) + (j : ℝ) * D ≤ (g (x + 1 + j) : ℝ) := by
        exact
          fun (j : ℕ) ↦ putnam_2025_b6_7 r g hg_pos hg_gap hr_pos hg_pos hg_strict_mono hg_mono hg_ge_n x hx_ge_2
            hx_ge_1 B rfl D rfl j
      have H_val := H_ind d
      have eqC : C = g (x + 1 + d) := by
        dsimp [C]
        rw [hy_eq]
      rw [eqC]
      exact H_val
    have H_D_pos : 1 ≤ D := by
      have H_B_ge_1 : 1 ≤ B := hg_gn_pos _ (by omega)
      have H_gB_ge_1 : 1 ≤ g B := hg_gn_pos _ H_B_ge_1
      have H_rpow : (1 : ℝ) ^ r ≤ D := Real.rpow_le_rpow zero_le_one (by exact_mod_cast H_gB_ge_1) hr_pos.le
      rwa [Real.one_rpow] at H_rpow
    have H_C_gt_D : D < (C : ℝ) := by
      calc D < 1 + D := by linarith
        _ = 1 + 1 * D := by ring
        _ ≤ (B : ℝ) + (d : ℝ) * D := by
          have H_B_ge_1 : 1 ≤ (B : ℝ) := by exact_mod_cast (hg_gn_pos _ (by omega))
          have H_d_ge_1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd_ge_1
          nlinarith [H_B_ge_1, H_d_ge_1, H_D_pos]
        _ ≤ (C : ℝ) := H_sum_C
    have H_B_C : (C : ℝ) ^ r < (B : ℝ) := by
      have H_gap : (g (g x) : ℝ) ^ r ≤ (B : ℝ) - (g x : ℝ) := hg_gap x hx_ge_1
      have eq_C : C = g (g x) := rfl
      have H_gap_rewrite : (C : ℝ) ^ r ≤ (B : ℝ) - (y : ℝ) := by
        dsimp [y]
        rw [← eq_C] at H_gap
        exact H_gap
      have H_y_ge_1 : 1 ≤ (y : ℝ) := by exact_mod_cast (hg_gn_pos x hx_ge_1)
      calc (C : ℝ) ^ r < 1 + (C : ℝ) ^ r := by linarith
        _ ≤ (y : ℝ) + (C : ℝ) ^ r := by linarith [H_y_ge_1]
        _ ≤ (B : ℝ) := by linarith [H_gap_rewrite]
    have H_B_gt_D_r : D ^ r < (B : ℝ) := by
      have hD_nonneg : 0 ≤ D := by linarith [H_D_pos]
      have H_C_r_gt_D_r : D ^ r < (C : ℝ) ^ r := Real.rpow_lt_rpow hD_nonneg H_C_gt_D hr_pos
      linarith
    have H_D_r_val : D ^ r = (g B : ℝ) ^ (r * r) := by
      dsimp [D]
      have hgB_nonneg : 0 ≤ (g B : ℝ) := by positivity
      exact (Real.rpow_mul hgB_nonneg r r).symm
    have H_Z_final : (B : ℝ) ^ (K * (r * r)) < (B : ℝ) := by
      have H_B_ge_NK : NK ≤ B := by
        have H_B_ge_x1 : x + 1 ≤ B := hg_ge_n (x + 1) (by omega)
        omega
      have H_gB_ge : (B : ℝ) ^ K ≤ (g B : ℝ) := hNK B H_B_ge_NK
      have hr2_nonneg : 0 ≤ r * r := by positivity
      have H_gB_r2 : ((B : ℝ) ^ K) ^ (r * r) ≤ (g B : ℝ) ^ (r * r) := Real.rpow_le_rpow (by positivity) H_gB_ge hr2_nonneg
      have hB_nonneg : 0 ≤ (B : ℝ) := by positivity
      have eq_B : ((B : ℝ) ^ K) ^ (r * r) = (B : ℝ) ^ (K * (r * r)) := (Real.rpow_mul hB_nonneg K (r * r)).symm
      rw [eq_B] at H_gB_r2
      calc (B : ℝ) ^ (K * (r * r)) ≤ (g B : ℝ) ^ (r * r) := H_gB_r2
        _ = D ^ r := H_D_r_val.symm
        _ < (B : ℝ) := H_B_gt_D_r
    have H_Z_le : (B : ℝ) ≤ (B : ℝ) ^ (K * (r * r)) := by
      have H_B_ge_1 : 1 ≤ (B : ℝ) := by exact_mod_cast (hg_gn_pos _ (by omega))
      have H_rpow : (B : ℝ) ^ (1 : ℝ) ≤ (B : ℝ) ^ (K * (r * r)) := by
        exact
          putnam_2025_b6_8 r hr_pos K hK_ge_2 hK_r2 B H_B_ge_1
      rwa [Real.rpow_one] at H_rpow
    linarith [H_Z_final, H_Z_le]

#print axioms putnam_2025_b6
