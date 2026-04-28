import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 0
open Classical Set Real


theorem putnam_2025_a1
  (m n : ℕ → ℕ)
  (hm : ∀ k : ℕ, 0 < m k)
  (hn : ∀ k : ℕ, 0 < n k)
  (h_distinct : m 0 ≠ n 0)
  (h_coprime : ∀ k : ℕ, 0 < k → Nat.Coprime (m k) (n k))
  (h_recurrence : ∀ k : ℕ,
    (m (k + 1) : ℚ) / (n (k + 1) : ℚ) = (2 * (m k : ℚ) + 1) / (2 * (n k : ℚ) + 1)) :
  {k : ℕ | ¬Nat.Coprime (2 * m k + 1) (2 * n k + 1)}.Finite := by
  let g : ℕ → ℕ := fun k => Nat.gcd (2 * m k + 1) (2 * n k + 1)
  let D := Int.natAbs ((n 0 : ℤ) - m 0)
  have hD_pos : D > 0 := by
    have : (n 0 : ℤ) - m 0 ≠ 0 := by
      intro h; have : (n 0 : ℤ) = m 0 := sub_eq_zero.mp h
      exact h_distinct (Nat.cast_injective this).symm
    exact Int.natAbs_pos.mpr this
  have hg_odd : ∀ k, Odd (g k) := fun k => by
    rw [Nat.odd_iff]; by_contra h; push_neg at h
    have h4 : 2 ∣ g k := Nat.dvd_of_mod_eq_zero (by omega)
    have h5 : 2 ∣ 2 * m k + 1 := Nat.dvd_trans h4 (Nat.gcd_dvd_left _ _)
    omega
  have hg_pos : ∀ k, g k ≥ 1 := fun k => Nat.gcd_pos_of_pos_left _ (by omega)
  have hkey : ∀ k, m (k + 1) * g k = 2 * m k + 1 ∧ n (k + 1) * g k = 2 * n k + 1 := by
    intro k
    have hcop := h_coprime (k + 1) (by omega)
    have hrec := h_recurrence k
    have hn_neq : (n (k + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hn (k + 1)))
    have hden_neq : (2 * (n k : ℚ) + 1) ≠ 0 := by have : (n k : ℚ) ≥ 0 := Nat.cast_nonneg _; linarith
    have hmul : m (k + 1) * (2 * n k + 1) = n (k + 1) * (2 * m k + 1) := by
      rw [div_eq_div_iff hn_neq hden_neq] at hrec
      have h3 : (m (k + 1) * (2 * n k + 1) : ℚ) = (n (k + 1) * (2 * m k + 1) : ℚ) := by push_cast; linarith
      exact_mod_cast h3
    have hdiv1 : g k ∣ 2 * m k + 1 := Nat.gcd_dvd_left _ _
    have hdiv2 : g k ∣ 2 * n k + 1 := Nat.gcd_dvd_right _ _
    set a := (2 * m k + 1) / g k with ha_def
    set b := (2 * n k + 1) / g k with hb_def
    have ha : a * g k = 2 * m k + 1 := Nat.div_mul_cancel hdiv1
    have hb : b * g k = 2 * n k + 1 := Nat.div_mul_cancel hdiv2
    have hab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd (hg_pos k)
    have hmul' : m (k + 1) * b = n (k + 1) * a := by
      have h1 : m (k + 1) * (b * g k) = n (k + 1) * (a * g k) := by rw [hb, ha]; exact hmul
      have h2 : (m (k + 1) * b) * g k = (n (k + 1) * a) * g k := by ring_nf; ring_nf at h1; exact h1
      exact Nat.eq_of_mul_eq_mul_right (hg_pos k) h2
    have h_m_dvd_a : m (k + 1) ∣ a := hcop.dvd_of_dvd_mul_left (by rw [← hmul']; exact dvd_mul_right _ _)
    have h_a_dvd_m : a ∣ m (k + 1) := hab.dvd_of_dvd_mul_right (by rw [hmul']; exact dvd_mul_left _ _)
    have h_n_dvd_b : n (k + 1) ∣ b := hcop.symm.dvd_of_dvd_mul_left (by rw [hmul']; exact dvd_mul_right _ _)
    have h_b_dvd_n : b ∣ n (k + 1) := hab.symm.dvd_of_dvd_mul_right (by rw [← hmul']; exact dvd_mul_left _ _)
    exact ⟨by rw [Nat.dvd_antisymm h_m_dvd_a h_a_dvd_m]; exact ha, by rw [Nat.dvd_antisymm h_n_dvd_b h_b_dvd_n]; exact hb⟩
  have hprod_dvd : ∀ K, (∏ i ∈ Finset.range K, g i) ∣ D := by
    intro K
    have hform : ∀ K, ((n K : ℤ) - m K) * (∏ i ∈ Finset.range K, (g i : ℤ)) = (2 : ℤ)^K * ((n 0 : ℤ) - m 0) := by
      intro K; induction K with
      | zero => simp
      | succ K ihK =>
        rw [Finset.prod_range_succ, pow_succ]
        have ⟨hm_eq, hn_eq⟩ := hkey K
        have h1 : ((n (K + 1) : ℤ) - m (K + 1)) * (g K : ℤ) = 2 * ((n K : ℤ) - m K) := by
          have h2 : (n (K + 1) : ℤ) * g K = 2 * n K + 1 := by exact_mod_cast hn_eq
          have h3 : (m (K + 1) : ℤ) * g K = 2 * m K + 1 := by exact_mod_cast hm_eq
          linarith
        calc ((n (K + 1) : ℤ) - m (K + 1)) * ((∏ i ∈ Finset.range K, (g i : ℤ)) * g K)
            = (((n (K + 1) : ℤ) - m (K + 1)) * g K) * (∏ i ∈ Finset.range K, (g i : ℤ)) := by ring
          _ = (2 * ((n K : ℤ) - m K)) * (∏ i ∈ Finset.range K, (g i : ℤ)) := by rw [h1]
          _ = 2 * ((2 : ℤ)^K * ((n 0 : ℤ) - m 0)) := by rw [← ihK]; ring
          _ = 2^(K + 1) * ((n 0 : ℤ) - m 0) := by ring
    have hprod_odd : Odd (∏ i ∈ Finset.range K, g i) := Finset.prod_induction _ Odd (fun a b => Odd.mul) odd_one (fun i _ => hg_odd i)
    have hcop_two : Nat.Coprime (∏ i ∈ Finset.range K, g i) 2 := by
      rw [Nat.coprime_two_right]; exact hprod_odd
    have hcop_prod : Nat.Coprime (∏ i ∈ Finset.range K, g i) (2^K) := Nat.Coprime.pow_right K hcop_two
    have hdvd_int : (↑(∏ i ∈ Finset.range K, g i) : ℤ) ∣ ((n 0 : ℤ) - m 0) := by
      have h1 : (↑(∏ i ∈ Finset.range K, g i) : ℤ) ∣ (2 : ℤ)^K * ((n 0 : ℤ) - m 0) := by
        rw [← hform K]; simp only [Finset.prod_natCast]; exact dvd_mul_left _ _
      have hcp : IsCoprime (↑(∏ i ∈ Finset.range K, g i) : ℤ) ((2 : ℤ)^K) := by
        have h2 : (2 : ℤ)^K = (↑(2^K : ℕ) : ℤ) := by norm_cast
        rw [h2]; exact hcop_prod.isCoprime
      exact IsCoprime.dvd_of_dvd_mul_left hcp h1
    have : (∏ i ∈ Finset.range K, g i) ∣ Int.natAbs ((n 0 : ℤ) - m 0) := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd_int)
    exact this
  have hprod_le_D : ∀ K, ∏ i ∈ Finset.range K, g i ≤ D := fun K => Nat.le_of_dvd hD_pos (hprod_dvd K)
  have hge3 : ∀ k, ¬Nat.Coprime (2 * m k + 1) (2 * n k + 1) → g k ≥ 3 := fun k hk => by
    have hne1 : g k ≠ 1 := hk
    have hne2 : g k ≠ 2 := fun h => by have hodd := hg_odd k; rw [h, Nat.odd_iff] at hodd; norm_num at hodd
    have hpos := hg_pos k; omega
  by_contra h_inf
  rw [Set.not_finite] at h_inf
  have ⟨F, hF_sub, hF_card⟩ := Set.Infinite.exists_subset_card_eq h_inf (D + 1)
  have hF_ne : F.Nonempty := by rw [Finset.nonempty_iff_ne_empty]; intro h; simp only [h, Finset.card_empty] at hF_card; omega
  let K := F.max' hF_ne + 1
  have hprod_ge : ∏ k ∈ F, g k ≥ 3 ^ (D + 1) := by
    calc ∏ k ∈ F, g k ≥ ∏ _k ∈ F, (3 : ℕ) := Finset.prod_le_prod' (fun k hk => hge3 k (hF_sub hk))
      _ = 3 ^ (D + 1) := by simp [hF_card]
  have hprod_le : ∏ k ∈ F, g k ≤ D := by
    have h1 : ∏ k ∈ F, g k ≤ ∏ i ∈ Finset.range K, g i := Finset.prod_le_prod_of_subset_of_one_le' (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' F k hk))) (fun i _ _ => hg_pos i)
    exact le_trans h1 (hprod_le_D K)
  have h_3D : 3 ^ (D + 1) > D := by
    have h : ∀ n : ℕ, 3 ^ n > n := by
      intro n
      induction n with
      | zero => norm_num
      | succ d ih =>
        have h1 : 3 ^ (d + 1) = 3 ^ d * 3 := pow_succ 3 d
        have h2 : 3 ^ d * 3 > d * 3 := Nat.mul_lt_mul_of_pos_right ih (by norm_num)
        omega
    have := h (D + 1)
    omega
  omega