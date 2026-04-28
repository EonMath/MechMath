import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option pp.showLetValues true
set_option maxHeartbeats 0
open BigOperators Real Nat Classical Pointwise

lemma imo_2025_p3_8 (IsBonza : (ℕ+ → ℕ+) → Prop) (c : ℝ)
  (hc : c ∈ ({x : ℝ | ∀ (f : ℕ+ → ℕ+), IsBonza f → ∀ (n : ℕ+), ((f n) : ℝ) ≤ x * (n : ℝ)} : Set ℝ))
  (F : ℕ+ → ℕ+)
  (step6 : IsBonza F)
  (step7_F4 : ((F (4 : ℕ+)) : ℝ) = (16 : ℝ)) :
  (4 : ℝ) ≤ c :=
by
  have h2 : ∀ (f : ℕ+ → ℕ+), IsBonza f → ∀ (n : ℕ+), ((f n) : ℝ) ≤ c * (n : ℝ) := hc
  have h3 : IsBonza F → ∀ (n : ℕ+), ((F n) : ℝ) ≤ c * (n : ℝ) := h2 F
  have h4 : ∀ (n : ℕ+), ((F n) : ℝ) ≤ c * (n : ℝ) := h3 step6
  have h5_ineq : ((F (4 : ℕ+)) : ℝ) ≤ c * ((4 : ℕ+) : ℝ) := h4 (4 : ℕ+)
  have h5_eq : ((4 : ℕ+) : ℝ) = (4 : ℝ) := by norm_num
  have h5 : ((F (4 : ℕ+)) : ℝ) ≤ c * (4 : ℝ) := by
    calc
      ((F (4 : ℕ+)) : ℝ) ≤ c * ((4 : ℕ+) : ℝ) := h5_ineq
      _ = c * (4 : ℝ) := by rw [h5_eq]
  have h6 : (16 : ℝ) ≤ c * (4 : ℝ) := by
    calc
      (16 : ℝ) = ((F (4 : ℕ+)) : ℝ) := step7_F4.symm
      _ ≤ c * (4 : ℝ) := h5
  have h7 : (16 : ℝ) * (1 / 4 : ℝ) ≤ (c * (4 : ℝ)) * (1 / 4 : ℝ) :=
    mul_le_mul_of_nonneg_right h6 (by norm_num)
  have h8_eq : (16 : ℝ) * (1 / 4 : ℝ) = (4 : ℝ) := by norm_num
  have h8 : (4 : ℝ) ≤ (c * (4 : ℝ)) * (1 / 4 : ℝ) := by
    calc
      (4 : ℝ) = (16 : ℝ) * (1 / 4 : ℝ) := h8_eq.symm
      _ ≤ (c * (4 : ℝ)) * (1 / 4 : ℝ) := h7
  have h9_eq : (c * (4 : ℝ)) * (1 / 4 : ℝ) = c * ((4 : ℝ) * (1 / 4 : ℝ)) := mul_assoc c (4 : ℝ) (1 / 4 : ℝ)
  have h9 : (4 : ℝ) ≤ c * ((4 : ℝ) * (1 / 4 : ℝ)) := by
    calc
      (4 : ℝ) ≤ (c * (4 : ℝ)) * (1 / 4 : ℝ) := h8
      _ = c * ((4 : ℝ) * (1 / 4 : ℝ)) := h9_eq
  have h10_eq : (4 : ℝ) * (1 / 4 : ℝ) = (1 : ℝ) := by norm_num
  have h10 : (4 : ℝ) ≤ c * (1 : ℝ) := by
    calc
      (4 : ℝ) ≤ c * ((4 : ℝ) * (1 / 4 : ℝ)) := h9
      _ = c * (1 : ℝ) := by rw [h10_eq]
  have h11_eq : c * (1 : ℝ) = c := mul_one c
  calc
    (4 : ℝ) ≤ c * (1 : ℝ) := h10
    _ = c := h11_eq

lemma imo_2025_p3_6_3 (a : ℕ+) (a_val : ℕ) (h_a_val : a_val = (a : ℕ)) (ha : (0 : ℕ) < a_val)
  (ha_0 : a_val % (4 : ℕ) = (0 : ℕ)) (ha_even : a_val % (2 : ℕ) ≠ (1 : ℕ))
  (ha_not_2 : a_val % (4 : ℕ) ≠ (2 : ℕ)) (k : ℕ) (h_k : k = padicValNat (2 : ℕ) a_val) :
  (2 : ℕ) ^ k ∣ a_val := by
  have _h_two_gt_one : (1 : ℕ) < 2 := by decide
  have _h_aval_pos : (0 : ℕ) < a_val := ha
  have h_dvd : (2 : ℕ) ^ padicValNat (2 : ℕ) a_val ∣ a_val := by
    apply pow_padicValNat_dvd <;> try assumption
  rw [← h_k] at h_dvd
  exact h_dvd

lemma imo_2025_p3_6_1
  (H_odd_sq_4 : ∀ (x : ℕ), x % (2 : ℕ) = (1 : ℕ) → x ^ (2 : ℕ) ≡ (1 : ℕ) [MOD (4 : ℕ)])
  (H_odd_pow_4 : ∀ (x m : ℕ), x % (2 : ℕ) = (1 : ℕ) → x ^ ((2 : ℕ) * m) ≡ (1 : ℕ) [MOD (4 : ℕ)])
  (H_odd_sq : ∀ (x : ℕ), x % (2 : ℕ) = (1 : ℕ) → x ^ (2 : ℕ) ≡ (1 : ℕ) [MOD (8 : ℕ)])
  (j x : ℕ)
  (hx : x % (2 : ℕ) = (1 : ℕ)) :
  x ^ (2 : ℕ) ^ (j + (1 : ℕ)) ≡ (1 : ℕ) [MOD (2 : ℕ) ^ (j + (3 : ℕ))] := by
  induction j with
  | zero => exact H_odd_sq x hx
  | succ n ih =>
    obtain ⟨k, hk⟩ : ∃ k, x ^ 2 ^ (n + 1) = k * 2 ^ (n + 3) + 1 := by
      use x ^ 2 ^ (n + 1) / 2 ^ (n + 3)
      have h_lt : 1 < 2 ^ (n + 3) := by
        have h_pos : 0 < 2 ^ n := by positivity
        have h1 : 1 ≤ 2 ^ n := h_pos
        calc 1 < 8 := by decide
          _ = 1 * 8 := rfl
          _ ≤ 2 ^ n * 8 := Nat.mul_le_mul_right 8 h1
          _ = 2 ^ n * 2 ^ 3 := rfl
          _ = 2 ^ (n + 3) := (Nat.pow_add 2 n 3).symm
      have h_mod : x ^ 2 ^ (n + 1) % 2 ^ (n + 3) = 1 := by
        rw [ih]
        exact Nat.mod_eq_of_lt h_lt
      have h_div := Nat.div_add_mod (x ^ 2 ^ (n + 1)) (2 ^ (n + 3))
      rw [h_mod] at h_div
      have h_comm : 2 ^ (n + 3) * (x ^ 2 ^ (n + 1) / 2 ^ (n + 3)) = (x ^ 2 ^ (n + 1) / 2 ^ (n + 3)) * 2 ^ (n + 3) := by ring
      rw [h_comm] at h_div
      exact h_div.symm
    have h_sq : x ^ 2 ^ (n + 1 + 1) = 1 + (k ^ 2 * 2 ^ (n + 2) + k) * 2 ^ (n + 4) := by
      calc x ^ 2 ^ (n + 1 + 1) = (x ^ 2 ^ (n + 1)) ^ 2 := by
            rw [show 2 ^ (n + 1 + 1) = 2 ^ (n + 1) * 2 by ring, Nat.pow_mul]
        _ = (k * 2 ^ (n + 3) + 1) ^ 2 := by rw [hk]
        _ = 1 + (k ^ 2 * 2 ^ (n + 2) + k) * 2 ^ (n + 4) := by ring
    rw [Nat.ModEq, show n + 1 + 3 = n + 4 by ring, h_sq]
    have h_mul_comm : (k ^ 2 * 2 ^ (n + 2) + k) * 2 ^ (n + 4) = 2 ^ (n + 4) * (k ^ 2 * 2 ^ (n + 2) + k) := by ring
    rw [h_mul_comm]
    exact Nat.add_mul_mod_self_left 1 (2 ^ (n + 4)) (k ^ 2 * 2 ^ (n + 2) + k)

lemma imo_2025_p3_6_8 (F_val : ℕ → ℕ) (b_val k E Y : ℕ)
  (hE : F_val b_val = (2 : ℕ) * E)
  (h_Y : Y = (2 : ℕ) ^ (k + (2 : ℕ)) - (k + (2 : ℕ)))
  (hY : (2 : ℕ) ^ (k + (2 : ℕ)) = k + (2 : ℕ) + Y) :
  F_val b_val ^ (2 : ℕ) ^ (k + (2 : ℕ)) = (2 : ℕ) ^ (k + (2 : ℕ)) * ((2 : ℕ) ^ Y * E ^ (2 : ℕ) ^ (k + (2 : ℕ))) := by
  calc
    F_val b_val ^ (2 : ℕ) ^ (k + (2 : ℕ))
      = ((2 : ℕ) * E) ^ (2 : ℕ) ^ (k + (2 : ℕ)) := by
        rw [hE]
    _ = (2 : ℕ) ^ (2 : ℕ) ^ (k + (2 : ℕ)) * E ^ (2 : ℕ) ^ (k + (2 : ℕ)) := by
        rw [mul_pow]
    _ = (2 : ℕ) ^ (k + (2 : ℕ) + Y) * E ^ (2 : ℕ) ^ (k + (2 : ℕ)) := by
        have h_sub : (2 : ℕ) ^ (2 : ℕ) ^ (k + (2 : ℕ)) = (2 : ℕ) ^ (k + (2 : ℕ) + Y) := by rw [hY]
        rw [h_sub]
    _ = ((2 : ℕ) ^ (k + (2 : ℕ)) * (2 : ℕ) ^ Y) * E ^ (2 : ℕ) ^ (k + (2 : ℕ)) := by
        have h_pow_add : (2 : ℕ) ^ (k + (2 : ℕ) + Y) = (2 : ℕ) ^ (k + (2 : ℕ)) * (2 : ℕ) ^ Y := by rw [pow_add]
        rw [h_pow_add]
    _ = (2 : ℕ) ^ (k + (2 : ℕ)) * ((2 : ℕ) ^ Y * E ^ (2 : ℕ) ^ (k + (2 : ℕ))) := by
        rw [mul_assoc]

lemma imo_2025_p3_6_7 (k : ℕ) :
  k + (2 : ℕ) ≤ (2 : ℕ) ^ (k + (2 : ℕ)) :=
by
  induction k with
  | zero =>
    have h3 : (0 : ℕ) + 2 = 2 := rfl
    have h4 : (2 : ℕ) ^ ((0 : ℕ) + 2) = 4 := rfl
    have h5 : (2 : ℕ) ≤ 4 := by decide
    calc
      (0 : ℕ) + 2 = 2 := h3
      _ ≤ 4 := h5
      _ = (2 : ℕ) ^ ((0 : ℕ) + 2) := h4.symm
  | succ k ih =>
    have h8_assoc : (k + 1) + 2 = k + (1 + 2) := add_assoc k 1 2
    have h8_eval : k + (1 + 2) = k + 3 := rfl
    have h8 : (k + 1) + 2 = k + 3 := by
      calc
        (k + 1) + 2 = k + (1 + 2) := h8_assoc
        _ = k + 3 := h8_eval
    have h9_assoc : (k + 2) + 1 = k + (2 + 1) := add_assoc k 2 1
    have h9_eval : k + (2 + 1) = k + 3 := rfl
    have h9 : (k + 2) + 1 = k + 3 := by
      calc
        (k + 2) + 1 = k + (2 + 1) := h9_assoc
        _ = k + 3 := h9_eval
    have h10 : (k + 1) + 2 = (k + 2) + 1 := by
      calc
        (k + 1) + 2 = k + 3 := h8
        _ = (k + 2) + 1 := h9.symm
    have h11 : (k + 2) + 1 ≤ 2 ^ (k + 2) + 1 := by omega
    have h12 : ∀ (b x : ℕ), 1 ≤ b → 1 ≤ b ^ x := by
      intro b x hb
      have h_pos : 0 < b := by omega
      have h_pow_pos : 0 < b ^ x := by positivity
      omega
    have h13 : 1 ≤ 2 ^ (k + 2) := h12 2 (k + 2) (by decide)
    have h14 : 2 ^ (k + 2) + 1 ≤ 2 ^ (k + 2) + 2 ^ (k + 2) := by omega
    have h15_1 : 2 ^ (k + 2) + 2 ^ (k + 2) = 2 ^ (k + 2) * 1 + 2 ^ (k + 2) * 1 := by ring
    have h15_2 : 2 ^ (k + 2) * 1 + 2 ^ (k + 2) * 1 = 2 ^ (k + 2) * (1 + 1) := (mul_add (2 ^ (k + 2)) 1 1).symm
    have h15_3 : 2 ^ (k + 2) * (1 + 1) = 2 ^ (k + 2) * 2 := rfl
    have h15 : 2 ^ (k + 2) + 2 ^ (k + 2) = 2 ^ (k + 2) * 2 := by
      calc
        2 ^ (k + 2) + 2 ^ (k + 2) = 2 ^ (k + 2) * 1 + 2 ^ (k + 2) * 1 := h15_1
        _ = 2 ^ (k + 2) * (1 + 1) := h15_2
        _ = 2 ^ (k + 2) * 2 := h15_3
    have h16 : 2 ^ (k + 2) * 2 = 2 * 2 ^ (k + 2) := mul_comm (2 ^ (k + 2)) 2
    have h17_1 : 2 * 2 ^ (k + 2) = 2 ^ 1 * 2 ^ (k + 2) := by rw [pow_one]
    have h17_2 : 2 ^ 1 * 2 ^ (k + 2) = 2 ^ (1 + (k + 2)) := (pow_add 2 1 (k + 2)).symm
    have h17 : 2 * 2 ^ (k + 2) = 2 ^ (1 + (k + 2)) := by
      calc
        2 * 2 ^ (k + 2) = 2 ^ 1 * 2 ^ (k + 2) := h17_1
        _ = 2 ^ (1 + (k + 2)) := h17_2
    have h18 : 1 + (k + 2) = (k + 1) + 2 := by
      calc
        1 + (k + 2) = (1 + k) + 2 := (add_assoc 1 k 2).symm
        _ = (k + 1) + 2 := by rw [add_comm 1 k]
    have h19 : 2 ^ (k + 2) + 2 ^ (k + 2) = 2 ^ ((k + 1) + 2) := by
      calc
        2 ^ (k + 2) + 2 ^ (k + 2) = 2 ^ (k + 2) * 2 := h15
        _ = 2 * 2 ^ (k + 2) := h16
        _ = 2 ^ (1 + (k + 2)) := h17
        _ = 2 ^ ((k + 1) + 2) := by rw [h18]
    have h20 : (k + 2) + 1 ≤ 2 ^ ((k + 1) + 2) := by
      calc
        (k + 2) + 1 ≤ 2 ^ (k + 2) + 1 := h11
        _ ≤ 2 ^ (k + 2) + 2 ^ (k + 2) := h14
        _ = 2 ^ ((k + 1) + 2) := h19
    have h21 : (k + 1) + 2 ≤ 2 ^ ((k + 1) + 2) := by
      calc
        (k + 1) + 2 = (k + 2) + 1 := h10
        _ ≤ 2 ^ ((k + 1) + 2) := h20
    exact h21

lemma imo_2025_p3_6_6
  (b_val a_val k X d : ℕ)
  (hd : b_val = (2 : ℕ) * d)
  (hX : a_val = k + (2 : ℕ) + X) :
  b_val ^ a_val = (2 : ℕ) ^ (k + (2 : ℕ)) * ((2 : ℕ) ^ X * d ^ a_val) := by
  have step2 : b_val ^ a_val = ((2 : ℕ) * d) ^ a_val := by
    rw [hd]
  have step3 : ((2 : ℕ) * d) ^ a_val = (2 : ℕ) ^ a_val * d ^ a_val := by
    rw [mul_pow]
  have step4_part : (2 : ℕ) ^ a_val = (2 : ℕ) ^ (k + (2 : ℕ) + X) := by
    rw [hX]
  have step4 : (2 : ℕ) ^ a_val * d ^ a_val = (2 : ℕ) ^ (k + (2 : ℕ) + X) * d ^ a_val := by
    rw [step4_part]
  have step5_part : (2 : ℕ) ^ (k + (2 : ℕ) + X) = (2 : ℕ) ^ (k + (2 : ℕ)) * (2 : ℕ) ^ X := by
    rw [pow_add]
  have step5 : (2 : ℕ) ^ (k + (2 : ℕ) + X) * d ^ a_val = (2 : ℕ) ^ (k + (2 : ℕ)) * ((2 : ℕ) ^ X * d ^ a_val) := by
    rw [step5_part]
    rw [mul_assoc]
  rw [step2, step3, step4, step5]

lemma imo_2025_p3_6_5
  (a : ℕ+)
  (a_val : ℕ)
  (h_a_val : a_val = (a : ℕ))
  (ha : (0 : ℕ) < a_val)
  (ha_0 : a_val % (4 : ℕ) = (0 : ℕ))
  (k : ℕ)
  (h_k : k = padicValNat (2 : ℕ) a_val)
  (hk_ineq2 : ∀ (n : ℕ), n + (2 : ℕ) ≤ (2 : ℕ) ^ n ∨ n < (2 : ℕ))
  (hk_dvd : (2 : ℕ) ^ k ∣ a_val) :
  k + (2 : ℕ) ≤ a_val := by
  have step2 : 4 ∣ a_val := Nat.dvd_of_mod_eq_zero ha_0
  have step3 : (4 : ℕ) = 2 ^ 2 := rfl
  have step4 : 2 ^ 2 ∣ a_val := by
    rw [← step3]
    exact step2
  have step5 : Nat.Prime 2 := Nat.prime_two
  have step9 : k + 2 ≤ 2 ^ k ∨ k < 2 := hk_ineq2 k
  have step11 : 2 ^ k ∣ a_val := hk_dvd
  have step12 : 2 ^ k ≤ a_val := Nat.le_of_dvd ha step11
  have h_a_ge : 4 ≤ a_val := Nat.le_of_dvd ha step2
  cases step9 with
  | inl h_le =>
    exact Nat.le_trans h_le step12
  | inr h_lt =>
    omega

lemma imo_2025_p3_6_2 (n : ℕ) (h : n + (2 : ℕ) ≤ (2 : ℕ) ^ n) :
  (1 : ℕ) ≤ (2 : ℕ) ^ n := by
  have step2 : (0 : ℕ) ≤ n := Nat.zero_le n
  have step3 : (0 : ℕ) + (2 : ℕ) ≤ n + (2 : ℕ) := Nat.add_le_add_right step2 (2 : ℕ)
  have step4 : (0 : ℕ) + (2 : ℕ) = (2 : ℕ) := Nat.zero_add (2 : ℕ)
  have step5 : (2 : ℕ) ≤ n + (2 : ℕ) := by
    calc (2 : ℕ) = (0 : ℕ) + (2 : ℕ) := step4.symm
         _ ≤ n + (2 : ℕ) := step3
  have step6 : (1 : ℕ) ≤ (2 : ℕ) := by decide
  have step7 : (1 : ℕ) ≤ n + (2 : ℕ) := Nat.le_trans step6 step5
  have step8 : (1 : ℕ) ≤ (2 : ℕ) ^ n := Nat.le_trans step7 h
  exact step8

lemma imo_2025_p3_6_4 (b_val k : ℕ) (h_mod_pow : b_val ^ (2 : ℕ) ^ k ≡ (1 : ℕ) [MOD (2 : ℕ) ^ (k + (2 : ℕ))]) :
  ∀ (m : ℕ), b_val ^ (m * (2 : ℕ) ^ k) ≡ (1 : ℕ) [MOD (2 : ℕ) ^ (k + (2 : ℕ))] := by
  intro m
  have step3 : m * ((2 : ℕ) ^ k) = ((2 : ℕ) ^ k) * m := mul_comm m ((2 : ℕ) ^ k)
  have step4 : b_val ^ (m * ((2 : ℕ) ^ k)) = b_val ^ (((2 : ℕ) ^ k) * m) := by
    rw [step3]
  have step5 : b_val ^ (((2 : ℕ) ^ k) * m) = (b_val ^ ((2 : ℕ) ^ k)) ^ m := by
    rw [pow_mul]
  have step6 : b_val ^ (m * ((2 : ℕ) ^ k)) = (b_val ^ ((2 : ℕ) ^ k)) ^ m := Eq.trans step4 step5
  have step7 : b_val ^ ((2 : ℕ) ^ k) ≡ (1 : ℕ) [MOD (2 : ℕ) ^ (k + (2 : ℕ))] := h_mod_pow
  have step8 : (b_val ^ ((2 : ℕ) ^ k)) ^ m ≡ (1 : ℕ) ^ m [MOD (2 : ℕ) ^ (k + (2 : ℕ))] := Nat.ModEq.pow m step7
  have step9 : (1 : ℕ) ^ m = (1 : ℕ) := by
    simp only [one_pow]
  have step10 : (b_val ^ ((2 : ℕ) ^ k)) ^ m ≡ (1 : ℕ) [MOD (2 : ℕ) ^ (k + (2 : ℕ))] := by
    have h8 := step8
    rw [step9] at h8
    exact h8
  have step11 : b_val ^ (m * ((2 : ℕ) ^ k)) ≡ (1 : ℕ) [MOD (2 : ℕ) ^ (k + (2 : ℕ))] := by
    have h10 := step10
    rw [← step6] at h10
    exact h10
  exact step11

lemma imo_2025_p3_6_0
  (H_odd_sq_4 : ∀ (x : ℕ), x % (2 : ℕ) = (1 : ℕ) → x ^ (2 : ℕ) ≡ (1 : ℕ) [MOD (4 : ℕ)])
  (x : ℕ)
  (hx : x % (2 : ℕ) = (1 : ℕ))
  (m : ℕ)
  (ih : x ^ ((2 : ℕ) * m) ≡ (1 : ℕ) [MOD (4 : ℕ)])
  (hrefl : x ^ (2 : ℕ) ≡ x ^ (2 : ℕ) [MOD (4 : ℕ)])
  (step : x ^ ((2 : ℕ) * m) * x ^ (2 : ℕ) ≡ (1 : ℕ) * x ^ (2 : ℕ) [MOD (4 : ℕ)]) :
  x ^ ((2 : ℕ) * (m + (1 : ℕ))) ≡ (1 : ℕ) [MOD (4 : ℕ)] := by
  have h2 : (2 : ℕ) * (m + (1 : ℕ)) = (2 : ℕ) * m + (2 : ℕ) * (1 : ℕ) := by rw [mul_add]
  have h3_tmp : (2 : ℕ) * m + (2 : ℕ) * (1 : ℕ) = (2 : ℕ) * m + (2 : ℕ) := by rw [mul_one]
  have h3 : (2 : ℕ) * (m + (1 : ℕ)) = (2 : ℕ) * m + (2 : ℕ) := Eq.trans h2 h3_tmp
  have h4 : x ^ ((2 : ℕ) * (m + (1 : ℕ))) = x ^ ((2 : ℕ) * m + (2 : ℕ)) := by rw [h3]
  have h5 : x ^ ((2 : ℕ) * m + (2 : ℕ)) = x ^ ((2 : ℕ) * m) * x ^ (2 : ℕ) := by rw [pow_add]
  have h6 : x ^ ((2 : ℕ) * (m + (1 : ℕ))) = x ^ ((2 : ℕ) * m) * x ^ (2 : ℕ) := Eq.trans h4 h5
  have h7 : x ^ ((2 : ℕ) * m) * x ^ (2 : ℕ) ≡ (1 : ℕ) * x ^ (2 : ℕ) [MOD (4 : ℕ)] := step
  have h8 : x ^ ((2 : ℕ) * (m + (1 : ℕ))) ≡ (1 : ℕ) * x ^ (2 : ℕ) [MOD (4 : ℕ)] := by
    have step7 := h7
    rw [← h6] at step7
    exact step7
  have h9 : (1 : ℕ) * x ^ (2 : ℕ) = x ^ (2 : ℕ) := by rw [one_mul]
  have h10 : x ^ ((2 : ℕ) * (m + (1 : ℕ))) ≡ x ^ (2 : ℕ) [MOD (4 : ℕ)] := by
    have step8 := h8
    rw [h9] at step8
    exact step8
  have h11 : x ^ (2 : ℕ) ≡ (1 : ℕ) [MOD (4 : ℕ)] := H_odd_sq_4 x hx
  have h12 : x ^ ((2 : ℕ) * (m + (1 : ℕ))) ≡ (1 : ℕ) [MOD (4 : ℕ)] := Nat.ModEq.trans h10 h11
  exact h12

lemma imo_2025_p3_6
  (IsBonza : (ℕ+ → ℕ+) → Prop)
  (hisBonza : ∀ (f : ℕ+ → ℕ+), IsBonza f ↔ ∀ (a b : ℕ+), (b : ℕ) ^ (a : ℕ) ≡ (f b : ℕ) ^ (f a : ℕ) [MOD (f a : ℕ)])
  (F_val : ℕ → ℕ)
  (h_F_val : F_val = fun (n : ℕ) =>
    if n % (2 : ℕ) = (1 : ℕ) then (1 : ℕ)
    else if n % (4 : ℕ) = (2 : ℕ) then (2 : ℕ) else (4 : ℕ) * (2 : ℕ) ^ padicValNat (2 : ℕ) n)
  (hF_pos : ∀ (n : ℕ+), (0 : ℕ) < F_val (n : ℕ))
  (F : ℕ+ → ℕ+)
  (h_F : F = fun (n : ℕ+) => ⟨F_val (n : ℕ), hF_pos n⟩) :
  IsBonza F := by
  rw [hisBonza]
  intro a b
  let a_val := (a : ℕ)
  let b_val := (b : ℕ)
  have ha : 0 < a_val := a.pos
  have hb : 0 < b_val := b.pos
  have F_def (n : ℕ) : F_val n = if n % 2 = 1 then 1 else if n % 4 = 2 then 2 else 4 * 2 ^ padicValNat 2 n := by
    rw [h_F_val]
  have hFa : (F a : ℕ) = F_val a_val := by
    rw [h_F]
    rfl
  have hFb : (F b : ℕ) = F_val b_val := by
    rw [h_F]
    rfl
  rw [hFa, hFb]
  have mod_two_pow (x p : ℕ) (hp : 0 < p) : x ^ p % 2 = x % 2 := by
    have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases h with h0 | h1
    .
      have h2 : 2 ∣ x := Nat.dvd_of_mod_eq_zero h0
      have h2p : 2 ∣ x ^ p := dvd_pow h2 hp.ne'
      exact (Nat.mod_eq_zero_of_dvd h2p).trans h0.symm
    .
      have h1_mod : 1 % 2 = 1 := rfl
      have hc : x ≡ 1 [MOD 2] := by
        rw [Nat.ModEq, h1_mod]
        exact h1
      have hcp : x ^ p ≡ 1 ^ p [MOD 2] := Nat.ModEq.pow p hc
      have h1p : 1 ^ p = 1 := Nat.one_pow p
      rw [Nat.ModEq] at hcp
      rw [h1p] at hcp
      calc x ^ p % 2 = 1 % 2 := hcp
      _ = 1 := rfl
      _ = x % 2 := h1.symm
  have F_val_parity (n : ℕ) (hn : 0 < n) : F_val n % 2 = n % 2 := by
    rw [F_def]
    split_ifs with h1 h2
    .
      rw [h1]
    .
      have h_even : n % 2 = 0 := by omega
      have h2mod : 2 % 2 = 0 := rfl
      rw [h2mod, h_even]
    .
      have h_even : n % 2 = 0 := by omega
      have h_zero : (4 * 2 ^ padicValNat 2 n) % 2 = 0 := Nat.mod_eq_zero_of_dvd ⟨2 * 2 ^ padicValNat 2 n, by ring⟩
      rw [h_zero, h_even]
  have H_odd_sq_4 (x : ℕ) (hx : x % 2 = 1) : x ^ 2 ≡ 1 [MOD 4] := by
    have ⟨c, hc⟩ : ∃ c, x = 2 * c + 1 := ⟨x / 2, by omega⟩
    have eq_x : x ^ 2 = 4 * (c * c + c) + 1 := by
      calc x ^ 2 = (2 * c + 1) ^ 2 := by rw [hc]
      _ = 4 * (c * c + c) + 1 := by ring
    rw [Nat.ModEq, eq_x]
    have h_zero : (4 * (c * c + c)) % 4 = 0 := Nat.mod_eq_zero_of_dvd ⟨c * c + c, rfl⟩
    calc (4 * (c * c + c) + 1) % 4 = (4 * (c * c + c) % 4 + 1 % 4) % 4 := Nat.add_mod _ _ _
    _ = (0 + 1 % 4) % 4 := by rw [h_zero]
    _ = (1 % 4) % 4 := by rw [zero_add]
    _ = 1 % 4 := Nat.mod_mod 1 4
    _ = 1 := by decide
  have H_odd_pow_4 (x m : ℕ) (hx : x % 2 = 1) : x ^ (2 * m) ≡ 1 [MOD 4] := by
    induction m with
    | zero =>
      have h0 : x ^ (2 * 0) = 1 := by rw [mul_zero, Nat.pow_zero]
      rw [Nat.ModEq, h0]
    | succ m ih =>
      have hrefl : x ^ 2 ≡ x ^ 2 [MOD 4] := rfl
      have step := Nat.ModEq.mul ih hrefl
      exact imo_2025_p3_6_0 H_odd_sq_4 x hx m ih hrefl step
  have H_odd_sq (x : ℕ) (hx : x % 2 = 1) : x ^ 2 ≡ 1 [MOD 8] := by
    have ⟨c, hc⟩ : ∃ c, x = 2 * c + 1 := ⟨x / 2, by omega⟩
    have ⟨d, hd⟩ : ∃ d, c * (c + 1) = 2 * d := by
      have h_c : c % 2 = 0 ∨ c % 2 = 1 := by omega
      rcases h_c with h0 | h1
      .
        have ⟨k, hk⟩ : ∃ k, c = 2 * k := by
          have h_dvd : 2 ∣ c := Nat.dvd_of_mod_eq_zero h0
          rcases h_dvd with ⟨x_k, hx_k⟩
          exact ⟨x_k, hx_k⟩
        exact ⟨k * (c + 1), by rw [hk]; ring⟩
      .
        have ⟨k, hk⟩ : ∃ k, c = 2 * k + 1 := by
          have ht : c = 2 * (c / 2) + 1 := by omega
          exact ⟨c / 2, ht⟩
        exact ⟨c * (k + 1), by rw [hk]; ring⟩
    have h_b2 : x ^ 2 = 8 * d + 1 := by
      calc x ^ 2 = (2 * c + 1) ^ 2 := by rw [hc]
      _ = 4 * (c * (c + 1)) + 1 := by ring
      _ = 4 * (2 * d) + 1 := by rw [hd]
      _ = 8 * d + 1 := by ring
    rw [Nat.ModEq, h_b2]
    have h_zero : (8 * d) % 8 = 0 := Nat.mod_eq_zero_of_dvd ⟨d, rfl⟩
    calc (8 * d + 1) % 8 = (8 * d % 8 + 1 % 8) % 8 := Nat.add_mod _ _ _
    _ = (0 + 1 % 8) % 8 := by rw [h_zero]
    _ = (1 % 8) % 8 := by rw [zero_add]
    _ = 1 % 8 := Nat.mod_mod 1 8
    _ = 1 := by decide
  have odd_pow_two_j (j x : ℕ) (hx : x % 2 = 1) : x ^ (2 ^ (j + 1)) ≡ 1 [MOD 2 ^ (j + 3)] := by
    exact imo_2025_p3_6_1 H_odd_sq_4 H_odd_pow_4 H_odd_sq j x hx
  have hk_ineq2 (n : ℕ) : n + 2 ≤ 2 ^ n ∨ n < 2 := by
    induction n with
    | zero => right; decide
    | succ n ih =>
      rcases ih with h | h
      .
        left
        calc n + 1 + 2 = n + 2 + 1 := by omega
        _ ≤ 2 ^ n + 1 := by omega
        _ ≤ 2 ^ n + 2 ^ n := by
           have hn1 : 1 ≤ 2 ^ n := by exact imo_2025_p3_6_2 n h
           omega
        _ = 2 ^ n * 2 := by ring
        _ = 2 ^ (n + 1) := (Nat.pow_succ 2 n).symm
      .
        cases n with
        | zero => right; decide
        | succ n' =>
          cases n' with
          | zero => left; decide
          | succ n'' => omega
  have ha_cases : a_val % 2 = 1 ∨ a_val % 4 = 2 ∨ a_val % 4 = 0 := by omega
  rcases ha_cases with ha_odd | ha_4 | ha_0
  .
    have hFa1 : F_val a_val = 1 := by rw [F_def, if_pos ha_odd]
    rw [hFa1]
    have hR : F_val b_val ^ 1 ≡ 0 [MOD 1] := by
      rw [Nat.ModEq]
      have hm1 : F_val b_val ^ 1 % 1 = 0 := Nat.mod_one _
      have hm2 : 0 % 1 = 0 := Nat.mod_one _
      rw [hm1, hm2]
    have hL : b_val ^ a_val ≡ 0 [MOD 1] := by
      rw [Nat.ModEq]
      have hm1 : b_val ^ a_val % 1 = 0 := Nat.mod_one _
      have hm2 : 0 % 1 = 0 := Nat.mod_one _
      rw [hm1, hm2]
    exact hL.trans hR.symm
  .
    have ha_even : a_val % 2 ≠ 1 := by omega
    have hFa2 : F_val a_val = 2 := by rw [F_def, if_neg ha_even, if_pos ha_4]
    rw [hFa2]
    have hL : b_val ^ a_val ≡ b_val % 2 [MOD 2] := by
      rw [Nat.ModEq]
      calc b_val ^ a_val % 2 = b_val % 2 := mod_two_pow b_val a_val ha
      _ = b_val % 2 % 2 := (Nat.mod_mod b_val 2).symm
    have hF_b : F_val b_val % 2 = b_val % 2 := F_val_parity b_val hb
    have hR2 : F_val b_val ^ 2 ≡ b_val % 2 [MOD 2] := by
      rw [Nat.ModEq]
      calc F_val b_val ^ 2 % 2 = F_val b_val % 2 := mod_two_pow _ 2 (by decide)
      _ = b_val % 2 := hF_b
      _ = b_val % 2 % 2 := (Nat.mod_mod b_val 2).symm
    exact hL.trans hR2.symm
  .
    have ha_even : a_val % 2 ≠ 1 := by omega
    have ha_not_2 : a_val % 4 ≠ 2 := by omega
    let k := padicValNat 2 a_val
    have hp_gt : 1 < 2 := by decide
    have hk_dvd : 2 ^ k ∣ a_val := by
      exact imo_2025_p3_6_3 a a_val rfl ha ha_0 ha_even ha_not_2 k rfl
    have hFa3 : F_val a_val = 2 ^ (k + 2) := by
      calc F_val a_val = 4 * 2 ^ k := by rw [F_def, if_neg ha_even, if_neg ha_not_2]
      _ = 2 ^ 2 * 2 ^ k := rfl
      _ = 2 ^ (2 + k) := (Nat.pow_add 2 2 k).symm
      _ = 2 ^ (k + 2) := by congr 1; omega
    rw [hFa3]
    have hb_cases : b_val % 2 = 1 ∨ b_val % 2 = 0 := by omega
    rcases hb_cases with hb_odd | hb_even
    .
      have hFb1 : F_val b_val = 1 := by rw [F_def, if_pos hb_odd]
      have hR : F_val b_val ^ (2 ^ (k + 2)) ≡ 1 [MOD 2 ^ (k + 2)] := by
        rw [hFb1]
        have h1 : 1 ^ (2 ^ (k + 2)) = 1 := Nat.one_pow _
        rw [Nat.ModEq, h1]
      have hL : b_val ^ a_val ≡ 1 [MOD 2 ^ (k + 2)] := by
        have hk_cases : k = 0 ∨ 1 ≤ k := by omega
        rcases hk_cases with hk0 | hk1
        .
          have hk_zero : k = 0 := hk0
          have h_mod_4 : 2 ^ (k + 2) = 4 := by rw [hk_zero]; rfl
          rw [h_mod_4]
          have ⟨c, hc⟩ : ∃ c, a_val = 4 * c := by
            have h_dvd : 4 ∣ a_val := Nat.dvd_of_mod_eq_zero ha_0
            rcases h_dvd with ⟨d, hd⟩
            exact ⟨d, hd⟩
          have h_a_2c : a_val = 2 * (2 * c) := by rw [hc]; ring
          rw [h_a_2c]
          exact H_odd_pow_4 b_val (2 * c) hb_odd
        .
          have ⟨m_div, hm_div⟩ : ∃ m, a_val = m * 2 ^ k := by
            rcases hk_dvd with ⟨d, hd⟩
            exact ⟨d, by rw [hd, mul_comm]⟩
          have ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          have h_mod_pow : b_val ^ (2 ^ k) ≡ 1 [MOD 2 ^ (k + 2)] := by
            rw [hj]; exact odd_pow_two_j j b_val hb_odd
          have h_pow_m : ∀ m, b_val ^ (m * 2 ^ k) ≡ 1 [MOD 2 ^ (k + 2)] := by
            exact fun (m : ℕ) ↦ imo_2025_p3_6_4 b_val k h_mod_pow m
          have h_eq : b_val ^ a_val = b_val ^ (m_div * 2 ^ k) := by rw [hm_div]
          rw [h_eq]
          exact h_pow_m m_div
      exact hL.trans hR.symm
    .
      have h_k_le_a : k + 2 ≤ a_val := by
        exact imo_2025_p3_6_5 a a_val rfl ha ha_0 k rfl hk_ineq2 hk_dvd
      have ⟨d, hd⟩ : ∃ d, b_val = 2 * d := by
        have h_dvd : 2 ∣ b_val := Nat.dvd_of_mod_eq_zero hb_even
        rcases h_dvd with ⟨v, hv⟩
        exact ⟨v, hv⟩
      let X := a_val - (k + 2)
      have hX : a_val = k + 2 + X := by omega
      have h_div1 : 2 ^ (k + 2) ∣ b_val ^ a_val := by
        have h_eq : b_val ^ a_val = 2 ^ (k + 2) * (2 ^ X * d ^ a_val) := by
          exact imo_2025_p3_6_6 b_val a_val k X d hd hX
        rw [h_eq]
        exact ⟨2 ^ X * d ^ a_val, rfl⟩
      have hFb_even : F_val b_val % 2 = 0 := by
        have h_mod : F_val b_val % 2 = b_val % 2 := F_val_parity b_val hb
        omega
      have ⟨E, hE⟩ : ∃ E, F_val b_val = 2 * E := by
        have h_dvd : 2 ∣ F_val b_val := Nat.dvd_of_mod_eq_zero hFb_even
        rcases h_dvd with ⟨v, hv⟩
        exact ⟨v, hv⟩
      have h_RHS : 2 ^ (k + 2) ∣ F_val b_val ^ (2 ^ (k + 2)) := by
        let Y := 2 ^ (k + 2) - (k + 2)
        have hY : 2 ^ (k + 2) = k + 2 + Y := by
          have hk_bound : k + 2 ≤ 2 ^ (k + 2) := by exact imo_2025_p3_6_7 k
          omega
        have h_eq : F_val b_val ^ (2 ^ (k + 2)) = 2 ^ (k + 2) * (2 ^ Y * E ^ (2 ^ (k + 2))) := by
          exact imo_2025_p3_6_8 F_val b_val k E Y hE rfl hY
        rw [h_eq]
        exact ⟨2 ^ Y * E ^ (2 ^ (k + 2)), rfl⟩
      have hL2 : b_val ^ a_val % 2 ^ (k + 2) = 0 := Nat.mod_eq_zero_of_dvd h_div1
      have hR2 : F_val b_val ^ (2 ^ (k + 2)) % 2 ^ (k + 2) = 0 := Nat.mod_eq_zero_of_dvd h_RHS
      rw [Nat.ModEq, hL2, hR2]

lemma imo_2025_p3_5 (f : ℕ+ → ℕ+) (h_exists : ∀ (p : ℕ+), Nat.Prime (p : ℕ) → (p : ℕ) % (2 : ℕ) = (1 : ℕ) → (f p : ℕ) ≤ (1 : ℕ)) :
  ∀ (p : ℕ+), Nat.Prime (p : ℕ) → (p : ℕ) % (2 : ℕ) = (1 : ℕ) → (f p : ℕ) = (1 : ℕ) := by
  intro p
  intro H1
  intro H2
  have step5 : Nat.Prime (p : ℕ) → (p : ℕ) % (2 : ℕ) = (1 : ℕ) → (f p : ℕ) ≤ (1 : ℕ) := h_exists p
  have step6 : (p : ℕ) % (2 : ℕ) = (1 : ℕ) → (f p : ℕ) ≤ (1 : ℕ) := step5 H1
  have step7 : (f p : ℕ) ≤ (1 : ℕ) := step6 H2
  have step8_eval : ℕ+ := f p
  have step9 : ∀ (x : ℕ+), (0 : ℕ) < (x : ℕ) := fun x => by exact x.property
  have step10 : ∀ (x : ℕ+), (1 : ℕ) ≤ (x : ℕ) := fun x => by exact step9 x
  have step11 : (1 : ℕ) ≤ (f p : ℕ) := by exact step10 (f p)
  have step12 : ∀ (a b : ℕ), a ≤ b → b ≤ a → a = b := @Nat.le_antisymm
  have step13 : (f p : ℕ) = (1 : ℕ) := step12 (f p : ℕ) (1 : ℕ) step7 step11
  exact step13

lemma imo_2025_p3_1 (f : ℕ+ → ℕ+)
  (hBonza : ∀ (a b : ℕ+), (b : ℕ) ^ (a : ℕ) ≡ (f b : ℕ) ^ (f a : ℕ) [MOD (f a : ℕ)])
  (step1 : f (1 : ℕ+) = (1 : ℕ+)) :
  ∀ (p a : ℕ+), Nat.Prime (p : ℕ) → (p : ℕ) ∣ (f a : ℕ) → (p : ℕ) ∣ (a : ℕ) :=
by
  intro p a hp hdvd
  have h2 : (a : ℕ) ^ (a : ℕ) ≡ (f a : ℕ) ^ (f a : ℕ) [MOD (f a : ℕ)] := hBonza a a
  have h3 : (f a : ℕ) ∣ (f a : ℕ) ^ (f a : ℕ) := by
    let k := (f a : ℕ) - 1
    have hk : (f a : ℕ) = k + 1 := (Nat.sub_add_cancel (f a).2).symm
    have heq : (f a : ℕ) ^ (f a : ℕ) = (f a : ℕ) * (f a : ℕ) ^ k := by
      calc (f a : ℕ) ^ (f a : ℕ) = (f a : ℕ) ^ (k + 1) := by rw [hk]
        _ = (f a : ℕ) ^ k * (f a : ℕ) := rfl
        _ = (f a : ℕ) * (f a : ℕ) ^ k := Nat.mul_comm _ _
    exact ⟨(f a : ℕ) ^ k, heq⟩
  have h4 : (f a : ℕ) ^ (f a : ℕ) ≡ 0 [MOD (f a : ℕ)] := by
    have h_mod : (f a : ℕ) ^ (f a : ℕ) % (f a : ℕ) = 0 := Nat.dvd_iff_mod_eq_zero.mp h3
    have h_zero : 0 % (f a : ℕ) = 0 := rfl
    exact Eq.trans h_mod h_zero.symm
  have h5 : (a : ℕ) ^ (a : ℕ) ≡ 0 [MOD (f a : ℕ)] := by
    have h2_eq : (a : ℕ) ^ (a : ℕ) % (f a : ℕ) = (f a : ℕ) ^ (f a : ℕ) % (f a : ℕ) := h2
    have h4_eq : (f a : ℕ) ^ (f a : ℕ) % (f a : ℕ) = 0 % (f a : ℕ) := h4
    exact Eq.trans h2_eq h4_eq
  have h6 : (f a : ℕ) ∣ (a : ℕ) ^ (a : ℕ) := by
    have h5_eq : (a : ℕ) ^ (a : ℕ) % (f a : ℕ) = 0 % (f a : ℕ) := h5
    have h_zero : 0 % (f a : ℕ) = 0 := rfl
    have h_mod_zero : (a : ℕ) ^ (a : ℕ) % (f a : ℕ) = 0 := Eq.trans h5_eq h_zero
    exact Nat.dvd_iff_mod_eq_zero.mpr h_mod_zero
  have h7 : (p : ℕ) ∣ (a : ℕ) ^ (a : ℕ) := Nat.dvd_trans hdvd h6
  have h8 : (p : ℕ) ∣ (a : ℕ) := hp.dvd_of_dvd_pow h7
  exact h8

lemma imo_2025_p3_4_0 :
  ∀ n > (0 : ℕ), (∀ (q : ℕ), Nat.Prime q → q % (2 : ℕ) = (1 : ℕ) → ¬q ∣ n) → ∃ (k : ℕ), n = (2 : ℕ) ^ k := by
  intro n
  refine Nat.strong_induction_on n (fun x ih hx h_div => ?_)
  by_cases h_eq : x = 1
  ·
    subst h_eq
    exact ⟨0, rfl⟩
  ·
    have h_prime : Nat.Prime x.minFac := Nat.minFac_prime h_eq
    have h2_or_odd := Nat.Prime.eq_two_or_odd h_prime
    have h_not_odd : x.minFac % 2 ≠ 1 := by
      intro hc
      exact h_div x.minFac h_prime hc (Nat.minFac_dvd x)
    have h_minFac_eq : x.minFac = 2 := by omega
    have h2_dvd : 2 ∣ x := by
      rw [← h_minFac_eq]
      exact Nat.minFac_dvd x
    rcases h2_dvd with ⟨m, hm_eq⟩
    have hm1 : m > 0 := by omega
    have hm2 : m < x := by omega
    have h_div_m : ∀ q, Nat.Prime q → q % 2 = 1 → ¬q ∣ m := by
      intro q hq hq2 hqdvd
      have h_mul : q ∣ x := by
        rw [hm_eq]
        exact dvd_mul_of_dvd_right hqdvd 2
      exact h_div q hq hq2 h_mul
    have ih_m := ih m hm2 hm1 h_div_m
    rcases ih_m with ⟨k, hk⟩
    use k + 1
    rw [hm_eq, hk]
    ring

lemma imo_2025_p3_4 (f : ℕ+ → ℕ+)
  (hBonza : ∀ (a b : ℕ+), (b : ℕ) ^ (a : ℕ) ≡ (f b : ℕ) ^ (f a : ℕ) [MOD (f a : ℕ)])
  (step1 : f (1 : ℕ+) = (1 : ℕ+))
  (step2 : ∀ (p a : ℕ+), Nat.Prime (p : ℕ) → (p : ℕ) ∣ (f a : ℕ) → (p : ℕ) ∣ (a : ℕ))
  (step3 : ∀ (a : ℕ+), padicValNat (2 : ℕ) (f a : ℕ) ≤ padicValNat (2 : ℕ) (a : ℕ) + (2 : ℕ))
  (step4 : (∃ (p : ℕ+), Nat.Prime (p : ℕ) ∧ (p : ℕ) % (2 : ℕ) = (1 : ℕ) ∧ (f p : ℕ) > (1 : ℕ)) → ∀ (a : ℕ+), f a = a) :
  (∀ (p : ℕ+), Nat.Prime (p : ℕ) → (p : ℕ) % (2 : ℕ) = (1 : ℕ) → (f p : ℕ) = (1 : ℕ)) →
  ∀ (a : ℕ+), ((f a : ℕ) : ℝ) ≤ (4 : ℝ) * ((a : ℕ) : ℝ) := by
  intro Hassump a
  have H_no_odd_prime : ∀ q : ℕ, q.Prime → q % 2 = 1 → ¬ (q ∣ (f a : ℕ)) := by
    intro q hq_prime hq_odd hq_div
    have hq_pos_val : 0 < q := hq_prime.pos
    have step2_eq : (f ⟨q, hq_pos_val⟩ : ℕ) = 1 := Hassump ⟨q, hq_pos_val⟩ hq_prime hq_odd
    have step3_cong : (q ^ (a : ℕ)) ≡ ((f ⟨q, hq_pos_val⟩ : ℕ) ^ (f a : ℕ)) [MOD (f a : ℕ)] := hBonza a ⟨q, hq_pos_val⟩
    have step5_subst : (q ^ (a : ℕ)) ≡ 1 [MOD (f a : ℕ)] := by
      calc (q ^ (a : ℕ)) ≡ (f ⟨q, hq_pos_val⟩ : ℕ) ^ (f a : ℕ) [MOD (f a : ℕ)] := step3_cong
        _ ≡ 1 ^ (f a : ℕ) [MOD (f a : ℕ)] := by rw [step2_eq]
        _ ≡ 1 [MOD (f a : ℕ)] := by rw [Nat.one_pow]
    have h_mod_q : (q ^ (a : ℕ)) ≡ 1 [MOD q] := Nat.ModEq.of_dvd hq_div step5_subst
    have hq_dvd_pow : q ∣ (q ^ (a : ℕ)) := dvd_pow_self q (Nat.ne_of_gt a.2)
    have h_zero : (q ^ (a : ℕ)) ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr hq_dvd_pow
    have h1_eq_0 : 1 ≡ 0 [MOD q] := h_mod_q.symm.trans h_zero
    have step13_div : q ∣ 1 := Nat.modEq_zero_iff_dvd.mp h1_eq_0
    have step14_contra : q ≤ 1 := Nat.le_of_dvd (by decide) step13_div
    have hq_ge_2 : q ≥ 2 := hq_prime.two_le
    omega
  have h_pow2 : ∀ n : ℕ, n > 0 → (∀ q, q.Prime → q % 2 = 1 → ¬ (q ∣ n)) → ∃ k, n = 2 ^ k := by
    exact
      fun (n : ℕ) (a : n > (0 : ℕ))
        (a_1 : ∀ (q : ℕ), Nat.Prime q → q % (2 : ℕ) = (1 : ℕ) → ¬q ∣ n) ↦
      imo_2025_p3_4_0 n a a_1
  have hfa_pos : (f a : ℕ) > 0 := (f a).2
  obtain ⟨k, hk⟩ := h_pow2 (f a : ℕ) hfa_pos H_no_odd_prime
  have step16_18 : (f a : ℕ) = 2 ^ padicValNat 2 (f a : ℕ) := by
    have h_padic : padicValNat 2 (f a : ℕ) = k := by
      rw [hk]
      simp
    rw [h_padic, hk]
  have step19_ineq : padicValNat 2 (f a : ℕ) ≤ padicValNat 2 (a : ℕ) + 2 := step3 a
  have h_bound : (f a : ℕ) ≤ 4 * (a : ℕ) := calc
    (f a : ℕ) = 2 ^ padicValNat 2 (f a : ℕ) := step16_18
    _ ≤ 2 ^ (padicValNat 2 (a : ℕ) + 2) := Nat.pow_le_pow_right (by decide) step19_ineq
    _ = 2 ^ 2 * 2 ^ padicValNat 2 (a : ℕ) := by rw [Nat.pow_add, mul_comm]
    _ = 4 * 2 ^ padicValNat 2 (a : ℕ) := rfl
    _ ≤ 4 * (a : ℕ) := Nat.mul_le_mul_left 4 (Nat.le_of_dvd a.2 pow_padicValNat_dvd)
  exact_mod_cast h_bound

lemma imo_2025_p3_2_13 (k n : ℕ) (Q W : ℤ)
  (h_cancel : (2 : ℤ) ^ (k + (2 : ℕ)) * Q = (2 : ℤ) ^ (k + (2 : ℕ)) * ((2 : ℤ) ^ (n - (k + (2 : ℕ))) * W))
  (h_pow_pos : (2 : ℤ) ^ (k + (2 : ℕ)) ≠ (0 : ℤ)) :
  Q = (2 : ℤ) ^ (n - (k + (2 : ℕ))) * W :=
by
  have step4 : ∀ a b c : ℤ, a * b = a * c ∧ a ≠ (0 : ℤ) → b = c := by
    intro a b c ⟨h_eq, h_neq⟩
    have h_sub : a * b - a * c = (0 : ℤ) := by
      rw [h_eq, sub_self]
    have h_fac : a * (b - c) = (0 : ℤ) := by
      rw [mul_sub]
      exact h_sub
    have h_or : a = (0 : ℤ) ∨ b - c = (0 : ℤ) := mul_eq_zero.mp h_fac
    cases h_or with
    | inl ha => exact False.elim (h_neq ha)
    | inr hbc => exact sub_eq_zero.mp hbc
  have step6 : (2 : ℤ) ^ (k + (2 : ℕ)) * Q = (2 : ℤ) ^ (k + (2 : ℕ)) * ((2 : ℤ) ^ (n - (k + (2 : ℕ))) * W) ∧ (2 : ℤ) ^ (k + (2 : ℕ)) ≠ (0 : ℤ) → Q = (2 : ℤ) ^ (n - (k + (2 : ℕ))) * W :=
    step4 ((2 : ℤ) ^ (k + (2 : ℕ))) Q ((2 : ℤ) ^ (n - (k + (2 : ℕ))) * W)
  have step7 : (2 : ℤ) ^ (k + (2 : ℕ)) * Q = (2 : ℤ) ^ (k + (2 : ℕ)) * ((2 : ℤ) ^ (n - (k + (2 : ℕ))) * W) ∧ (2 : ℤ) ^ (k + (2 : ℕ)) ≠ (0 : ℤ) :=
    And.intro h_cancel h_pow_pos
  have step8 : Q = (2 : ℤ) ^ (n - (k + (2 : ℕ))) * W :=
    step6 step7
  exact step8

lemma imo_2025_p3_2_10 (a : ℕ+) (k c : ℕ) (Q : ℤ)
  (hk_eq : k - (1 : ℕ) + (1 : ℕ) = k)
  (hk3_eq : k - (1 : ℕ) + (3 : ℕ) = k + (2 : ℕ))
  (hQ_pow : (3 : ℤ) ^ ((2 : ℕ) ^ (k - (1 : ℕ) + (1 : ℕ)) * c) - (1 : ℤ) = (2 : ℤ) ^ (k - (1 : ℕ) + (3 : ℕ)) * Q)
  (H_0 : (3 : ℤ) ^ (a : ℕ) - (1 : ℤ) = (3 : ℤ) ^ ((2 : ℕ) ^ k * c) - (1 : ℤ)) :
  (3 : ℤ) ^ (a : ℕ) - (1 : ℤ) = (2 : ℤ) ^ (k + (2 : ℕ)) * Q :=
by
  have h_step8 : (3 : ℤ) ^ ((2 : ℕ) ^ k * c) - (1 : ℤ) = (2 : ℤ) ^ (k + (2 : ℕ)) * Q := by
    rw [hk_eq] at hQ_pow
    rw [hk3_eq] at hQ_pow
    exact hQ_pow
  exact Eq.trans H_0 h_step8

lemma imo_2025_p3_2_9 (j : ℕ) :
  (2 : ℤ) ^ (j + (3 : ℕ)) * (2 : ℤ) = (2 : ℤ) ^ (j + (3 : ℕ) + (1 : ℕ)) :=
by
  have h1 : (2 : ℤ) = (2 : ℤ) ^ (1 : ℕ) :=
    Eq.symm (pow_one (2 : ℤ))
  have h2 : (2 : ℤ) ^ (j + (3 : ℕ)) * (2 : ℤ) = (2 : ℤ) ^ (j + (3 : ℕ)) * (2 : ℤ) ^ (1 : ℕ) :=
    congrArg (fun (x : ℤ) => (2 : ℤ) ^ (j + (3 : ℕ)) * x) h1
  have h3 : (2 : ℤ) ^ (j + (3 : ℕ)) * (2 : ℤ) ^ (1 : ℕ) = (2 : ℤ) ^ (j + (3 : ℕ) + (1 : ℕ)) :=
    Eq.symm (pow_add (2 : ℤ) (j + (3 : ℕ)) (1 : ℕ))
  exact Eq.trans h2 h3

lemma imo_2025_p3_2_8 (j : ℕ) :
  (2 : ℤ) ^ (j + (2 : ℕ)) * (2 : ℤ) = (2 : ℤ) ^ (j + (3 : ℕ)) :=
by
  have step5 : (2 : ℕ) + 1 = 3 := rfl
  calc
    (2 : ℤ) ^ (j + (2 : ℕ)) * (2 : ℤ)
      = (2 : ℤ) ^ (j + (2 : ℕ)) * (2 : ℤ) ^ 1 := by rw [pow_one]
    _ = (2 : ℤ) ^ (j + (2 : ℕ) + 1)           := by rw [← pow_add]
    _ = (2 : ℤ) ^ (j + ((2 : ℕ) + 1))         := by rw [add_assoc]
    _ = (2 : ℤ) ^ (j + (3 : ℕ))               := by rw [step5]

lemma imo_2025_p3_2_7 (d_c : ℕ) :
  ∃ (A_1 : ℤ), (81 : ℤ) ^ d_c - (1 : ℤ) = (16 : ℤ) * A_1 :=
by
  have step1 : (81 : ℤ) = 16 * 5 + 1 := by norm_num
  have step2 : (81 : ℤ) ^ d_c - (1 : ℤ) = (16 * 5 + 1 : ℤ) ^ d_c - (1 : ℤ) := by
    rw [step1]
  have step3 : ∃ A_x : ℤ, (16 * 5 + 1 : ℤ) ^ d_c = 16 * A_x + 1 := by
    clear step2
    induction' d_c with d ih
    .
      use 0
      ring
    .
      obtain ⟨A_d, hA_d⟩ := ih
      use 16 * 5 * A_d + A_d + 5
      rw [pow_succ, hA_d]
      ring
  obtain ⟨A_x, hA_x⟩ := step3
  have step4 : (16 * 5 + 1 : ℤ) ^ d_c - (1 : ℤ) = 16 * A_x := by
    rw [hA_x]
    ring
  use A_x
  rw [step2, step4]

lemma imo_2025_p3_2_6 (a : ℕ+) (w_1 : ℤ)
  (eq_base8 : ((3 : ℕ) : ℤ) ^ (a : ℕ) - (1 : ℤ) = (8 : ℤ) * ((3 : ℤ) * w_1) + (2 : ℤ))
  (v_1 : ℤ)
  (hv_1 : ((3 : ℕ) : ℤ) ^ (a : ℕ) - (1 : ℤ) = (8 : ℤ) * v_1) :
  (2 : ℤ) = (8 : ℤ) * (v_1 - (3 : ℤ) * w_1) :=
by
  have h6 : (8 : ℤ) * v_1 = ((3 : ℕ) : ℤ) ^ (a : ℕ) - (1 : ℤ) := hv_1.symm
  have h7 : (8 : ℤ) * v_1 = (8 : ℤ) * ((3 : ℤ) * w_1) + (2 : ℤ) := Eq.trans h6 eq_base8
  have h8 : (8 : ℤ) * v_1 - (8 : ℤ) * ((3 : ℤ) * w_1) = ((8 : ℤ) * ((3 : ℤ) * w_1) + (2 : ℤ)) - (8 : ℤ) * ((3 : ℤ) * w_1) :=
    congrArg (fun (x : ℤ) => x - (8 : ℤ) * ((3 : ℤ) * w_1)) h7
  have h9 : (8 : ℤ) * ((3 : ℤ) * w_1) + (2 : ℤ) = (2 : ℤ) + (8 : ℤ) * ((3 : ℤ) * w_1) := by
    rw [add_comm]
  have h10 : (8 : ℤ) * v_1 - (8 : ℤ) * ((3 : ℤ) * w_1) = ((2 : ℤ) + (8 : ℤ) * ((3 : ℤ) * w_1)) - (8 : ℤ) * ((3 : ℤ) * w_1) := by
    rw [h9] at h8
    exact h8
  have h11 : ((2 : ℤ) + (8 : ℤ) * ((3 : ℤ) * w_1)) - (8 : ℤ) * ((3 : ℤ) * w_1) = (2 : ℤ) + ((8 : ℤ) * ((3 : ℤ) * w_1) - (8 : ℤ) * ((3 : ℤ) * w_1)) := by
    rw [add_sub_assoc]
  have h12 : (8 : ℤ) * ((3 : ℤ) * w_1) - (8 : ℤ) * ((3 : ℤ) * w_1) = (0 : ℤ) := by
    rw [sub_self]
  have h13 : ((2 : ℤ) + (8 : ℤ) * ((3 : ℤ) * w_1)) - (8 : ℤ) * ((3 : ℤ) * w_1) = (2 : ℤ) + (0 : ℤ) := by
    rw [h11, h12]
  have h14 : (2 : ℤ) + (0 : ℤ) = (2 : ℤ) := by
    rw [add_zero]
  have h15 : (8 : ℤ) * v_1 - (8 : ℤ) * ((3 : ℤ) * w_1) = (2 : ℤ) := by
    rw [h10, h13, h14]
  have h16 : (8 : ℤ) * (v_1 - (3 : ℤ) * w_1) = (2 : ℤ) := by
    rw [mul_sub]
    exact h15
  have h17 : (2 : ℤ) = (8 : ℤ) * (v_1 - (3 : ℤ) * w_1) := h16.symm
  exact h17

lemma imo_2025_p3_2_5 (n : ℕ) (hn2 : (2 : ℕ) < n) (e : n = (3 : ℕ) + (n - (3 : ℕ))) :
  (2 : ℤ) ^ n = (8 : ℤ) * (2 : ℤ) ^ (n - (3 : ℕ)) :=
by
  have step3 : (2 : ℤ) ^ n = (2 : ℤ) ^ ((3 : ℕ) + (n - (3 : ℕ))) :=
    congrArg (fun (x : ℕ) => (2 : ℤ) ^ x) e
  have step4 : ∀ (x : ℤ) (a b : ℕ), x ^ (a + b) = x ^ a * x ^ b := by
    intro x a b
    exact pow_add x a b
  have step5 : (2 : ℤ) ^ ((3 : ℕ) + (n - (3 : ℕ))) = (2 : ℤ) ^ (3 : ℕ) * (2 : ℤ) ^ (n - (3 : ℕ)) := by
    exact step4 (2 : ℤ) (3 : ℕ) (n - (3 : ℕ))
  have step6 : (2 : ℤ) ^ n = (2 : ℤ) ^ (3 : ℕ) * (2 : ℤ) ^ (n - (3 : ℕ)) := by
    rw [step3, step5]
  have step8 : (2 : ℤ) ^ (3 : ℕ) = (8 : ℤ) := by
    norm_num
  have step11 : (2 : ℤ) ^ n = (8 : ℤ) * (2 : ℤ) ^ (n - (3 : ℕ)) := by
    rw [step6, step8]
  exact step11

lemma imo_2025_p3_2_1 (j : ℕ) :
  (2 : ℤ) ^ (j + (3 : ℕ)) * (2 : ℤ) = (2 : ℤ) ^ (j + (1 : ℕ) + (3 : ℕ)) :=
by
  have step1 : (2 : ℤ) = (2 : ℤ) ^ (1 : ℕ) := by
    exact Eq.symm (pow_one (2 : ℤ))
  have step1_eq : (2 : ℤ) ^ (j + (3 : ℕ)) * (2 : ℤ) = (2 : ℤ) ^ (j + (3 : ℕ)) * (2 : ℤ) ^ (1 : ℕ) := by
    exact congrArg (fun (x : ℤ) => (2 : ℤ) ^ (j + (3 : ℕ)) * x) step1
  have step2_eq : (2 : ℤ) ^ (j + (3 : ℕ)) * (2 : ℤ) ^ (1 : ℕ) = (2 : ℤ) ^ (j + (3 : ℕ) + (1 : ℕ)) := by
    rw [← pow_add]
  have step2 : (2 : ℤ) ^ (j + (3 : ℕ)) * (2 : ℤ) = (2 : ℤ) ^ (j + (3 : ℕ) + (1 : ℕ)) := by
    exact Eq.trans step1_eq step2_eq
  have step3_exp : j + (3 : ℕ) + (1 : ℕ) = j + (1 : ℕ) + (3 : ℕ) := by
    have h1 : j + (3 : ℕ) + (1 : ℕ) = j + ((3 : ℕ) + (1 : ℕ)) :=
      add_assoc j (3 : ℕ) (1 : ℕ)
    have h2 : (3 : ℕ) + (1 : ℕ) = (1 : ℕ) + (3 : ℕ) :=
      add_comm (3 : ℕ) (1 : ℕ)
    have h3 : j + ((1 : ℕ) + (3 : ℕ)) = j + (1 : ℕ) + (3 : ℕ) :=
      Eq.symm (add_assoc j (1 : ℕ) (3 : ℕ))
    calc j + (3 : ℕ) + (1 : ℕ)
      _ = j + ((3 : ℕ) + (1 : ℕ)) := h1
      _ = j + ((1 : ℕ) + (3 : ℕ)) := congrArg (fun x => j + x) h2
      _ = j + (1 : ℕ) + (3 : ℕ) := h3
  have step3 : (2 : ℤ) ^ (j + (3 : ℕ) + (1 : ℕ)) = (2 : ℤ) ^ (j + (1 : ℕ) + (3 : ℕ)) := by
    exact congrArg (fun (x : ℕ) => (2 : ℤ) ^ x) step3_exp
  exact Eq.trans step2 step3

lemma imo_2025_p3_2_14 (k n : ℕ) (W Q : ℤ) (h_gt : k + (2 : ℕ) < n)
  (h_Q_val : Q = (2 : ℤ) ^ (n - (k + (2 : ℕ))) * W) :
  (2 : ℤ) ∣ Q :=
by
  let m : ℕ := n - (k + (2 : ℕ))
  have h3 : Q = (2 : ℤ) ^ m * W := h_Q_val
  have h4 : n - (k + (2 : ℕ)) > 0 := by omega
  have h5_0 : m > 0 := h4
  have h5 : m ≥ 1 := h5_0
  let p : ℕ := m - 1
  have h7 : m = p + 1 := by omega
  have h8 : Q = (2 : ℤ) ^ (p + 1) * W := by
    rw [h7] at h3
    exact h3
  have h9_1 : (2 : ℤ) ^ (p + 1) = (2 : ℤ) ^ p * (2 : ℤ) ^ 1 := by rw [pow_add]
  have h9_2 : (2 : ℤ) ^ (p + 1) = (2 : ℤ) ^ 1 * (2 : ℤ) ^ p := by
    rw [h9_1, mul_comm]
  have h10 : (2 : ℤ) ^ 1 = (2 : ℤ) := by rw [pow_one]
  have h10_1 : (2 : ℤ) ^ (p + 1) = (2 : ℤ) * (2 : ℤ) ^ p := by
    rw [h9_2, h10]
  have h11 : Q = ((2 : ℤ) * (2 : ℤ) ^ p) * W := by
    rw [h10_1] at h8
    exact h8
  have h12 : Q = (2 : ℤ) * ((2 : ℤ) ^ p * W) := by
    rw [mul_assoc] at h11
    exact h11
  let K : ℤ := (2 : ℤ) ^ p * W
  have h14 : Q = (2 : ℤ) * K := h12
  exact ⟨K, h14⟩

lemma imo_2025_p3_2_12 (k n : ℕ) (Q W : ℤ)
  (hdnd : (2 : ℤ) ^ n = (2 : ℤ) ^ (k + (2 : ℕ)) * (2 : ℤ) ^ (n - (k + (2 : ℕ))))
  (hW : (2 : ℤ) ^ (k + (2 : ℕ)) * Q = (2 : ℤ) ^ n * W) :
  (2 : ℤ) ^ (k + (2 : ℕ)) * Q = (2 : ℤ) ^ (k + (2 : ℕ)) * ((2 : ℤ) ^ (n - (k + (2 : ℕ))) * W) :=
by
  have step1 : (2 : ℤ) ^ (k + (2 : ℕ)) * Q = (2 : ℤ) ^ (k + (2 : ℕ)) * Q := rfl
  have step2 : (2 : ℤ) ^ (k + (2 : ℕ)) * Q = (2 : ℤ) ^ n * W := hW
  have step3 : (2 : ℤ) ^ n * W = ((2 : ℤ) ^ (k + (2 : ℕ)) * (2 : ℤ) ^ (n - (k + (2 : ℕ)))) * W := by
    rw [hdnd]
  have step4 : (2 : ℤ) ^ (k + (2 : ℕ)) * Q = ((2 : ℤ) ^ (k + (2 : ℕ)) * (2 : ℤ) ^ (n - (k + (2 : ℕ)))) * W :=
    Eq.trans step2 step3
  have step5 : ∀ A B C : ℤ, (A * B) * C = A * (B * C) :=
    fun A B C => mul_assoc A B C
  have step6 : ((2 : ℤ) ^ (k + (2 : ℕ)) * (2 : ℤ) ^ (n - (k + (2 : ℕ)))) * W = (2 : ℤ) ^ (k + (2 : ℕ)) * ((2 : ℤ) ^ (n - (k + (2 : ℕ))) * W) :=
    step5 ((2 : ℤ) ^ (k + (2 : ℕ))) ((2 : ℤ) ^ (n - (k + (2 : ℕ)))) W
  have step7 : (2 : ℤ) ^ (k + (2 : ℕ)) * Q = (2 : ℤ) ^ (k + (2 : ℕ)) * ((2 : ℤ) ^ (n - (k + (2 : ℕ))) * W) :=
    Eq.trans step4 step6
  exact step7

lemma imo_2025_p3_2_11 (k n : ℕ) (h_gt : k + (2 : ℕ) < n) (h_eq_n : n = k + (2 : ℕ) + (n - (k + (2 : ℕ)))) :
  (2 : ℤ) ^ n = (2 : ℤ) ^ (k + (2 : ℕ)) * (2 : ℤ) ^ (n - (k + (2 : ℕ))) :=
by
  have step3 : (2 : ℤ) ^ n = (2 : ℤ) ^ (k + (2 : ℕ) + (n - (k + (2 : ℕ)))) :=
    congrArg (fun x => (2 : ℤ) ^ x) h_eq_n
  have step4 : ∀ (a : ℤ) (b c : ℕ), a ^ (b + c) = a ^ b * a ^ c := by
    intro a b c
    exact pow_add a b c
  have step5 : (2 : ℤ) ^ (k + (2 : ℕ) + (n - (k + (2 : ℕ)))) = (2 : ℤ) ^ (k + (2 : ℕ)) * (2 : ℤ) ^ (n - (k + (2 : ℕ))) :=
    step4 (2 : ℤ) (k + (2 : ℕ)) (n - (k + (2 : ℕ)))
  exact Eq.trans step3 step5

lemma imo_2025_p3_2_2 (n x : ℕ) (hn_eq1 : n - (1 : ℕ) + (1 : ℕ) = n) :
  (x : ℤ) ^ (2 : ℕ) ^ n - (1 : ℤ) = (x : ℤ) ^ (2 : ℕ) ^ (n - (1 : ℕ) + (1 : ℕ)) - (1 : ℤ) :=
by
  have step2 : n = n - (1 : ℕ) + (1 : ℕ) := hn_eq1.symm
  let f : ℕ → ℕ := fun z => (2 : ℕ) ^ z
  have step4 : (2 : ℕ) ^ n = (2 : ℕ) ^ (n - (1 : ℕ) + (1 : ℕ)) := congrArg f step2
  let g : ℕ → ℤ := fun y => (x : ℤ) ^ y
  have step6 : (x : ℤ) ^ (2 : ℕ) ^ n = (x : ℤ) ^ (2 : ℕ) ^ (n - (1 : ℕ) + (1 : ℕ)) := congrArg g step4
  let h : ℤ → ℤ := fun a => a - (1 : ℤ)
  have step8 : (x : ℤ) ^ (2 : ℕ) ^ n - (1 : ℤ) = (x : ℤ) ^ (2 : ℕ) ^ (n - (1 : ℕ) + (1 : ℕ)) - (1 : ℤ) := congrArg h step6
  exact step8

lemma imo_2025_p3_2_4 (d_c : ℕ) :
  ∃ (A_1 : ℤ), (9 : ℤ) ^ d_c - (1 : ℤ) = (8 : ℤ) * A_1 :=
by
  have factor_thm : ∃ (A : ℤ), (9:ℤ)^d_c - (1:ℤ) = ((9:ℤ) - (1:ℤ)) * A := by
    induction d_c with
    | zero =>
      use 0
      ring
    | succ d ih =>
      obtain ⟨S, hS⟩ := ih
      use (9:ℤ) * S + (1:ℤ)
      calc
        (9:ℤ)^(d + 1) - (1:ℤ) = (9:ℤ) * (9:ℤ)^d - (1:ℤ) := by ring
        _ = (9:ℤ) * (((9:ℤ) - (1:ℤ)) * S + (1:ℤ)) - (1:ℤ) := by
          have h_sub : (9:ℤ)^d = ((9:ℤ) - (1:ℤ)) * S + (1:ℤ) := by linarith [hS]
          rw [h_sub]
        _ = ((9:ℤ) - (1:ℤ)) * ((9:ℤ) * S + (1:ℤ)) := by ring
  obtain ⟨A_1, hA_1⟩ := factor_thm
  have h_simp : (9:ℤ) - (1:ℤ) = (8:ℤ) := by ring
  use A_1
  calc
    (9:ℤ) ^ d_c - (1:ℤ) = ((9:ℤ) - (1:ℤ)) * A_1 := hA_1
    _ = (8:ℤ) * A_1 := by rw [h_simp]

lemma imo_2025_p3_2_3 (n : ℕ) (hn_eq3 : n - (1 : ℕ) + (3 : ℕ) = n + (2 : ℕ)) (A_z : ℤ) :
  (2 : ℤ) ^ (n - (1 : ℕ) + (3 : ℕ)) * A_z = (2 : ℤ) ^ (n + (2 : ℕ)) * A_z :=
by
  have h1 : n - (1 : ℕ) + (3 : ℕ) = n + (2 : ℕ) :=
    hn_eq3
  have h2 : (2 : ℤ) ^ (n - (1 : ℕ) + (3 : ℕ)) = (2 : ℤ) ^ (n + (2 : ℕ)) :=
    congrArg (fun (x : ℕ) => (2 : ℤ) ^ x) h1
  have h3 : (2 : ℤ) ^ (n - (1 : ℕ) + (3 : ℕ)) * A_z = (2 : ℤ) ^ (n + (2 : ℕ)) * A_z :=
    congrArg (fun (x : ℤ) => x * A_z) h2
  exact h3

lemma imo_2025_p3_2_0 (j : ℕ) :
  (2 : ℤ) ^ (j + (2 : ℕ)) * (2 : ℤ) = (2 : ℤ) ^ (j + (3 : ℕ)) :=
by
  have step2 : (2 : ℤ) ^ (j + (2 : ℕ)) * (2 : ℤ) = (2 : ℤ) ^ (j + (2 : ℕ)) * (2 : ℤ) ^ (1 : ℕ) := by
    exact congrArg (fun x => (2 : ℤ) ^ (j + (2 : ℕ)) * x) (pow_one (2 : ℤ)).symm
  have step3 : (2 : ℤ) ^ (j + (2 : ℕ)) * (2 : ℤ) ^ (1 : ℕ) = (2 : ℤ) ^ (j + (2 : ℕ) + (1 : ℕ)) := by
    exact (pow_add (2 : ℤ) (j + (2 : ℕ)) (1 : ℕ)).symm
  have step4 : (2 : ℤ) ^ (j + (2 : ℕ) + (1 : ℕ)) = (2 : ℤ) ^ (j + ((2 : ℕ) + (1 : ℕ))) := by
    exact congrArg (fun x => (2 : ℤ) ^ x) (add_assoc j (2 : ℕ) (1 : ℕ))
  have step5 : (2 : ℤ) ^ (j + ((2 : ℕ) + (1 : ℕ))) = (2 : ℤ) ^ (j + (3 : ℕ)) := by
    rfl
  calc
    (2 : ℤ) ^ (j + (2 : ℕ)) * (2 : ℤ)
      = (2 : ℤ) ^ (j + (2 : ℕ)) * (2 : ℤ) ^ (1 : ℕ) := step2
    _ = (2 : ℤ) ^ (j + (2 : ℕ) + (1 : ℕ)) := step3
    _ = (2 : ℤ) ^ (j + ((2 : ℕ) + (1 : ℕ))) := step4
    _ = (2 : ℤ) ^ (j + (3 : ℕ)) := step5

lemma imo_2025_p3_2 (f : ℕ+ → ℕ+)
  (hBonza : ∀ (a b : ℕ+), (b : ℕ) ^ (a : ℕ) ≡ (f b : ℕ) ^ (f a : ℕ) [MOD (f a : ℕ)])
  (step1 : f (1 : ℕ+) = (1 : ℕ+))
  (step2 : ∀ (p a : ℕ+), Nat.Prime (p : ℕ) → (p : ℕ) ∣ (f a : ℕ) → (p : ℕ) ∣ (a : ℕ)) :
  ∀ (a : ℕ+), padicValNat (2 : ℕ) (f a : ℕ) ≤ padicValNat (2 : ℕ) (a : ℕ) + (2 : ℕ) := by
  intro a
  let k := padicValNat 2 (a : ℕ)
  let n := padicValNat 2 (f a : ℕ)
  have ha_pos : (a : ℕ) > 0 := a.2
  have hfa_pos : (f a : ℕ) > 0 := (f a).2
  by_cases hn2 : n ≤ 2
  .
    omega
  .
    push_neg at hn2
    have hf3_odd : ¬ (2 : ℕ) ∣ (f (3 : ℕ+) : ℕ) := by
      intro h_dvd
      have h_div := step2 (2 : ℕ+) (3 : ℕ+) (by decide) h_dvd
      revert h_div
      decide
    have hdvd_f_sub : ((f a:ℕ):ℤ) ∣ ((3:ℕ)^(a:ℕ):ℤ) - ((f (3:ℕ+):ℕ)^(f a:ℕ):ℤ) := by
      have h1 : (3:ℕ)^(a:ℕ) = (f a:ℕ) * ((3:ℕ)^(a:ℕ) / (f a:ℕ)) + (3:ℕ)^(a:ℕ) % (f a:ℕ) := (Nat.div_add_mod _ _).symm
      have h2 : (f (3:ℕ+):ℕ)^(f a:ℕ) = (f a:ℕ) * ((f (3:ℕ+):ℕ)^(f a:ℕ) / (f a:ℕ)) + (f (3:ℕ+):ℕ)^(f a:ℕ) % (f a:ℕ) := (Nat.div_add_mod _ _).symm
      have h3 : (3:ℕ)^(a:ℕ) % (f a:ℕ) = (f (3:ℕ+):ℕ)^(f a:ℕ) % (f a:ℕ) := hBonza a (3:ℕ+)
      have e1 : ((3:ℕ)^(a:ℕ):ℤ) = ((f a:ℕ):ℤ) * (((3:ℕ)^(a:ℕ) / (f a:ℕ):ℕ):ℤ) + (((3:ℕ)^(a:ℕ) % (f a:ℕ):ℕ):ℤ) := by exact_mod_cast h1
      have e2 : ((f (3:ℕ+):ℕ)^(f a:ℕ):ℤ) = ((f a:ℕ):ℤ) * (((f (3:ℕ+):ℕ)^(f a:ℕ) / (f a:ℕ):ℕ):ℤ) + (((f (3:ℕ+):ℕ)^(f a:ℕ) % (f a:ℕ):ℕ):ℤ) := by exact_mod_cast h2
      have e3_c : (((3:ℕ)^(a:ℕ) % (f a:ℕ):ℕ):ℤ) = (((f (3:ℕ+):ℕ)^(f a:ℕ) % (f a:ℕ):ℕ):ℤ) := by rw [h3]
      use (((3:ℕ)^(a:ℕ) / (f a:ℕ):ℕ):ℤ) - (((f (3:ℕ+):ℕ)^(f a:ℕ) / (f a:ℕ):ℕ):ℤ)
      calc ((3:ℕ)^(a:ℕ):ℤ) - ((f (3:ℕ+):ℕ)^(f a:ℕ):ℤ)
        = (((f a:ℕ):ℤ) * (((3:ℕ)^(a:ℕ) / (f a:ℕ):ℕ):ℤ) + (((3:ℕ)^(a:ℕ) % (f a:ℕ):ℕ):ℤ)) - (((f a:ℕ):ℤ) * (((f (3:ℕ+):ℕ)^(f a:ℕ) / (f a:ℕ):ℕ):ℤ) + (((f (3:ℕ+):ℕ)^(f a:ℕ) % (f a:ℕ):ℕ):ℤ)) := by rw [e1, e2]
        _ = ((f a:ℕ):ℤ) * ((((3:ℕ)^(a:ℕ) / (f a:ℕ):ℕ):ℤ) - (((f (3:ℕ+):ℕ)^(f a:ℕ) / (f a:ℕ):ℕ):ℤ)) + ((((3:ℕ)^(a:ℕ) % (f a:ℕ):ℕ):ℤ) - (((f (3:ℕ+):ℕ)^(f a:ℕ) % (f a:ℕ):ℕ):ℤ)) := by ring
        _ = ((f a:ℕ):ℤ) * ((((3:ℕ)^(a:ℕ) / (f a:ℕ):ℕ):ℤ) - (((f (3:ℕ+):ℕ)^(f a:ℕ) / (f a:ℕ):ℕ):ℤ)) := by rw [e3_c, sub_self, add_zero]
    have hdvd_f_iff : (2:ℕ)^n ∣ (f a : ℕ) ↔ (f a : ℕ) = 0 ∨ n ≤ padicValNat 2 (f a : ℕ) := padicValNat_dvd_iff n (f a : ℕ)
    have hdvd_f : (2:ℕ)^n ∣ (f a : ℕ) := by
      apply hdvd_f_iff.mpr
      right
      exact le_refl n
    rcases hdvd_f with ⟨q_nat, hq_nat⟩
    let x := (f (3 : ℕ+) : ℕ)^q_nat
    have hx_even : ¬ 2 ∣ x := by
      intro h_dvd
      have hf3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h_dvd
      exact hf3_odd hf3
    have h_mod_x : x % 2 = 1 := by
      by_contra! h_neq
      have h_eq0 : x % 2 = 0 := by omega
      have h_dvd : 2 ∣ x := by use x / 2; omega
      exact hx_even h_dvd
    have h_odd_x : ∃ y : ℕ, (x:ℤ) = 2 * (y:ℤ) + 1 := by
      use x / 2
      have h_div : x = 2 * (x / 2) + x % 2 := (Nat.div_add_mod x 2).symm
      have h_mod_2 : x % 2 = 1 := h_mod_x
      have h_nat : x = 2 * (x / 2) + 1 := by omega
      exact_mod_cast h_nat
    have claim1 : ∀ m : ℕ, ∃ A : ℤ, (x:ℤ)^(2^(m+1)) - 1 = (2:ℤ)^(m+3) * A := by
      intro m
      induction m with
      | zero =>
         rcases h_odd_x with ⟨y, hy⟩
         have hy2 : ∃ k_z : ℤ, (y:ℤ) * ((y:ℤ) + 1) = 2 * k_z := by
           by_cases hy_even : y % 2 = 0
           .
             use (y / 2 : ℕ) * (y + 1 : ℕ)
             have h1 : y = 2 * (y / 2) := by omega
             have hz : (y:ℤ) = 2 * (y / 2 : ℕ) := by exact_mod_cast h1
             calc (y:ℤ) * ((y:ℤ) + 1) = (2 * (y / 2 : ℕ)) * ((y:ℤ) + 1) := by rw [hz]
               _ = 2 * ((y / 2 : ℕ) * ((y:ℤ) + 1)) := by ring
           .
             use (y:ℤ) * ((y + 1) / 2 : ℕ)
             have h1 : y + 1 = 2 * ((y + 1) / 2) := by omega
             have hz : (y:ℤ) + 1 = 2 * ((y + 1) / 2 : ℕ) := by exact_mod_cast h1
             calc (y:ℤ) * ((y:ℤ) + 1) = (y:ℤ) * (2 * ((y + 1) / 2 : ℕ)) := by rw [hz]
               _ = 2 * ((y:ℤ) * ((y + 1) / 2 : ℕ)) := by ring
         rcases hy2 with ⟨k_z, hk_z⟩
         use k_z
         calc (x:ℤ)^(2^(0+1)) - 1 = (x:ℤ)^2 - 1 := rfl
           _ = (2 * (y:ℤ) + 1)^2 - 1 := by rw [hy]
           _ = 4 * ((y:ℤ) * ((y:ℤ) + 1)) := by ring
           _ = 4 * (2 * k_z) := by rw [hk_z]
           _ = (2:ℤ)^(0+3) * k_z := by
              have h8 : (2:ℤ)^(0+3) = 8 := by norm_num
              rw [h8]; ring
      | succ j ih =>
        rcases ih with ⟨A, hA⟩
        use (2:ℤ)^(j+2) * A * A + A
        have eq1 : (2:ℕ)^(j+1+1) = (2:ℕ)^(j+1) * 2 := by ring
        have h_sq : (x:ℤ)^(2^(j+1+1)) - 1 = ((x:ℤ)^(2^(j+1)) - 1) * ((x:ℤ)^(2^(j+1)) + 1) := by
          calc (x:ℤ)^(2^(j+1+1)) - 1 = (x:ℤ)^(2^(j+1) * 2) - 1 := by rw [eq1]
            _ = ((x:ℤ)^(2^(j+1)))^2 - 1 := by rw [pow_mul]
            _ = ((x:ℤ)^(2^(j+1)) - 1) * ((x:ℤ)^(2^(j+1)) + 1) := by ring
        have h_plus : (x:ℤ)^(2^(j+1)) + 1 = (2:ℤ)^(j+3) * A + 2 := by
          calc (x:ℤ)^(2^(j+1)) + 1 = ((x:ℤ)^(2^(j+1)) - 1) + 2 := by ring
            _ = (2:ℤ)^(j+3) * A + 2 := by rw [hA]
        calc (x:ℤ)^(2^(j+1+1)) - 1 = ((x:ℤ)^(2^(j+1)) - 1) * ((x:ℤ)^(2^(j+1)) + 1) := h_sq
          _ = ((2:ℤ)^(j+3) * A) * ((2:ℤ)^(j+3) * A + 2) := by rw [hA, h_plus]
          _ = ((2:ℤ)^(j+2) * 2 * A) * ((2:ℤ)^(j+2) * 2 * A + 2) := by
             have hp3 : (2:ℤ)^(j+3) = (2:ℤ)^(j+2) * 2 := by
               have hj_eq : j + 3 = j + 2 + 1 := by omega
               rw [hj_eq, pow_add, pow_one]
             rw [hp3]
          _ = (2:ℤ)^(j+2) * 2 * 2 * A * ((2:ℤ)^(j+2) * A + 1) := by ring
          _ = (2:ℤ)^(j+3) * 2 * ((2:ℤ)^(j+2) * A * A + A) := by
             have hp_rev : (2:ℤ)^(j+2) * 2 = (2:ℤ)^(j+3) := by exact rfl
             rw [hp_rev]; ring
          _ = (2:ℤ)^(j+1+3) * ((2:ℤ)^(j+2) * A * A + A) := by
             have hj4 : j + 3 + 1 = j + 1 + 3 := by omega
             have hp4 : (2:ℤ)^(j+3) * 2 = (2:ℤ)^(j+1+3) := by exact rfl
             rw [hp4]
    have h_claim_n := claim1 (n-1)
    have hn_eq1 : (n - 1) + 1 = n := by omega
    have hn_eq3 : (n - 1) + 3 = n + 2 := by omega
    rcases h_claim_n with ⟨A_z, hA_z⟩
    have h_claim_sub : ((2:ℤ)^(n+2)) ∣ ((x:ℤ)^(2^n) - 1) := by
      use A_z
      have H_1 : (x:ℤ)^(2^n) - 1 = (x:ℤ)^(2^((n-1)+1)) - 1 := by
        exact imo_2025_p3_2_2 n x hn_eq1
      have H_2 : (2:ℤ)^((n-1)+3) * A_z = (2:ℤ)^(n+2) * A_z := by
        exact congrFun (congrArg HMul.hMul (congrArg (HPow.hPow (2 : ℤ)) hn_eq3)) A_z
      calc (x:ℤ)^(2^n) - 1 = (x:ℤ)^(2^((n-1)+1)) - 1 := H_1
        _ = (2:ℤ)^((n-1)+3) * A_z := hA_z
        _ = (2:ℤ)^(n+2) * A_z := H_2
    have H_dvd3 : ((2:ℤ)^n) ∣ ((x:ℤ)^(2^n) - 1) := by
       have hd1 : ((2:ℤ)^n) ∣ ((2:ℤ)^(n+2)) := by
         use (2:ℤ)^2
         rw [pow_add]
       exact dvd_trans hd1 h_claim_sub
    have hxq : ((x:ℤ)^(2^n)) = ((f (3:ℕ+):ℕ)^(f a:ℕ) : ℤ) := by
      have h1 : x^(2^n) = (f (3:ℕ+):ℕ)^(f a:ℕ) := by
        calc x^(2^n) = ((f (3:ℕ+):ℕ)^q_nat)^(2^n) := rfl
        _ = (f (3:ℕ+):ℕ)^(q_nat * 2^n) := by rw [←pow_mul]
        _ = (f (3:ℕ+):ℕ)^(2^n * q_nat) := by congr 1; ring
        _ = (f (3:ℕ+):ℕ)^(f a:ℕ) := by congr 1; exact hq_nat.symm
      have h2 : ((x^(2^n) : ℕ) : ℤ) = (((f (3:ℕ+):ℕ)^(f a:ℕ) : ℕ) : ℤ) := by rw [h1]
      exact h2
    have H_step16 : ((2:ℤ)^n) ∣ (((f (3:ℕ+):ℕ)^(f a:ℕ):ℤ) - 1) := by
      rw [←hxq]
      exact H_dvd3
    have hn_dvd_int : ((2:ℤ)^n) ∣ ((f a:ℕ):ℤ) := by
      use (q_nat:ℤ)
      have eqz : ((f a:ℕ):ℤ) = (((2:ℕ)^n * q_nat : ℕ) : ℤ) := by rw [hq_nat]
      calc ((f a:ℕ):ℤ) = (((2:ℕ)^n * q_nat : ℕ) : ℤ) := eqz
        _ = (2:ℤ)^n * (q_nat:ℤ) := by push_cast; rfl
    have H_step17_part1 : ((2:ℤ)^n) ∣ (((3:ℕ)^(a:ℕ):ℤ) - ((f (3:ℕ+):ℕ)^(f a:ℕ):ℤ)) := dvd_trans hn_dvd_int hdvd_f_sub
    have H_step17 : ((2:ℤ)^n) ∣ (((3:ℕ)^(a:ℕ):ℤ) - 1) := by
      have H_sum : (((3:ℕ)^(a:ℕ):ℤ) - 1) = (((3:ℕ)^(a:ℕ):ℤ) - ((f (3:ℕ+):ℕ)^(f a:ℕ):ℤ)) + (((f (3:ℕ+):ℕ)^(f a:ℕ):ℤ) - 1) := by ring
      rw [H_sum]
      exact dvd_add H_step17_part1 H_step16
    have hdvd_a_iff : (2:ℕ)^k ∣ (a : ℕ) ↔ (a : ℕ) = 0 ∨ k ≤ padicValNat 2 (a : ℕ) := padicValNat_dvd_iff k (a : ℕ)
    have hdvd_a : (2:ℕ)^k ∣ (a:ℕ) := by
      apply hdvd_a_iff.mpr
      right
      exact le_refl k
    rcases hdvd_a with ⟨c, hac⟩
    have hc_odd : c % 2 = 1 := by
      by_contra! h_neq
      have hc_even : c % 2 = 0 := by omega
      have hdvd2 : 2 ∣ c := by use c / 2; omega
      rcases hdvd2 with ⟨d, hd_eq⟩
      have hdvd_a2 : (2:ℕ)^(k+1) ∣ (a:ℕ) := by
        use d
        calc (a:ℕ) = (2:ℕ)^k * c := hac
          _ = (2:ℕ)^k * (2 * d) := by rw [hd_eq]
          _ = (2:ℕ)^k * 2 * d := by ring
          _ = (2:ℕ)^(k+1) * d := by rw [pow_add, pow_one]
      have h_iff2 : (2:ℕ)^(k+1) ∣ (a : ℕ) ↔ (a : ℕ) = 0 ∨ k + 1 ≤ padicValNat 2 (a : ℕ) := padicValNat_dvd_iff (k+1) (a : ℕ)
      have h_mp := h_iff2.mp hdvd_a2
      cases h_mp with
      | inl h0 => omega
      | inr h_le => omega
    by_cases hk0 : k = 0
    ·
      have hac0 : (a:ℕ) = c := by
        calc (a:ℕ) = (2:ℕ)^k * c := hac
          _ = (2:ℕ)^0 * c := by rw [hk0]
          _ = 1 * c := rfl
          _ = c := by ring
      have ha_odd : (a:ℕ) % 2 = 1 := by rw [hac0]; exact hc_odd
      have ha_eq_d : ∃ d_c : ℕ, (a:ℕ) = 2 * d_c + 1 := by
        use (a:ℕ) / 2
        have h_div : (a:ℕ) = 2 * ((a:ℕ) / 2) + (a:ℕ) % 2 := (Nat.div_add_mod (a:ℕ) 2).symm
        omega
      rcases ha_eq_d with ⟨d_c, hd_eq⟩
      have eq8 : ∃ A_1 : ℤ, (9:ℤ)^d_c - 1 = 8 * A_1 := by exact imo_2025_p3_2_4 d_c
      rcases eq8 with ⟨w_1, hw_1⟩
      have eq_base8 : ((3:ℕ)^(a:ℕ):ℤ) - 1 = 8 * (3 * w_1) + 2 := by
        calc ((3:ℕ)^(a:ℕ):ℤ) - 1 = (3:ℤ)^(a:ℕ) - 1 := by push_cast; rfl
        _ = (3:ℤ)^(2 * d_c + 1) - 1 := by rw [hd_eq]
        _ = (3:ℤ)^(2 * d_c) * 3 - 1 := by rw [pow_add, pow_one]
        _ = ((3:ℤ)^2)^d_c * 3 - 1 := by rw [←pow_mul]
        _ = (9:ℤ)^d_c * 3 - 1 := by rfl
        _ = ((9:ℤ)^d_c - 1) * 3 + 2 := by ring
        _ = (8 * w_1) * 3 + 2 := by rw [hw_1]
        _ = 8 * (3 * w_1) + 2 := by ring
      have H_8 : ((2:ℤ)^n) = 8 * (2:ℤ)^(n-3) := by
        have e : n = 3 + (n - 3) := by omega
        exact imo_2025_p3_2_5 n hn2 e
      have hdvd_8 : 8 ∣ (((3:ℕ)^(a:ℕ):ℤ) - 1) := by
        rcases H_step17 with ⟨v_1, hv_1⟩
        use (2:ℤ)^(n-3) * v_1
        calc (((3:ℕ)^(a:ℕ):ℤ) - 1) = (2:ℤ)^n * v_1 := hv_1
          _ = (8 * (2:ℤ)^(n-3)) * v_1 := by rw [H_8]
          _ = 8 * ((2:ℤ)^(n-3) * v_1) := by ring
      rcases hdvd_8 with ⟨v_1, hv_1⟩
      have h_contra : 2 = 8 * (v_1 - 3 * w_1) := by
        exact imo_2025_p3_2_6 a w_1 eq_base8 v_1 hv_1
      omega
    ·
      have hk_pos : k ≥ 1 := by omega
      have hdvd_c : ∃ d_c : ℕ, c = 2 * d_c + 1 := by
        use c / 2
        have h_div : c = 2 * (c / 2) + c % 2 := (Nat.div_add_mod c 2).symm
        omega
      rcases hdvd_c with ⟨d_c, hd_c⟩
      have eq16 : ∃ A_1 : ℤ, (81:ℤ)^d_c - 1 = 16 * A_1 := by exact imo_2025_p3_2_7 d_c
      rcases eq16 with ⟨A_1, hA_1⟩
      have eq_base : (3:ℤ)^(2 * c) - 1 = 8 * (18 * A_1 + 1) := by
        calc (3:ℤ)^(2 * c) - 1 = (3:ℤ)^(2 * (2 * d_c + 1)) - 1 := by rw [hd_c]
        _ = (3:ℤ)^(4 * d_c + 2) - 1 := by ring_nf
        _ = (3:ℤ)^(4 * d_c) * (3:ℤ)^2 - 1 := by rw [pow_add]
        _ = ((3:ℤ)^4)^d_c * 9 - 1 := by rw [←pow_mul]; norm_num
        _ = (81:ℤ)^d_c * 9 - 1 := by norm_num
        _ = ((81:ℤ)^d_c - 1) * 9 + 8 := by ring
        _ = (16 * A_1) * 9 + 8 := by rw [hA_1]
        _ = 8 * (18 * A_1 + 1) := by ring
      have h_not_dvd_2 : ¬ 2 ∣ (18 * A_1 + 1) := by
        intro h2
        rcases h2 with ⟨U_1, hU_1⟩
        have h_con : 1 = 2 * (U_1 - 9 * A_1) := by
           calc 1 = (2 * U_1) - (18 * A_1) := by rw [←hU_1]; ring
           _ = 2 * (U_1 - 9 * A_1) := by ring
        omega
      have claim2 : ∀ j : ℕ, ∃ Q : ℤ, (3:ℤ)^(2^(j+1) * c) - 1 = (2:ℤ)^(j+3) * Q ∧ ¬ 2 ∣ Q := by
        intro j
        induction j with
        | zero =>
          use (18 * A_1 + 1)
          constructor
          .
            have hp : 2^(0+1) * c = 2 * c := by ring
            calc (3:ℤ)^(2^(0+1) * c) - 1 = (3:ℤ)^(2 * c) - 1 := by rw [hp]
              _ = 8 * (18 * A_1 + 1) := eq_base
              _ = (2:ℤ)^(0+3) * (18 * A_1 + 1) := by
                 have h8 : (2:ℤ)^(0+3) = 8 := by norm_num
                 rw [h8]
          .
            exact h_not_dvd_2
        | succ j ih =>
          rcases ih with ⟨Q, hQ, hQ_odd⟩
          use Q * ((2:ℤ)^(j+2) * Q + 1)
          constructor
          ·
            have hp_1 : 2^(j+1+1) * c = (2^(j+1) * c) * 2 := by ring
            have h_sq : (3:ℤ)^(2^(j+1+1) * c) - 1 = ((3:ℤ)^(2^(j+1) * c) - 1) * ((3:ℤ)^(2^(j+1) * c) + 1) := by
              calc (3:ℤ)^(2^(j+1+1) * c) - 1 = (3:ℤ)^((2^(j+1) * c) * 2) - 1 := by rw [hp_1]
              _ = ((3:ℤ)^(2^(j+1) * c))^2 - 1 := by rw [pow_mul]
              _ = ((3:ℤ)^(2^(j+1) * c) - 1) * ((3:ℤ)^(2^(j+1) * c) + 1) := by ring
            have h_plus : (3:ℤ)^(2^(j+1) * c) + 1 = (2:ℤ)^(j+3) * Q + 2 := by
              calc (3:ℤ)^(2^(j+1) * c) + 1 = ((3:ℤ)^(2^(j+1) * c) - 1) + 2 := by ring
              _ = (2:ℤ)^(j+3) * Q + 2 := by rw [hQ]
            calc (3:ℤ)^(2^(j+1+1) * c) - 1 = ((3:ℤ)^(2^(j+1) * c) - 1) * ((3:ℤ)^(2^(j+1) * c) + 1) := h_sq
              _ = ((2:ℤ)^(j+3) * Q) * ((2:ℤ)^(j+3) * Q + 2) := by rw [hQ, h_plus]
              _ = ((2:ℤ)^(j+2) * 2 * Q) * ((2:ℤ)^(j+2) * 2 * Q + 2) := by
                 have h_pow1 : (2:ℤ)^(j+3) = (2:ℤ)^(j+2) * 2 := by
                   have hj_eq : j + 3 = j + 2 + 1 := by omega
                   rw [hj_eq, pow_add, pow_one]
                 rw [h_pow1]
              _ = (2:ℤ)^(j+2) * 2 * 2 * Q * ((2:ℤ)^(j+2) * Q + 1) := by ring
              _ = (2:ℤ)^(j+3) * 2 * Q * ((2:ℤ)^(j+2) * Q + 1) := by
                 have h_pow2 : (2:ℤ)^(j+2) * 2 = (2:ℤ)^(j+3) := by exact rfl
                 rw [h_pow2]
              _ = (2:ℤ)^(j+3+1) * (Q * ((2:ℤ)^(j+2) * Q + 1)) := by
                 have h_pow3 : (2:ℤ)^(j+3) * 2 = (2:ℤ)^(j+3+1) := by exact rfl
                 rw [h_pow3]; ring
          .
            intro h2
            rcases h2 with ⟨U_1, hU_1⟩
            have hQ_even : 2 ∣ Q := by
              use U_1 - Q * Q * (2:ℤ)^(j+1)
              calc Q = Q * ((2:ℤ)^(j+2) * Q + 1) - Q * Q * (2:ℤ)^(j+2) := by ring
              _ = 2 * U_1 - Q * Q * ((2:ℤ)^(j+1) * 2) := by
                 rw [hU_1]
                 have h_pow : (2:ℤ)^(j+2) = (2:ℤ)^(j+1) * 2 := by
                    have heq : j + 2 = j + 1 + 1 := by omega
                    rw [heq, pow_add, pow_one]
                 rw [h_pow]
              _ = 2 * (U_1 - Q * Q * (2:ℤ)^(j+1)) := by ring
            exact hQ_odd hQ_even
      have h_claim := claim2 (k - 1)
      have hk_eq : (k - 1) + 1 = k := by omega
      have hk3_eq : (k - 1) + 3 = k + 2 := by omega
      rcases h_claim with ⟨Q, hQ_pow, hQ_odd⟩
      have ha_sub : (3:ℤ)^(a:ℕ) - 1 = (2:ℤ)^(k+2) * Q := by
         have H_0 : (3:ℤ)^(a:ℕ) - 1 = (3:ℤ)^(2^k * c) - 1 := by rw [hac]
         exact imo_2025_p3_2_10 a k c Q hk_eq hk3_eq hQ_pow H_0
      have hdvd_n : (2:ℤ)^n ∣ (2:ℤ)^(k+2) * Q := by
        have e1 : ((3:ℕ)^(a:ℕ):ℤ) - 1 = (3:ℤ)^(a:ℕ) - 1 := by push_cast; rfl
        rw [←ha_sub, ←e1]
        exact H_step17
      have h_n_le : n ≤ k + 2 := by
        by_contra! h_gt
        have h_eq_n : n = k + 2 + (n - (k + 2)) := by omega
        have hdnd : (2:ℤ)^n = (2:ℤ)^(k+2) * (2:ℤ)^(n - (k + 2)) := by
          exact imo_2025_p3_2_11 k n h_gt h_eq_n
        rcases hdvd_n with ⟨W, hW⟩
        have h_cancel : (2:ℤ)^(k+2) * Q = (2:ℤ)^(k+2) * ((2:ℤ)^(n - (k + 2)) * W) := by
          exact imo_2025_p3_2_12 k n Q W hdnd hW
        have h_pow_pos : (2:ℤ)^(k+2) ≠ 0 := by positivity
        have h_Q_val : Q = (2:ℤ)^(n - (k + 2)) * W := by
          exact imo_2025_p3_2_13 k n Q W h_cancel h_pow_pos
        have hdvd_Q : 2 ∣ Q := by exact imo_2025_p3_2_14 k n W Q h_gt h_Q_val
        exact hQ_odd hdvd_Q
      exact h_n_le

lemma imo_2025_p3_7 (F_val : ℕ → ℕ)
  (h_F_val : F_val = fun (n : ℕ) =>
    if n % (2 : ℕ) = (1 : ℕ) then (1 : ℕ)
    else if n % (4 : ℕ) = (2 : ℕ) then (2 : ℕ) else (4 : ℕ) * (2 : ℕ) ^ padicValNat (2 : ℕ) n) :
  F_val (4 : ℕ) = (16 : ℕ) := by
  have h1 : F_val 4 = if 4 % 2 = 1 then 1 else if 4 % 4 = 2 then 2 else 4 * 2 ^ padicValNat 2 4 := by
    rw [h_F_val]
  have h2 : 4 % 2 = 0 := by rfl
  have h3 : ¬(4 % 2 = 1) := by
    rw [h2]
    decide
  have h4 : (if 4 % 2 = 1 then 1 else if 4 % 4 = 2 then 2 else 4 * 2 ^ padicValNat 2 4) =
            (if 4 % 4 = 2 then 2 else 4 * 2 ^ padicValNat 2 4) := by
    rw [if_neg h3]
  have h5 : F_val 4 = if 4 % 4 = 2 then 2 else 4 * 2 ^ padicValNat 2 4 := by
    rw [h1, h4]
  have h6 : 4 % 4 = 0 := by rfl
  have h7 : ¬(4 % 4 = 2) := by
    rw [h6]
    decide
  have h8 : (if 4 % 4 = 2 then 2 else 4 * 2 ^ padicValNat 2 4) =
            (4 * 2 ^ padicValNat 2 4) := by
    rw [if_neg h7]
  have h9 : F_val 4 = 4 * 2 ^ padicValNat 2 4 := by
    rw [h5, h8]
  have h11 : (4 : ℕ) = 2 ^ 2 := by rfl
  have h12 : padicValNat 2 4 = 2 := by
    have h_four : (4 : ℕ) = 2 ^ 2 := by rfl
    rw [h_four]
    have hp : Nat.Prime 2 := Nat.prime_two
    haveI : Fact (Nat.Prime 2) := ⟨hp⟩
    exact padicValNat.prime_pow 2
  have h13 : F_val 4 = 4 * 2 ^ 2 := by
    rw [h9, h12]
  have h14 : 2 ^ 2 = 4 := by rfl
  have h15 : F_val 4 = 4 * 4 := by
    rw [h13, h14]
  have h16 : 4 * 4 = 16 := by rfl
  rw [h15, h16]

lemma imo_2025_p3_3_10 (q : ℕ+) (P M : ℕ)
  (hq_prime : Nat.Prime (q : ℕ))
  (hq_gt_1 : (q : ℕ) > (1 : ℕ))
  (hq_ge_3 : (q : ℕ) ≥ (3 : ℕ))
  (hP_pos : P > (0 : ℕ))
  (hP_ge : P ≥ (6 : ℕ))
  (h_M : M = P * (q : ℕ) - (1 : ℕ))
  (hM_gt_1 : M > (1 : ℕ))
  (hM_pos : M > (0 : ℕ)) :
  (M + (1 : ℕ)) % (q : ℕ) = (0 : ℕ) :=
by
  have h2 : P ≥ (1 : ℕ) := by omega
  have h3 : (q : ℕ) ≥ (2 : ℕ) := by omega
  have h4 : P * (q : ℕ) ≥ (1 : ℕ) * (2 : ℕ) := Nat.mul_le_mul h2 h3
  have h5 : P * (q : ℕ) ≥ (2 : ℕ) := by
    have h5_eq : (1 : ℕ) * (2 : ℕ) = (2 : ℕ) := rfl
    omega
  have h6 : P * (q : ℕ) ≥ (1 : ℕ) := by omega
  have h7 : ∀ X : ℕ, X ≥ (1 : ℕ) → X - (1 : ℕ) + (1 : ℕ) = X := fun X hX => by omega
  have h8 : P * (q : ℕ) - (1 : ℕ) + (1 : ℕ) = P * (q : ℕ) := h7 (P * (q : ℕ)) h6
  have h9 : M + (1 : ℕ) = P * (q : ℕ) - (1 : ℕ) + (1 : ℕ) := by omega
  have h10 : M + (1 : ℕ) = P * (q : ℕ) := by omega
  have h11 : (M + (1 : ℕ)) % (q : ℕ) = (P * (q : ℕ)) % (q : ℕ) := by
    rw [h10]
  have h12 : ∀ A B : ℕ, (A * B) % B = (0 : ℕ) := fun A B => by
    rw [Nat.mul_comm A B]
    exact Nat.mul_mod_right B A
  have h13 : (P * (q : ℕ)) % (q : ℕ) = (0 : ℕ) := h12 P (q : ℕ)
  have h14 : (M + (1 : ℕ)) % (q : ℕ) = (0 : ℕ) := by
    rw [h11, h13]
  exact h14

lemma imo_2025_p3_3_9 (q : ℕ+) :
  ∀ k > (0 : ℕ), (∀ (r : ℕ), Nat.Prime r → r ∣ k → r ≡ (1 : ℕ) [MOD (q : ℕ)]) → k ≡ (1 : ℕ) [MOD (q : ℕ)] :=
by
  intro k
  refine Nat.strong_induction_on k (fun k ih hk0 h_pr => ?_)
  by_cases hk1 : k = 1
  ·
    subst hk1
    rfl
  ·
    have hkn : k ≠ 1 := hk1
    obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hkn
    obtain ⟨m, rfl⟩ := hp_dvd
    have hm0 : 0 < m := by cases m <;> omega
    have hp_gt_1 : 1 < p := hp.one_lt
    have hmk : m < p * m := by nlinarith [hp_gt_1, hm0]
    have h_pr_m : ∀ r', Nat.Prime r' → r' ∣ m → r' ≡ (1 : ℕ) [MOD (q : ℕ)] := by
      intro r' hr'p hr'm
      have hm_dvd_pm : m ∣ p * m := ⟨p, mul_comm p m⟩
      have hr'_dvd_pm : r' ∣ p * m := dvd_trans hr'm hm_dvd_pm
      exact h_pr r' hr'p hr'_dvd_pm
    have hmq : m ≡ (1 : ℕ) [MOD (q : ℕ)] := ih m hmk hm0 h_pr_m
    have hp_dvd_pm : p ∣ p * m := ⟨m, rfl⟩
    have hpq : p ≡ (1 : ℕ) [MOD (q : ℕ)] := h_pr p hp hp_dvd_pm
    have hpmq : p * m ≡ 1 * 1 [MOD (q : ℕ)] := Nat.ModEq.mul hpq hmq
    rw [mul_one] at hpmq
    exact hpmq

lemma imo_2025_p3_3_8 (q : ℕ+) (hq_ge_3 : (q : ℕ) ≥ (3 : ℕ)) (P : ℕ) (hP_pos : P > (0 : ℕ)) (hP_ge : P ≥ (6 : ℕ)) (M : ℕ) (h_M : M = P * (q : ℕ) - (1 : ℕ)) :
  M > (1 : ℕ) :=
by
  have step1_1 : P ≥ (6 : ℕ) := hP_ge
  have step1_2 : (q : ℕ) ≥ (3 : ℕ) := hq_ge_3
  have step2_1 : (18 : ℕ) ≤ P * (q : ℕ) := by
    calc
      (18 : ℕ) = 6 * 3 := rfl
      _ ≤ P * (q : ℕ) := Nat.mul_le_mul step1_1 step1_2
  have step2 : P * (q : ℕ) ≥ (18 : ℕ) := step2_1
  have step3 : M ≥ (17 : ℕ) := by
    rw [h_M]
    omega
  have step4_1 : (17 : ℕ) > (1 : ℕ) := by decide
  have step4 : M > (1 : ℕ) := by
    omega
  exact step4

lemma imo_2025_p3_3_1 (x y m : ℕ) (hmod : x ≡ y [MOD m]) (h1 : (x : ℤ) = (x : ℤ) / (m : ℤ) * (m : ℤ) + (x : ℤ) % (m : ℤ)) :
  (y : ℤ) = (y : ℤ) / (m : ℤ) * (m : ℤ) + (y : ℤ) % (m : ℤ) :=
by
  have step4 : ∀ A B : ℤ, A = A / B * B + A % B := by
    intro A B
    symm
    first
    | exact Int.ediv_add_emod A B
    | exact (by rw [mul_comm (A / B) B]; exact Int.ediv_add_emod A B)
    | exact (by rw [add_comm (A / B * B) (A % B)]; exact Int.ediv_add_emod A B)
    | exact (by rw [add_comm (A / B * B) (A % B), mul_comm (A / B) B]; exact Int.ediv_add_emod A B)
  let A_sub : ℤ := (y : ℤ)
  let B_sub : ℤ := (m : ℤ)
  have step7 : ∀ B : ℤ, A_sub = A_sub / B * B + A_sub % B := step4 A_sub
  have step8 : A_sub = A_sub / B_sub * B_sub + A_sub % B_sub := step7 B_sub
  have step9 : (y : ℤ) = (y : ℤ) / (m : ℤ) * (m : ℤ) + (y : ℤ) % (m : ℤ) := by
    have h_subst : A_sub = A_sub / B_sub * B_sub + A_sub % B_sub := step8
    change (y : ℤ) = (y : ℤ) / (m : ℤ) * (m : ℤ) + (y : ℤ) % (m : ℤ) at h_subst
    exact h_subst
  have step10 : (y : ℤ) = (y : ℤ) / (m : ℤ) * (m : ℤ) + (y : ℤ) % (m : ℤ) := step9
  exact step10

lemma imo_2025_p3_3_7
  (q_n : ℕ+)
  (hq_prime_nat : Nat.Prime (q_n : ℕ))
  (hq_odd : (q_n : ℕ) % (2 : ℕ) = (1 : ℕ))
  (q : ℕ+)
  (hq_eq_q_n : q = q_n)
  (hq_prime : Nat.Prime (q : ℕ))
  (hq_gt_1 : (q : ℕ) > (1 : ℕ)) :
  (q : ℕ) ≥ (3 : ℕ) :=
by
  have h_q_val_eq : (q : ℕ) = (q_n : ℕ) := by rw [hq_eq_q_n]
  have hq_odd_q : (q : ℕ) % (2 : ℕ) = (1 : ℕ) := by
    have h_temp := hq_odd
    rw [← h_q_val_eq] at h_temp
    exact h_temp
  have h_q_ge_2 : (q : ℕ) ≥ (2 : ℕ) := by omega
  by_contra h_contra
  have h_q_lt_3 : (q : ℕ) < (3 : ℕ) := by omega
  have h_q_eq_2 : (q : ℕ) = (2 : ℕ) := by omega
  have h_2_mod_2_eq_1 : (2 : ℕ) % (2 : ℕ) = (1 : ℕ) := by
    have h_temp := hq_odd_q
    rw [h_q_eq_2] at h_temp
    exact h_temp
  have h_2_mod_2_eq_0 : (2 : ℕ) % (2 : ℕ) = (0 : ℕ) := by rfl
  have h_0_eq_1 : (0 : ℕ) = (1 : ℕ) := by
    have h_temp := h_2_mod_2_eq_1
    rw [h_2_mod_2_eq_0] at h_temp
    exact h_temp
  have h_0_ne_1 : (0 : ℕ) ≠ (1 : ℕ) := by decide
  exact h_0_ne_1 h_0_eq_1

lemma imo_2025_p3_3_6 (q p : ℕ+) (k_p : ℕ) (hk_p : (p : ℕ) - (1 : ℕ) = (q : ℕ) * k_p) :
  (p : ℕ) = (1 : ℕ) + (q : ℕ) * k_p :=
by
  have h1 : (p : ℕ) ≥ (1 : ℕ) := p.2
  have h2 : ((p : ℕ) - (1 : ℕ)) + (1 : ℕ) = (p : ℕ) := Nat.sub_add_cancel h1
  have h3 : (p : ℕ) = ((p : ℕ) - (1 : ℕ)) + (1 : ℕ) := h2.symm
  have h4 : (p : ℕ) = (q : ℕ) * k_p + (1 : ℕ) := by
    calc
      (p : ℕ) = ((p : ℕ) - (1 : ℕ)) + (1 : ℕ) := h3
      _ = (q : ℕ) * k_p + (1 : ℕ) := by rw [hk_p]
  have h5 : (p : ℕ) = (1 : ℕ) + (q : ℕ) * k_p := by
    calc
      (p : ℕ) = (q : ℕ) * k_p + (1 : ℕ) := h4
      _ = (1 : ℕ) + (q : ℕ) * k_p := add_comm _ _
  exact h5

lemma imo_2025_p3_3_5 (f : ℕ+ → ℕ+) (p : ℕ+) (hp : Nat.Prime (p : ℕ)) (hfp1 : (f p : ℕ) = (1 : ℕ)) :
  (((p : ℕ) - (1 : ℕ) : ℕ) : ℤ) = ((p : ℕ) : ℤ) - ((f p : ℕ) : ℤ) :=
by
  have h2 : (p : ℕ) ≥ (2 : ℕ) := hp.two_le
  have h3 : (2 : ℕ) ≥ (1 : ℕ) := by omega
  have h4 : (p : ℕ) ≥ (1 : ℕ) := le_trans h3 h2
  have h5 : ∀ (a b : ℕ), a ≥ b → (((a - b) : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) :=
    fun a b h => Nat.cast_sub h
  have h6 : (((p : ℕ) - (1 : ℕ)) : ℤ) = ((p : ℕ) : ℤ) - ((1 : ℕ) : ℤ) := by
    have _h_sub := h5 (p : ℕ) (1 : ℕ) h4
    omega
  have h7 : (f p : ℕ) = (1 : ℕ) := hfp1
  have h8 : ((f p : ℕ) : ℤ) = ((1 : ℕ) : ℤ) := congrArg (fun (x : ℕ) => (x : ℤ)) h7
  have h9 : ((1 : ℕ) : ℤ) = ((f p : ℕ) : ℤ) := h8.symm
  have h10 : (((p : ℕ) - (1 : ℕ)) : ℤ) = ((p : ℕ) : ℤ) - ((f p : ℕ) : ℤ) := by
    rw [h6, h9]
  omega

lemma imo_2025_p3_3_4_0_1 (p : ℕ+) (hp : Nat.Prime (p : ℕ)) [Fact (Nat.Prime (p : ℕ))]
  (y : ZMod (p : ℕ)) (h : ¬y = (0 : ZMod (p : ℕ)))
  (u : (ZMod (p : ℕ))ˣ) (h_u : u = Units.mk0 y h)
  (h_card : Fintype.card (ZMod (p : ℕ))ˣ = (p : ℕ) - (1 : ℕ)) :
  u ^ ((p : ℕ) - (1 : ℕ)) = (1 : (ZMod (p : ℕ))ˣ) :=
by
  rw [← h_card]
  exact pow_card_eq_one

lemma imo_2025_p3_3_4_0_0 (p : ℕ+) (hp : Nat.Prime (p : ℕ)) [Fact (Nat.Prime (p : ℕ))] :
  Fintype.card (ZMod (p : ℕ))ˣ = (p : ℕ) - (1 : ℕ) :=
by
  simp [ZMod.card_units, Nat.totient_prime hp]

lemma imo_2025_p3_3_4_0 (p : ℕ+) (hp : Nat.Prime (p : ℕ)) [Fact (Nat.Prime (p : ℕ))] :
  ∀ (y : ZMod (p : ℕ)), y ^ (p : ℕ) = y := by
  intro y
  by_cases h : y = 0
  ·
    have hp_pos : (p : ℕ) > 0 := p.pos
    have hp_ne : (p : ℕ) ≠ 0 := hp.ne_zero
    have h5 : (0 : ZMod (p : ℕ)) ^ (p : ℕ) = 0 := zero_pow hp_ne
    calc y ^ (p : ℕ) = (0 : ZMod (p : ℕ)) ^ (p : ℕ) := congrArg (fun x : ZMod (p : ℕ) => x ^ (p : ℕ)) h
      _ = 0 := h5
      _ = y := h.symm
  ·
    let u : (ZMod (p : ℕ))ˣ := Units.mk0 y h
    have h_card : Fintype.card (ZMod (p : ℕ))ˣ = (p : ℕ) - 1 := by
      exact imo_2025_p3_3_4_0_0 p hp
    have h12 : y ^ ((p : ℕ) - 1) = 1 := by
      have ho : u ^ ((p : ℕ) - 1) = 1 := by
        exact imo_2025_p3_3_4_0_1 p hp y h u rfl h_card
      have ho2 : (↑(u ^ ((p : ℕ) - 1)) : ZMod (p : ℕ)) = ↑(1 : (ZMod (p : ℕ))ˣ) :=
        congrArg (fun x : (ZMod (p : ℕ))ˣ => (x : ZMod (p : ℕ))) ho
      push_cast at ho2
      change y ^ ((p : ℕ) - 1) = 1 at ho2
      exact ho2
    have h_ge : 1 ≤ (p : ℕ) := p.pos
    have hp_eq : (p : ℕ) = (p : ℕ) - 1 + 1 := (Nat.sub_add_cancel h_ge).symm
    have h13 : y ^ (p : ℕ) = y ^ ((p : ℕ) - 1) * y ^ 1 := by
      calc y ^ (p : ℕ) = y ^ ((p : ℕ) - 1 + 1) := congrArg (fun n : ℕ => y ^ n) hp_eq
        _ = y ^ ((p : ℕ) - 1) * y ^ 1 := pow_add y ((p : ℕ) - 1) 1
    have h14 : y ^ (p : ℕ) = 1 * y ^ 1 := by
      calc y ^ (p : ℕ) = y ^ ((p : ℕ) - 1) * y ^ 1 := h13
        _ = 1 * y ^ 1 := congrArg (fun x : ZMod (p : ℕ) => x * y ^ 1) h12
    have h15 : y ^ (p : ℕ) = y := by
      calc y ^ (p : ℕ) = 1 * y ^ 1 := h14
        _ = y ^ 1 := one_mul (y ^ 1)
        _ = y := pow_one y
    exact h15

lemma imo_2025_p3_3_4 :
  ∀ (p : ℕ+) (x n : ℕ), Nat.Prime (p : ℕ) → x ^ (p : ℕ) ^ n ≡ x [MOD (p : ℕ)] := by
  intro p x n hp
  haveI : Fact (Nat.Prime (p : ℕ)) := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  induction n with
  | zero =>
    simp
  | succ k hk =>
    have hFermat : ∀ y : ZMod (p : ℕ), y ^ (p : ℕ) = y := by
      exact fun (y : ZMod ↑p) ↦ imo_2025_p3_3_4_0 p hp y
    calc (x : ZMod (p : ℕ)) ^ (p : ℕ) ^ (k + 1)
      _ = ((x : ZMod (p : ℕ)) ^ (p : ℕ) ^ k) ^ (p : ℕ) := by rw [pow_succ, pow_mul]
      _ = (x : ZMod (p : ℕ)) ^ (p : ℕ) ^ k := hFermat _
      _ = (x : ZMod (p : ℕ)) := hk

lemma imo_2025_p3_3_2 (x y m : ℕ) (hmod : x ≡ y [MOD m])
  (h1 : (x : ℤ) = (x : ℤ) / (m : ℤ) * (m : ℤ) + (x : ℤ) % (m : ℤ))
  (h2 : (y : ℤ) = (y : ℤ) / (m : ℤ) * (m : ℤ) + (y : ℤ) % (m : ℤ))
  (H_mod : (x : ℤ) % (m : ℤ) = (y : ℤ) % (m : ℤ)) :
  (x : ℤ) - (y : ℤ) = (m : ℤ) * ((x : ℤ) / (m : ℤ) - (y : ℤ) / (m : ℤ)) :=
by
  calc
    (x : ℤ) - (y : ℤ)
      = ((x : ℤ) / (m : ℤ) * (m : ℤ) + (x : ℤ) % (m : ℤ)) - (y : ℤ) := by nth_rw 1 [h1]
    _ = ((x : ℤ) / (m : ℤ) * (m : ℤ) + (x : ℤ) % (m : ℤ)) - ((y : ℤ) / (m : ℤ) * (m : ℤ) + (y : ℤ) % (m : ℤ)) := by nth_rw 1 [h2]
    _ = ((x : ℤ) / (m : ℤ) * (m : ℤ) + (y : ℤ) % (m : ℤ)) - ((y : ℤ) / (m : ℤ) * (m : ℤ) + (y : ℤ) % (m : ℤ)) := by rw [H_mod]
    _ = (x : ℤ) / (m : ℤ) * (m : ℤ) + (y : ℤ) % (m : ℤ) - (y : ℤ) / (m : ℤ) * (m : ℤ) - (y : ℤ) % (m : ℤ) := by rw [sub_add_eq_sub_sub]
    _ = ((x : ℤ) / (m : ℤ) * (m : ℤ) - (y : ℤ) / (m : ℤ) * (m : ℤ)) + ((y : ℤ) % (m : ℤ) - (y : ℤ) % (m : ℤ)) := by ring
    _ = ((x : ℤ) / (m : ℤ) * (m : ℤ) - (y : ℤ) / (m : ℤ) * (m : ℤ)) + 0 := by rw [sub_self]
    _ = (x : ℤ) / (m : ℤ) * (m : ℤ) - (y : ℤ) / (m : ℤ) * (m : ℤ) := by rw [add_zero]
    _ = ((x : ℤ) / (m : ℤ) - (y : ℤ) / (m : ℤ)) * (m : ℤ) := by rw [← sub_mul]
    _ = (m : ℤ) * ((x : ℤ) / (m : ℤ) - (y : ℤ) / (m : ℤ)) := by rw [mul_comm]

lemma imo_2025_p3_3_3 :
  ∀ (q_base : ℕ),
    Nat.Prime q_base → ∀ m > (0 : ℕ), (∀ (r : ℕ), Nat.Prime r → r ∣ m → r = q_base) → ∃ (k : ℕ), m = q_base ^ k :=
by
  intro q_base hq
  intro m
  induction' m using Nat.strong_induction_on with m ih
  intro hm0 hdiv
  by_cases h_m : m = 1
  ·
    have h_pow_zero : q_base ^ 0 = 1 := by rw [pow_zero]
    have hm_eq_pow : m = q_base ^ 0 := by
      calc m = 1 := h_m
           _ = q_base ^ 0 := h_pow_zero.symm
    exact ⟨0, hm_eq_pow⟩
  ·
    have hm_ge_1 : 1 ≤ m := Nat.succ_le_of_lt hm0
    have hm1 : 1 < m := lt_of_le_of_ne hm_ge_1 (Ne.symm h_m)
    have h_exists_prime := Nat.exists_prime_and_dvd h_m
    rcases h_exists_prime with ⟨p, hp_prime, hpm⟩
    have hdiv_p := hdiv p
    have hpq : p = q_base := hdiv_p hp_prime hpm
    have hq_dvd : q_base ∣ m := hpq ▸ hpm
    rcases hq_dvd with ⟨n, hn_eq_mul⟩
    have hq2 : 2 ≤ q_base := Nat.Prime.two_le hq
    have hn0 : 0 < n := by
      by_cases hn_zero : n = 0
      .
        have hm_zero : m = 0 := by
          calc m = q_base * n := hn_eq_mul
               _ = q_base * 0 := by rw [hn_zero]
               _ = 0 := mul_zero q_base
        exfalso
        have hm_not_zero : m ≠ 0 := by
          intro hm_eq_0
          rw [hm_eq_0] at hm0
          exact lt_irrefl 0 hm0
        exact hm_not_zero hm_zero
      .
        exact Nat.pos_of_ne_zero hn_zero
    have h1 : 2 * n ≤ q_base * n := Nat.mul_le_mul_right n hq2
    have h2 : 2 * n = n + n := by
      calc 2 * n = (1 + 1) * n := rfl
           _ = 1 * n + 1 * n := by rw [add_mul]
           _ = n + 1 * n := by rw [one_mul]
           _ = n + n := by rw [one_mul]
    have h3 : n + 0 < n + n := by
      calc n + 0 = n := add_zero n
           _ < n + n := lt_add_of_pos_right n hn0
    have h4 : n < 2 * n := by
      calc n = n + 0 := (add_zero n).symm
           _ < n + n := h3
           _ = 2 * n := h2.symm
    have h5 : n < q_base * n := lt_of_lt_of_le h4 h1
    have h_m_gt_n : n < m := by
      calc n < q_base * n := h5
           _ = m := hn_eq_mul.symm
    have hdiv_n : ∀ r', Nat.Prime r' → r' ∣ n → r' = q_base := by
      intro r' hr'_prime hr'_n
      have hn_m_eq : m = n * q_base := by
        calc m = q_base * n := hn_eq_mul
             _ = n * q_base := by rw [mul_comm]
      have hn_m : n ∣ m := ⟨q_base, hn_m_eq⟩
      have hr'_m : r' ∣ m := dvd_trans hr'_n hn_m
      have hdiv_r' := hdiv r'
      exact hdiv_r' hr'_prime hr'_m
    have ih_n := ih n h_m_gt_n hn0 hdiv_n
    rcases ih_n with ⟨k', hk'⟩
    have hm_subst : m = q_base * q_base ^ k' := by
      calc m = q_base * n := hn_eq_mul
           _ = q_base * q_base ^ k' := by rw [hk']
    have hp_eq : q_base * q_base ^ k' = q_base ^ (k' + 1) := by
      rw [pow_add, pow_one, mul_comm]
    have hm_k' : m = q_base ^ (k' + 1) := by
      calc m = q_base * q_base ^ k' := hm_subst
           _ = q_base ^ (k' + 1) := hp_eq
    let k := k' + 1
    have hm_final : m = q_base ^ k := hm_k'
    exact ⟨k, hm_final⟩

lemma imo_2025_p3_3_0 (x y m : ℕ) (hmod : x ≡ y [MOD m]) :
  (x : ℤ) = (x : ℤ) / (m : ℤ) * (m : ℤ) + (x : ℤ) % (m : ℤ) :=
by
  let a : ℤ := (x : ℤ)
  let b : ℤ := (m : ℤ)
  have h_identity : ∀ (a' b' : ℤ), a' = a' / b' * b' + a' % b' := by
    intro a' b'
    have h1 : b' * (a' / b') + a' % b' = a' := Int.mul_ediv_add_emod a' b'
    have h2 : b' * (a' / b') = a' / b' * b' := mul_comm b' (a' / b')
    rw [h2] at h1
    exact h1.symm
  have _h_extraneous : x ≡ y [MOD m] := hmod
  exact h_identity a b

lemma imo_2025_p3_3 (IsBonza : (ℕ+ → ℕ+) → Prop)
  (hisBonza : ∀ (f : ℕ+ → ℕ+), IsBonza f ↔ ∀ (a b : ℕ+), (b : ℕ) ^ (a : ℕ) ≡ (f b : ℕ) ^ (f a : ℕ) [MOD (f a : ℕ)])
  (f : ℕ+ → ℕ+)
  (hf : IsBonza f)
  (hBonza : ∀ (a b : ℕ+), (b : ℕ) ^ (a : ℕ) ≡ (f b : ℕ) ^ (f a : ℕ) [MOD (f a : ℕ)])
  (step1 : f (1 : ℕ+) = (1 : ℕ+))
  (step2 : ∀ (p a : ℕ+), Nat.Prime (p : ℕ) → (p : ℕ) ∣ (f a : ℕ) → (p : ℕ) ∣ (a : ℕ))
  (step3 : ∀ (a : ℕ+), padicValNat (2 : ℕ) (f a : ℕ) ≤ padicValNat (2 : ℕ) (a : ℕ) + (2 : ℕ)) :
  (∃ (p : ℕ+), Nat.Prime (p : ℕ) ∧ (p : ℕ) % (2 : ℕ) = (1 : ℕ) ∧ (f p : ℕ) > (1 : ℕ)) → ∀ (a : ℕ+), f a = a := by
  intro h_premise b
  obtain ⟨q_n, hq_prime_nat, hq_odd, hfq_gt_1⟩ := h_premise
  let q : ℕ+ := q_n
  have hq_prime : Nat.Prime (q:ℕ) := hq_prime_nat
  have hq_gt_1 : (q:ℕ) > 1 := hq_prime.one_lt
  have h1_mod : (1 : ℕ) % (q:ℕ) = 1 := Nat.mod_eq_of_lt hq_gt_1
  have nat_mod_eq_to_int_dvd : ∀ x y m : ℕ, x ≡ y [MOD m] → (m : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
    intro x y m hmod
    have h1 : (x : ℤ) = (x / m : ℤ) * (m : ℤ) + (x % m : ℤ) := by
      exact Eq.symm (Int.ediv_add_emod' ↑x ↑m)
    have h2 : (y : ℤ) = (y / m : ℤ) * (m : ℤ) + (y % m : ℤ) := by
      exact imo_2025_p3_3_1 x y m hmod h1
    have H_mod : (x % m : ℤ) = (y % m : ℤ) := by exact_mod_cast hmod
    have H_sub : (x : ℤ) - (y : ℤ) = (m : ℤ) * ((x / m : ℤ) - (y / m : ℤ)) := by
      exact imo_2025_p3_3_2 x y m hmod h1 h2 H_mod
    rw [H_sub]
    exact ⟨(x / m : ℤ) - (y / m : ℤ), by rw [mul_comm]⟩
  have hfq_div : ∀ r : ℕ, Nat.Prime r → r ∣ ↑(f q) → r = ↑q := by
    intro r hr_prime hr_dvd
    have hp_pos : 0 < r := hr_prime.pos
    let r_pni : ℕ+ := ⟨r, hp_pos⟩
    have hr_dvd_q : r ∣ ↑q := step2 r_pni q hr_prime hr_dvd
    have h1 : r = 1 ∨ r = ↑q := (Nat.dvd_prime hq_prime).mp hr_dvd_q
    rcases h1 with h_eq | h_eq
    .
      exfalso; exact hr_prime.ne_one h_eq
    .
      exact h_eq
  have h_pow : ∀ q_base : ℕ, Nat.Prime q_base → ∀ m : ℕ, m > 0 → (∀ r : ℕ, Nat.Prime r → r ∣ m → r = q_base) → ∃ k : ℕ, m = q_base ^ k := by
    exact
      fun (q_base : ℕ) (a : Nat.Prime q_base) (m : ℕ) (a_1 : m > (0 : ℕ))
        (a_2 : ∀ (r : ℕ), Nat.Prime r → r ∣ m → r = q_base) ↦
      imo_2025_p3_3_3 q_base a m a_1 a_2
  rcases h_pow (q:ℕ) hq_prime ↑(f q) (f q).2 hfq_div with ⟨k, hk⟩
  have hk_pos : k > 0 := by
    by_cases h : k = 0
    .
      subst h; rw [pow_zero] at hk; linarith [hfq_gt_1]
    .
      exact Nat.pos_of_ne_zero h
  have step45 : ∀ a : ℕ+, (a:ℕ) ^ (q:ℕ) ≡ (f a : ℕ) ^ ((q:ℕ) ^ k) [MOD (q:ℕ)] := by
    intro a
    have h_mod : (a:ℕ) ^ (q:ℕ) ≡ (f a : ℕ) ^ (f q : ℕ) [MOD (f q : ℕ)] := hBonza q a
    have hq_k : (f q : ℕ) = (q:ℕ) ^ k := hk
    have H_pow : (q:ℕ) ^ k = (q:ℕ) ^ (k - 1) * (q:ℕ) := by
      have hk_eq : k = k - 1 + 1 := by omega
      nth_rw 1 [hk_eq]
      exact pow_succ (q:ℕ) (k - 1)
    have hq_dvd_fq : (q:ℕ) ∣ (f q : ℕ) := by
      rw [hq_k, H_pow]
      exact ⟨(q:ℕ) ^ (k - 1), by rw [mul_comm]⟩
    have h_mod_q : (a:ℕ) ^ (q:ℕ) ≡ (f a : ℕ) ^ (f q : ℕ) [MOD (q:ℕ)] := Nat.ModEq.of_dvd hq_dvd_fq h_mod
    rw [hq_k] at h_mod_q
    exact h_mod_q
  have FLT_all_p : ∀ (p : ℕ+) (x n : ℕ), Nat.Prime (p:ℕ) → x ^ ((p:ℕ) ^ n) ≡ x [MOD (p:ℕ)] := by
    exact fun (p : ℕ+) (x n : ℕ) (a : Nat.Prime ↑p) ↦ imo_2025_p3_3_4 p x n a
  have step7_equiv : ∀ a : ℕ+, (a:ℕ) ≡ (f a : ℕ) [MOD (q:ℕ)] := by
    intro a
    have h1 : (a:ℕ) ^ (q:ℕ) ≡ (f a : ℕ) ^ ((q:ℕ) ^ k) [MOD (q:ℕ)] := step45 a
    have h2 : (a:ℕ) ^ (q:ℕ) ≡ (a:ℕ) [MOD (q:ℕ)] := by
      have H := FLT_all_p q a 1 hq_prime
      rw [pow_one] at H
      exact H
    have h3 : (f a : ℕ) ^ ((q:ℕ) ^ k) ≡ (f a : ℕ) [MOD (q:ℕ)] := FLT_all_p q (f a : ℕ) k hq_prime
    exact Nat.ModEq.trans h2.symm (Nat.ModEq.trans h1 h3)
  have step14 : ∀ (p : ℕ+) (a : ℕ+), Nat.Prime (p:ℕ) → ¬((p:ℕ) ≡ 1 [MOD (q:ℕ)]) →
    (f a : ℕ) ≡ (a:ℕ) [MOD (p:ℕ)] := by
    intro p a hp hp_mod
    have hfp_div : ∀ r : ℕ, Nat.Prime r → r ∣ (f p : ℕ) → r = (p:ℕ) := by
      intro r hr_prime hr_dvd
      have hr_pos : 0 < r := hr_prime.pos
      let r_pni : ℕ+ := ⟨r, hr_pos⟩
      have hr_dvd_p : r ∣ (p:ℕ) := step2 r_pni p hr_prime hr_dvd
      have h1 : r = 1 ∨ r = (p:ℕ) := (Nat.dvd_prime hp).mp hr_dvd_p
      rcases h1 with h_eq | h_eq
      .
        exfalso; exact hr_prime.ne_one h_eq
      .
        exact h_eq
    obtain ⟨c, hc⟩ := h_pow (p:ℕ) hp ↑(f p) (f p).2 hfp_div
    have hc_pos : c > 0 := by
      by_cases hz : c = 0
      .
        exfalso
        have hfp1 : (f p : ℕ) = 1 := by rw [hz] at hc; rw [hc, pow_zero]
        have H_int : ((q:ℕ) : ℤ) ∣ ((p:ℕ) : ℤ) - ((f p : ℕ) : ℤ) := nat_mod_eq_to_int_dvd (p:ℕ) (f p : ℕ) (q:ℕ) (step7_equiv p)
        have hq_dvd : (q:ℕ) ∣ (p:ℕ) - 1 := by
          have h_eq : (( (p:ℕ) - 1 : ℕ) : ℤ) = ((p:ℕ) : ℤ) - ((f p : ℕ) : ℤ) := by
            exact imo_2025_p3_3_5 f p hp hfp1
          have H_nat : ((q:ℕ) : ℤ) ∣ (( (p:ℕ) - 1 : ℕ) : ℤ) := by rw [h_eq]; exact H_int
          exact_mod_cast H_nat
        have hp_mod_1 : (p:ℕ) % (q:ℕ) = 1 % (q:ℕ) := by
          obtain ⟨k_p, hk_p⟩ := hq_dvd
          have hp_eq : (p:ℕ) = 1 + (q:ℕ) * k_p := by exact imo_2025_p3_3_6 q p k_p hk_p
          calc (p:ℕ) % (q:ℕ) = (1 + (q:ℕ) * k_p) % (q:ℕ) := by rw [hp_eq]
            _ = (1 % (q:ℕ) + ((q:ℕ) * k_p) % (q:ℕ)) % (q:ℕ) := Nat.add_mod 1 ((q:ℕ) * k_p) (q:ℕ)
            _ = (1 % (q:ℕ) + 0) % (q:ℕ) := by rw [Nat.mul_mod_right]
            _ = 1 % (q:ℕ) := by rw [add_zero, Nat.mod_mod]
        exact hp_mod hp_mod_1
      .
        exact Nat.pos_of_ne_zero hz
    have hp_dvd_fp : (p:ℕ) ∣ (f p : ℕ) := by
      rw [hc]
      have H_pow : (p:ℕ) ^ c = (p:ℕ) ^ (c - 1) * (p:ℕ) := by
        have hc_eq : c = c - 1 + 1 := by omega
        nth_rw 1 [hc_eq]
        exact pow_succ (p:ℕ) (c - 1)
      rw [H_pow]
      exact ⟨(p:ℕ) ^ (c - 1), by rw [mul_comm]⟩
    have h_mod_fp : (a:ℕ) ^ (p:ℕ) ≡ (f a : ℕ) ^ (f p : ℕ) [MOD (f p : ℕ)] := hBonza p a
    have h_mod_p : (a:ℕ) ^ (p:ℕ) ≡ (f a : ℕ) ^ (f p : ℕ) [MOD (p:ℕ)] := Nat.ModEq.of_dvd hp_dvd_fp h_mod_fp
    rw [hc] at h_mod_p
    have hF1 : (a:ℕ) ^ (p:ℕ) ≡ (a:ℕ) [MOD (p:ℕ)] := by
      have H := FLT_all_p p a 1 hp
      rw [pow_one] at H
      exact H
    have hF2 : (f a : ℕ) ^ ((p:ℕ) ^ c) ≡ (f a : ℕ) [MOD (p:ℕ)] := FLT_all_p p (f a : ℕ) c hp
    exact Nat.ModEq.trans hF2.symm (Nat.ModEq.trans h_mod_p.symm hF1)
  by_contra hc_b
  have h_b_ne : (f b : ℕ) ≠ (b:ℕ) := by
    intro h
    apply hc_b
    exact Subtype.ext h
  let N := if h : (f b : ℕ) ≥ (b:ℕ) then (f b : ℕ) - (b:ℕ) else (b:ℕ) - (f b : ℕ)
  have hN_pos : N ≥ 1 := by
    dsimp [N]
    split_ifs with h
    .
      exact Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne h h_b_ne.symm)
    .
      exact Nat.sub_pos_of_lt (Nat.lt_of_not_ge h)
  have hq_dvd_N : (q:ℕ) ∣ N := by
    have H_int : ((q:ℕ) : ℤ) ∣ ((f b : ℕ) : ℤ) - ((b:ℕ) : ℤ) := nat_mod_eq_to_int_dvd (f b : ℕ) (b:ℕ) (q:ℕ) (step7_equiv b).symm
    dsimp [N]
    split_ifs with h
    .
      have h_eq : (( (f b : ℕ) - (b:ℕ) : ℕ) : ℤ) = ((f b : ℕ) : ℤ) - ((b:ℕ) : ℤ) := by omega
      have H_nat : ((q:ℕ) : ℤ) ∣ (( (f b : ℕ) - (b:ℕ) : ℕ) : ℤ) := by rw [h_eq]; exact H_int
      exact_mod_cast H_nat
    .
      have h_eq : (( (b:ℕ) - (f b : ℕ) : ℕ) : ℤ) = - (((f b : ℕ) : ℤ) - ((b:ℕ) : ℤ)) := by omega
      obtain ⟨c, hc_eq⟩ := H_int
      have H_nat : ((q:ℕ) : ℤ) ∣ (( (b:ℕ) - (f b : ℕ) : ℕ) : ℤ) := by
        rw [h_eq, hc_eq]
        exact ⟨-c, by ring⟩
      exact_mod_cast H_nat
  have hq_ge_3 : (q:ℕ) ≥ 3 := by
    exact imo_2025_p3_3_7 q_n hq_prime_nat hq_odd q rfl hq_prime_nat hq_gt_1
  have hN_ge_3 : N ≥ 3 := by
    have hN_pos_strict : N > 0 := hN_pos
    have H : (q:ℕ) ≤ N := Nat.le_of_dvd hN_pos_strict hq_dvd_N
    omega
  let P := N.factorial
  let M := P * (q:ℕ) - 1
  have hP_pos : P > 0 := Nat.factorial_pos N
  have hP_ge : P ≥ 6 := by
    calc P = Nat.factorial N := rfl
      _ ≥ Nat.factorial 3 := Nat.factorial_le hN_ge_3
      _ = 6 := rfl
  have hM_gt_1 : M > 1 := by exact imo_2025_p3_3_8 q hq_ge_3 P hP_pos hP_ge M rfl
  have hM_pos : M > 0 := by omega
  have M_mod_1 : ∀ k : ℕ, k > 0 → (∀ r : ℕ, Nat.Prime r → r ∣ k → r ≡ 1 [MOD (q:ℕ)]) → k ≡ 1 [MOD (q:ℕ)] := by
    exact
      fun (k : ℕ) (a : k > (0 : ℕ)) (a_1 : ∀ (r : ℕ), Nat.Prime r → r ∣ k → r ≡ (1 : ℕ) [MOD ↑q]) ↦
      imo_2025_p3_3_9 q k a a_1
  have h_contra_all : ¬(∀ r : ℕ, Nat.Prime r → r ∣ M → r ≡ 1 [MOD (q:ℕ)]) := by
    intro h_all
    have h2_eq : M ≡ 1 [MOD (q:ℕ)] := M_mod_1 M hM_pos h_all
    have H_mod : (M + 1) % (q:ℕ) = 0 := by
      exact imo_2025_p3_3_10 q P M hq_prime_nat hq_gt_1 hq_ge_3 hP_pos hP_ge rfl hM_gt_1 hM_pos
    have H_mod_2 : (M + 1) % (q:ℕ) = 2 % (q:ℕ) := by
      have h_M_mod : M % (q:ℕ) = 1 % (q:ℕ) := h2_eq
      calc (M + 1) % (q:ℕ) = (M % (q:ℕ) + 1 % (q:ℕ)) % (q:ℕ) := Nat.add_mod M 1 (q:ℕ)
        _ = (1 % (q:ℕ) + 1 % (q:ℕ)) % (q:ℕ) := by rw [h_M_mod]
        _ = (1 + 1) % (q:ℕ) := (Nat.add_mod 1 1 (q:ℕ)).symm
        _ = 2 % (q:ℕ) := rfl
    have H_2_eq_0 : 2 % (q:ℕ) = 0 := by rw [←H_mod_2, H_mod]
    have h_q_dvd_2 : (q:ℕ) ∣ 2 := Nat.dvd_of_mod_eq_zero H_2_eq_0
    have h_q_le_2 : (q:ℕ) ≤ 2 := Nat.le_of_dvd (by decide) h_q_dvd_2
    omega
  push_neg at h_contra_all
  obtain ⟨p_nat, hp_prime, hp_dvd_M, hp_not_mod⟩ := h_contra_all
  let p : ℕ+ := ⟨p_nat, Nat.Prime.pos hp_prime⟩
  have hp_not : ¬((p:ℕ) ≡ 1 [MOD (q:ℕ)]) := hp_not_mod
  have hp_gt_N : (p:ℕ) > N := by
    by_contra hp_le
    push_neg at hp_le
    have hp_dvd_P : (p:ℕ) ∣ P := Nat.dvd_factorial (Nat.Prime.pos hp_prime) hp_le
    have hp_dvd_Pq : (p:ℕ) ∣ P * (q:ℕ) := dvd_mul_of_dvd_left hp_dvd_P (q:ℕ)
    have hp_dvd_1 : (p:ℕ) ∣ 1 := by
      have h_M_eq : M + 1 = P * (q:ℕ) := by dsimp [M]; omega
      have hd1 : ((p:ℕ) : ℤ) ∣ ((M + 1) : ℤ) := by
        have h_M_eq_int : ((M + 1) : ℤ) = (P : ℤ) * ((q:ℕ) : ℤ) := by exact_mod_cast h_M_eq
        rw [h_M_eq_int]
        have hd1_nat : (p:ℕ) ∣ P * (q:ℕ) := hp_dvd_Pq
        exact_mod_cast hd1_nat
      have hd2 : ((p:ℕ) : ℤ) ∣ (M : ℤ) := by exact_mod_cast hp_dvd_M
      have hd3 : ((p:ℕ) : ℤ) ∣ ((M + 1) : ℤ) - (M : ℤ) := dvd_sub hd1 hd2
      have h_eq : ((M + 1) : ℤ) - (M : ℤ) = 1 := by omega
      rw [h_eq] at hd3
      exact_mod_cast hd3
    have hp_le_1 : (p:ℕ) ≤ 1 := Nat.le_of_dvd (by decide) hp_dvd_1
    have hp_ge_2 : (p:ℕ) ≥ 2 := hp_prime.two_le
    omega
  have h_p_dvd_N : (p:ℕ) ∣ N := by
    have h4 : (f b : ℕ) ≡ (b:ℕ) [MOD (p:ℕ)] := step14 p b hp_prime hp_not
    have H_int : ((p:ℕ) : ℤ) ∣ ((f b : ℕ) : ℤ) - ((b:ℕ) : ℤ) := nat_mod_eq_to_int_dvd (f b : ℕ) (b:ℕ) (p:ℕ) h4
    dsimp [N]
    split_ifs with h
    .
      have h_eq : (( (f b : ℕ) - (b:ℕ) : ℕ) : ℤ) = ((f b : ℕ) : ℤ) - ((b:ℕ) : ℤ) := by omega
      have H_nat : ((p:ℕ) : ℤ) ∣ (( (f b : ℕ) - (b:ℕ) : ℕ) : ℤ) := by rw [h_eq]; exact H_int
      exact_mod_cast H_nat
    .
      have h_eq : (( (b:ℕ) - (f b : ℕ) : ℕ) : ℤ) = - (((f b : ℕ) : ℤ) - ((b:ℕ) : ℤ)) := by omega
      obtain ⟨c, hc_eq⟩ := H_int
      have H_nat : ((p:ℕ) : ℤ) ∣ (( (b:ℕ) - (f b : ℕ) : ℕ) : ℤ) := by
        rw [h_eq, hc_eq]
        exact ⟨-c, by ring⟩
      exact_mod_cast H_nat
  have hp_le_N : (p:ℕ) ≤ N := Nat.le_of_dvd hN_pos h_p_dvd_N
  omega

lemma imo_2025_p3_0 (f : ℕ+ → ℕ+)
  (hBonza : ∀ (a b : ℕ+), (b : ℕ) ^ (a : ℕ) ≡ (f b : ℕ) ^ (f a : ℕ) [MOD (f a : ℕ)]) :
  f (1 : ℕ+) = (1 : ℕ+) := by
  have step2 := hBonza (1 : ℕ+) (1 : ℕ+)
  have step3 : ((1 : ℕ+) : ℕ) ^ ((1 : ℕ+) : ℕ) = 1 := rfl
  have step4 : 1 ≡ (f (1 : ℕ+) : ℕ) ^ (f (1 : ℕ+) : ℕ) [MOD (f (1 : ℕ+) : ℕ)] := by
    have h := step2
    rw [step3] at h
    exact h
  have step5 : 1 ≤ (f (1 : ℕ+) : ℕ) := (f (1 : ℕ+)).2
  have step6 : (f (1 : ℕ+) : ℕ) ^ (f (1 : ℕ+) : ℕ) = (f (1 : ℕ+) : ℕ) * (f (1 : ℕ+) : ℕ) ^ ((f (1 : ℕ+) : ℕ) - 1) := by
    cases hval : (f (1 : ℕ+) : ℕ) with
    | zero =>
      rw [hval] at step5
      cases step5
    | succ k =>
      have h_sub : (k + 1) - 1 = k := rfl
      rw [h_sub]
      exact Nat.mul_comm ((k + 1) ^ k) (k + 1)
  have step7 : 0 ≤ ((f (1 : ℕ+) : ℕ) - 1) := Nat.zero_le _
  have step8 : (f (1 : ℕ+) : ℕ) ∣ (f (1 : ℕ+) : ℕ) ^ (f (1 : ℕ+) : ℕ) := by
    rw [step6]
    exact ⟨(f (1 : ℕ+) : ℕ) ^ ((f (1 : ℕ+) : ℕ) - 1), rfl⟩
  have step9 : (f (1 : ℕ+) : ℕ) ^ (f (1 : ℕ+) : ℕ) ≡ 0 [MOD (f (1 : ℕ+) : ℕ)] := by
    have h_mod := Nat.mod_eq_zero_of_dvd step8
    show (f (1 : ℕ+) : ℕ) ^ (f (1 : ℕ+) : ℕ) % (f (1 : ℕ+) : ℕ) = 0 % (f (1 : ℕ+) : ℕ)
    rw [Nat.zero_mod]
    exact h_mod
  have step10 : 1 ≡ 0 [MOD (f (1 : ℕ+) : ℕ)] := Nat.ModEq.trans step4 step9
  have step11 : (f (1 : ℕ+) : ℕ) ∣ 1 := by
    have h_mod : 1 % (f (1 : ℕ+) : ℕ) = 0 % (f (1 : ℕ+) : ℕ) := step10
    rw [Nat.zero_mod] at h_mod
    exact Nat.dvd_of_mod_eq_zero h_mod
  have step12 : f (1 : ℕ+) = 1 := by
    apply Subtype.ext
    have h_le : (f (1 : ℕ+) : ℕ) ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one step11
    exact Nat.le_antisymm h_le step5
  exact step12

theorem imo_2025_p3 (IsBonza : (ℕ+ → ℕ+) → Prop)
  (hisBonza : ∀ f, IsBonza f ↔ ∀ a b : ℕ+, (b : ℕ) ^ (a : ℕ) ≡ (f b : ℕ) ^ (f a : ℕ) [MOD f a]) :
  IsLeast {c : ℝ | ∀ f, IsBonza f → ∀ n : ℕ+, (f n : ℝ) ≤ c * (n : ℝ)} 4 := by
  constructor
  ·
    intro f hf n
    have hBonza : ∀ a b : ℕ+, (b : ℕ) ^ (a : ℕ) ≡ (f b : ℕ) ^ (f a : ℕ) [MOD f a] := (hisBonza f).mp hf
    have step1 : f 1 = 1 := by exact imo_2025_p3_0 f hBonza
    have step2 : ∀ p a : ℕ+, Nat.Prime (p : ℕ) → (p : ℕ) ∣ (f a : ℕ) → (p : ℕ) ∣ (a : ℕ) := by exact imo_2025_p3_1 f hBonza step1
    have step3 : ∀ a : ℕ+, padicValNat 2 (f a : ℕ) ≤ padicValNat 2 (a : ℕ) + 2 := by
      exact fun (a : ℕ+) ↦ imo_2025_p3_2 f hBonza step1 step2 a
    have step4 : (∃ p : ℕ+, Nat.Prime (p : ℕ) ∧ (p : ℕ) % 2 = 1 ∧ (f p : ℕ) > 1) → ∀ a : ℕ+, f a = a := by
      exact
        fun (a : ∃ (p : ℕ+), Nat.Prime ↑p ∧ ↑p % (2 : ℕ) = (1 : ℕ) ∧ ↑(f p) > (1 : ℕ)) (a_1 : ℕ+) ↦
        imo_2025_p3_3 IsBonza hisBonza f hf hBonza step1 step2 step3 a a_1
    have step5 : (∀ p : ℕ+, Nat.Prime (p : ℕ) → (p : ℕ) % 2 = 1 → (f p : ℕ) = 1) → ∀ a : ℕ+, (f a : ℝ) ≤ 4 * (a : ℝ) := by
      exact
        fun (a : ∀ (p : ℕ+), Nat.Prime ↑p → ↑p % (2 : ℕ) = (1 : ℕ) → ↑(f p) = (1 : ℕ)) (a_1 : ℕ+) ↦
        imo_2025_p3_4 f hBonza step1 step2 step3 step4 a a_1
    have step_final : (f n : ℝ) ≤ 4 * (n : ℝ) := by
      by_cases h_exists : ∃ p : ℕ+, Nat.Prime (p : ℕ) ∧ (p : ℕ) % 2 = 1 ∧ (f p : ℕ) > 1
      .
        have h_fa_a : f n = n := step4 h_exists n
        have h_fa_R : (f n : ℝ) = (n : ℝ) := by exact_mod_cast h_fa_a
        have hn_pos : 0 ≤ (n : ℝ) := by positivity
        linarith
      .
        push_neg at h_exists
        have h_all : ∀ p : ℕ+, Nat.Prime (p : ℕ) → (p : ℕ) % 2 = 1 → (f p : ℕ) = 1 := by
          exact fun (p : ℕ+) (a : Nat.Prime ↑p) (a_1 : ↑p % (2 : ℕ) = (1 : ℕ)) ↦
            imo_2025_p3_5 f h_exists p a a_1
        exact step5 h_all n
    exact step_final
  ·
    intro c hc
    let F_val (n : ℕ) : ℕ :=
      if n % 2 = 1 then 1
      else if n % 4 = 2 then 2
      else 4 * 2 ^ padicValNat 2 n
    have hF_pos : ∀ n : ℕ+, 0 < F_val (n : ℕ) := by
      intro n
      dsimp [F_val]
      split_ifs
      .
        omega
      .
        omega
      .
        positivity
    let F : ℕ+ → ℕ+ := fun n => ⟨F_val (n : ℕ), hF_pos n⟩
    have step6 : IsBonza F := by exact imo_2025_p3_6 IsBonza hisBonza F_val rfl hF_pos F rfl
    have step7_F_val : F_val 4 = 16 := by exact imo_2025_p3_7 F_val rfl
    have step7_F4 : (F (4 : ℕ+) : ℝ) = 16 := by
      have h4 : (F (4 : ℕ+) : ℕ) = 16 := step7_F_val
      exact_mod_cast h4
    have step7 : 4 ≤ c := by exact imo_2025_p3_8 IsBonza c hc F step6 step7_F4
    exact step7

#print axioms imo_2025_p3
