import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 0
set_option pp.showLetValues true
open Finset

lemma putnam_2025_b3_0_1_4 (v : ℕ) (h_pow : 5 ^ (v + 1) = 5 * 5 ^ v) :
  v + 1 ≤ 5 ^ (v + 1) :=
by
  have step1 : v ≥ 0 := Nat.zero_le v
  have step2 : 5 ^ (v + 1) = (1 + 4) ^ (v + 1) := rfl
  have step3_pos : ∀ n : ℕ, 1 ≤ (1 + 4) ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      have h_rfl : (1 + 4) ^ (n + 1) = (1 + 4) ^ n * 5 := rfl
      omega
  have step3 : ∀ n : ℕ, 1 + 4 * n ≤ (1 + 4) ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      have hp : 1 ≤ (1 + 4) ^ n := step3_pos n
      have h_rfl : (1 + 4) ^ (n + 1) = (1 + 4) ^ n * 5 := rfl
      omega
  have step4 : 1 + 4 * (v + 1) ≤ (1 + 4) ^ (v + 1) := step3 (v + 1)
  have step5_1 : 1 + 4 * (v + 1) = 1 + 4 * v + 4 := by ring
  have step5_2 : 1 + 4 * v + 4 = 4 * v + 5 := by ring
  have step5 : 1 + 4 * (v + 1) = 4 * v + 5 := by ring
  have step6_leq : 4 * v + 5 ≤ 5 ^ (v + 1) := by
    calc
      4 * v + 5 = 1 + 4 * (v + 1) := step5.symm
      _ ≤ (1 + 4) ^ (v + 1) := step4
      _ = 5 ^ (v + 1) := step2.symm
  have step6 : 5 ^ (v + 1) ≥ 4 * v + 5 := step6_leq
  have step7 : 4 * v + 5 = v + 3 * v + 5 := by ring
  have step8_1 : 3 * v ≥ 0 := Nat.zero_le (3 * v)
  have step8 : 3 * v + 5 ≥ 5 := by omega
  have step9_1 : 5 > 1 := by decide
  have step9_leq : 1 ≤ 3 * v + 5 := by
    calc
      1 ≤ 5 := by decide
      _ ≤ 3 * v + 5 := step8
  have step9 : 3 * v + 5 ≥ 1 := step9_leq
  have step10_1_leq : v + 1 ≤ v + (3 * v + 5) := Nat.add_le_add_left step9_leq v
  have step10_1 : v + (3 * v + 5) ≥ v + 1 := step10_1_leq
  have step10_leq : v + 1 ≤ 4 * v + 5 := by
    calc
      v + 1 ≤ v + (3 * v + 5) := step10_1_leq
      _ = v + 3 * v + 5 := by ring
      _ = 4 * v + 5 := step7.symm
  have step10 : 4 * v + 5 ≥ v + 1 := step10_leq
  have step11_leq : v + 1 ≤ 5 ^ (v + 1) := by
    calc
      v + 1 ≤ 4 * v + 5 := step10_leq
      _ ≤ 5 ^ (v + 1) := step6_leq
  have step11 : 5 ^ (v + 1) ≥ v + 1 := step11_leq
  have step12 : v + 1 ≤ 5 ^ (v + 1) := step11
  exact step12

lemma putnam_2025_b3_0_1_3 (u : ℕ) :
  u + 1 ≤ 3 ^ (u + 1) :=
by
  induction u with
  | zero =>
    calc 0 + 1 = 1 := by rfl
      _ ≤ 3 := by decide
      _ = 3 ^ 1 := by rfl
      _ = 3 ^ (0 + 1) := by rfl
  | succ k ih =>
    have step3 : k + 2 ≤ 3 ^ (k + 1) + 1 := by
      calc k + 2 = (k + 1) + 1 := by rfl
        _ ≤ 3 ^ (k + 1) + 1 := by omega
    have h_pos : 1 ≤ 3 ^ (k + 1) := by
      have H : ∀ (n : ℕ), 1 ≤ 3 ^ n := by
        intro n
        induction n with
        | zero => exact Nat.le_refl 1
        | succ m ihm =>
          have h_eq : 3 ^ (m + 1) = 3 ^ m * 3 := rfl
          omega
      exact H (k + 1)
    have step4a : 1 ≤ 2 * 3 ^ (k + 1) := by omega
    have step4b : 3 ^ (k + 1) + 1 ≤ 3 ^ (k + 2) := by
      calc 3 ^ (k + 1) + 1 ≤ 3 ^ (k + 1) + 2 * 3 ^ (k + 1) := by omega
        _ = 3 ^ (k + 1) * 3 := by ring
        _ = 3 ^ (k + 2) := rfl
    calc k + 1 + 1 = k + 2 := rfl
      _ ≤ 3 ^ (k + 1) + 1 := step3
      _ ≤ 3 ^ (k + 2) := step4b
      _ = 3 ^ (k + 1 + 1) := rfl

lemma putnam_2025_b3_0_1_2 (m : ℕ) (hm_pos : 1 ≤ m) (hm_gt_0 : 0 < m) :
  0 < m.totient :=
by
  let S_m := (Finset.Icc 1 m).filter (fun k => Nat.gcd k m = 1)
  have step4 : Nat.gcd 1 m = 1 := Nat.gcd_one_left m
  have step5 : 1 ≤ 1 := le_rfl
  have step6 : 1 ≤ 1 ∧ 1 ≤ m := ⟨step5, hm_pos⟩
  have step7 : 1 ∈ Finset.Icc 1 m ∧ Nat.gcd 1 m = 1 := ⟨Finset.mem_Icc.mpr step6, step4⟩
  have step8 : 1 ∈ S_m := Finset.mem_filter.mpr step7
  have step9 : S_m.Nonempty := ⟨1, step8⟩
  have step10 : 0 < S_m.card := Finset.card_pos.mpr step9
  have step11 : 1 ≤ S_m.card := step10
  have step12 : 1 ≤ m.totient := Nat.totient_pos.mpr hm_gt_0
  have step13 : 0 < 1 := Nat.zero_lt_one
  have step14 : 0 < m.totient := lt_of_lt_of_le step13 step12
  exact step14

lemma putnam_2025_b3_0_1_1 (z : ℕ → ℕ) (z_dvd_succ : ∀ (n : ℕ), z n ∣ z (n + 1)) :
  ∀ (a b : ℕ), a ≤ b → z a ∣ z b :=
by
  intro a b h
  induction h with
  | refl =>
    exact dvd_rfl
  | step hc ih =>
    exact dvd_trans ih (z_dvd_succ _)

lemma putnam_2025_b3_0_1_0 (f : ℕ → ℕ) (z : ℕ → ℕ) (z_zero : z 0 = 1)
  (z_succ : ∀ (n : ℕ), z (n + 1) = f (z n))
  (z_ge_one : ∀ (n : ℕ), 1 ≤ z n)
  (h_f_dvd_f : ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → a ∣ b → f a ∣ f b) :
  ∀ (n : ℕ), z n ∣ z (n + 1) :=
by
  intro n
  induction n with
  | zero =>
    change z 0 ∣ z 1
    have step4 : z 0 = 1 := z_zero
    rw [step4]
    exact one_dvd (z 1)
  | succ k ih =>
    change z (k + 1) ∣ z (k + 2)
    have step8 : 1 ≤ z k := z_ge_one k
    have step9 : 1 ≤ z (k + 1) := z_ge_one (k + 1)
    have step10 : 1 ≤ z k ∧ 1 ≤ z (k + 1) ∧ z k ∣ z (k + 1) → f (z k) ∣ f (z (k + 1)) :=
      fun ⟨h1, h2, h3⟩ => h_f_dvd_f (z k) (z (k + 1)) h1 h2 h3
    have step11 : 1 ≤ z k ∧ 1 ≤ z (k + 1) ∧ z k ∣ z (k + 1) := ⟨step8, step9, ih⟩
    have step12 : f (z k) ∣ f (z (k + 1)) := step10 step11
    have step13 : z (k + 1) = f (z k) := z_succ k
    have step14 : z (k + 2) = f (z (k + 1)) := z_succ (k + 1)
    rw [← step13] at step12
    rw [← step14] at step12
    exact step12

lemma putnam_2025_b3_0_1 (S : Set ℕ) (h_nonempty : S.Nonempty) (h_pos : ∀ n ∈ S, 0 < n)
  (h_div : ∀ n ∈ S, ∀ (d : ℕ), 0 < d → d ∣ 2025 ^ n - 15 ^ n → d ∈ S)
  (y : ℕ) (hy : y > 0)
  (f : ℕ → ℕ) (h_f : f = fun n => 2025 ^ n - 15 ^ n)
  (pow_pos_135 : ∀ (n : ℕ), 1 ≤ 135 ^ n)
  (pow_pos_15 : ∀ (n : ℕ), 1 ≤ 15 ^ n)
  (pow_pos_4 : ∀ (n : ℕ), 1 ≤ 4 ^ n)
  (f_eq : ∀ (n : ℕ), f n = 15 ^ n * (135 ^ n - 1))
  (z : ℕ → ℕ) (h_z : z = fun n => Nat.rec 1 (fun x ih => f ih) n)
  (z_zero : z 0 = 1)
  (z_succ : ∀ (n : ℕ), z (n + 1) = f (z n))
  (z_ge_one : ∀ (n : ℕ), 1 ≤ z n) :
  y ∈ S :=
by
  have pow_pos : ∀ (base p : ℕ), 1 ≤ base → 1 ≤ base ^ p := by
    intro base p hb
    induction p with
    | zero => exact Nat.le_refl 1
    | succ p ihp =>
      have h_pow : base ^ (p + 1) = base * base ^ p := by rw [pow_succ, mul_comm]
      rw [h_pow]
      calc 1 = 1 * 1 := by rfl
           _ ≤ base * base ^ p := Nat.mul_le_mul hb ihp
  have h1_in_S : 1 ∈ S := by
    rcases h_nonempty with ⟨u, hu⟩
    have hu_pos : 0 < u := h_pos u hu
    have h1_pos : 0 < 1 := by decide
    exact h_div u hu 1 h1_pos (one_dvd _)
  have h_z_in_S : ∀ n, z n ∈ S := by
    intro n
    induction n with
    | zero =>
      rw [z_zero]
      exact h1_in_S
    | succ k ih =>
      have hzsucc_pos : 0 < z (k + 1) := by
        have := z_ge_one (k + 1)
        omega
      have h_div_z : z (k + 1) ∣ 2025 ^ z k - 15 ^ z k := by
        have h3 : z (k + 1) = 2025 ^ z k - 15 ^ z k := by rw [z_succ k, h_f]
        rw [← h3]
      exact h_div (z k) ih (z (k + 1)) hzsucc_pos h_div_z
  have X_sub_one_dvd : ∀ X q, 1 ≤ X → ∃ k, X ^ q - 1 = (X - 1) * k := by
    intro X q hX
    induction q with
    | zero =>
      use 0
      rw [pow_zero, Nat.sub_self, mul_zero]
    | succ q ih =>
      rcases ih with ⟨k, hk⟩
      use X * k + 1
      have H1 : X ^ (q + 1) - 1 = X * (X ^ q) - 1 := by
        have h_pow : X ^ (q + 1) = X * X ^ q := by rw [pow_succ, mul_comm]
        rw [h_pow]
      have H2 : X * X ^ q - 1 = X * (X ^ q - 1) + (X - 1) := by
        have hq1 : 1 ≤ X ^ q := pow_pos X q hX
        have hX_ext : X * 1 ≤ X * X ^ q := Nat.mul_le_mul_left _ hq1
        rw [mul_one] at hX_ext
        have h_sub : X * X ^ q - X = X * (X ^ q - 1) := by
          have h_distRIB : X * (X ^ q - 1) = X * X ^ q - X * 1 := Nat.mul_sub_left_distrib X (X ^ q) 1
          rw [mul_one] at h_distRIB
          exact h_distRIB.symm
        omega
      have H3 : X * ((X - 1) * k) = (X - 1) * (X * k) := by
        calc X * ((X - 1) * k) = X * (X - 1) * k := by rw [← mul_assoc]
             _ = (X - 1) * X * k := by rw [mul_comm X (X - 1)]
             _ = (X - 1) * (X * k) := by rw [mul_assoc]
      have H4 : X * ((X - 1) * k) + (X - 1) = (X - 1) * (X * k + 1) := by
        rw [H3]
        nth_rw 2 [← mul_one (X - 1)]
        have hd := Nat.mul_add (X - 1) (X * k) 1
        exact hd.symm
      rw [H1, H2, hk, H4]
  have h_f_dvd_f : ∀ a b, 1 ≤ a → 1 ≤ b → a ∣ b → f a ∣ f b := by
    intro a b _ _ hdvd
    rcases hdvd with ⟨q, hq_eq⟩
    have hq : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
      .
        rw [hq0, mul_zero] at hq_eq; omega
      .
        exact hq_pos
    rw [f_eq a, f_eq b, hq_eq]
    have h1 : 15 ^ a ∣ 15 ^ (a * q) := by
      apply pow_dvd_pow
      calc a = a * 1 := (mul_one a).symm
           _ ≤ a * q := Nat.mul_le_mul_left a hq
    have h2 : 135 ^ a - 1 ∣ 135 ^ (a * q) - 1 := by
      have h_pow_mul : 135 ^ (a * q) = (135 ^ a) ^ q := by rw [pow_mul]
      rw [h_pow_mul]
      let X := 135 ^ a
      have hX : 1 ≤ X := pow_pos 135 a (by decide)
      rcases X_sub_one_dvd X q hX with ⟨k, hk⟩
      use k
    exact mul_dvd_mul h1 h2
  have z_dvd_succ : ∀ n, z n ∣ z (n + 1) := by exact putnam_2025_b3_0_1_0 f z z_zero z_succ z_ge_one h_f_dvd_f
  have z_dvd_of_le : ∀ a b, a ≤ b → z a ∣ z b := by exact putnam_2025_b3_0_1_1 z z_dvd_succ
  have pow_15_ge : ∀ x, x ≤ 15 ^ x := by
    intro x
    induction x with
    | zero => exact Nat.zero_le _
    | succ x ihx =>
      have h1 : 15 ^ x + 1 ≤ 15 * 15 ^ x := by
        have : 1 ≤ 15 ^ x := pow_pos 15 x (by decide)
        calc 15 ^ x + 1 ≤ 15 ^ x + 15 ^ x := by omega
             _ = 2 * 15 ^ x := by ring
             _ ≤ 15 * 15 ^ x := Nat.mul_le_mul_right _ (by decide)
      have h_pow : 15 ^ (x + 1) = 15 * 15 ^ x := by rw [pow_succ, mul_comm]
      calc x + 1 ≤ 15 ^ x + 1 := by omega
           _ ≤ 15 * 15 ^ x := h1
           _ = 15 ^ (x + 1) := h_pow.symm
  have pow_135_ge : ∀ x, 1 ≤ x → 134 ≤ 135 ^ x - 1 := by
    intro x hx
    have h_135_pos : 135 ≤ 135 ^ x := by
      cases x with
      | zero => contradiction
      | succ x =>
        clear hx
        induction x with
        | zero =>
          exact Nat.le_refl 135
        | succ x ih =>
          have h_pow : 135 ^ (x + 1 + 1) = 135 ^ (x + 1) * 135 := by rw [pow_succ]
          calc 135 ≤ 135 ^ (x + 1) := ih
               _ = 135 ^ (x + 1) * 1 := (mul_one _).symm
               _ ≤ 135 ^ (x + 1) * 135 := Nat.mul_le_mul_left _ (by decide)
               _ = 135 ^ (x + 1 + 1) := h_pow.symm
    omega
  have f_ge_succ : ∀ x, 1 ≤ x → x + 1 ≤ f x := by
    intro x hx
    have h15 : x ≤ 15 ^ x := pow_15_ge x
    have h135 : 134 ≤ 135 ^ x - 1 := pow_135_ge x hx
    rw [f_eq]
    calc x + 1 ≤ x + 133 * x := by omega
         _ = x * 134 := by ring
         _ ≤ 15 ^ x * 134 := Nat.mul_le_mul_right 134 h15
         _ ≤ 15 ^ x * (135 ^ x - 1) := Nat.mul_le_mul_left (15 ^ x) h135
  have z_ge_id : ∀ n, n ≤ z n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hz_succ : z (k + 1) = f (z k) := z_succ k
      rw [hz_succ]
      have hf : z k + 1 ≤ f (z k) := f_ge_succ (z k) (z_ge_one k)
      omega
  have extract_factor : ∀ p y', 2 ≤ p → 1 ≤ y' → ∃ k m, y' = p^k * m ∧ ¬(p ∣ m) := by
    intro p y' hp
    induction y' using Nat.strong_induction_on with
    | h y' ih =>
      intro hy'
      by_cases hdiv : p ∣ y'
      .
        have hy_pos : 0 < y' := by omega
        have hp_pos : 0 < p := by omega
        have hp_le : p ≤ y' := Nat.le_of_dvd hy_pos hdiv
        have hp_div_lt : y' / p < y' := Nat.div_lt_self hy_pos (by omega)
        have hp_div_pos : 1 ≤ y' / p := Nat.div_pos hp_le hp_pos
        rcases ih (y' / p) hp_div_lt hp_div_pos with ⟨k, m, heq, hndiv⟩
        use k + 1, m
        constructor
        .
          have h_pow : p ^ (k + 1) = p * p ^ k := by rw [pow_succ, mul_comm]
          calc y' = p * (y' / p) := (Nat.mul_div_cancel' hdiv).symm
               _ = p * (p ^ k * m) := by rw [heq]
               _ = (p * p ^ k) * m := by rw [← mul_assoc]
               _ = p ^ (k + 1) * m := by rw [h_pow]
        .
          exact hndiv
      .
        use 0, y'
        constructor
        .
          rw [pow_zero, one_mul]
        .
          exact hdiv
  have H_P : ∀ target, 1 ≤ target → ∃ N_target, target ∣ z N_target := by
    intro target
    induction target using Nat.strong_induction_on with
    | h current ih =>
      intro h_current
      by_cases h_current_one : current = 1
      .
        subst h_current_one
        use 0
        exact one_dvd _
      .
        have hc_gt_1 : 1 < current := by omega
        have h3 : 2 ≤ 3 := by decide
        have hy_pos : 1 ≤ current := by omega
        rcases extract_factor 3 current h3 hy_pos with ⟨u, m1, h_y_eq, hm1_ndiv3⟩
        have hm1_pos : 1 ≤ m1 := by
          rcases Nat.eq_zero_or_pos m1 with hm1 | hm1
          .
            rw [hm1, mul_zero] at h_y_eq; omega
          .
            exact hm1
        have h5 : 2 ≤ 5 := by decide
        rcases extract_factor 5 m1 h5 hm1_pos with ⟨v, m, h_m1_eq, hm_ndiv5⟩
        have hm_pos : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with hm | hm
          .
            rw [hm, mul_zero] at h_m1_eq; omega
          .
            exact hm
        have h_y_final : current = 3^u * 5^v * m := by
          rw [h_y_eq, h_m1_eq, ← mul_assoc]
        have hm_ndiv3 : ¬(3 ∣ m) := by
          intro h_div3
          apply hm1_ndiv3
          rcases h_div3 with ⟨q, hq⟩
          rw [h_m1_eq, hq]
          use 5^v * q
          have H_comm : 5 ^ v * (3 * q) = 3 * (5 ^ v * q) := by ring
          rw [H_comm]
        have hc3 : Nat.Coprime m 3 := by
          have hg : Nat.gcd m 3 ∣ 3 := Nat.gcd_dvd_right m 3
          have hdvd : Nat.gcd m 3 = 1 ∨ Nat.gcd m 3 = 3 := by
            rcases (Nat.dvd_prime Nat.prime_three).mp hg with h | h
            .
              left; exact h
            .
              right; exact h
          rcases hdvd with h | h
          .
            exact h
          .
            exfalso; apply hm_ndiv3
            have hm_gcd : Nat.gcd m 3 ∣ m := Nat.gcd_dvd_left m 3
            rw [h] at hm_gcd
            exact hm_gcd
        have hc5 : Nat.Coprime m 5 := by
          have hg : Nat.gcd m 5 ∣ 5 := Nat.gcd_dvd_right m 5
          have hdvd : Nat.gcd m 5 = 1 ∨ Nat.gcd m 5 = 5 := by
            rcases (Nat.dvd_prime Nat.prime_five).mp hg with h | h
            .
              left; exact h
            .
              right; exact h
          rcases hdvd with h | h
          .
            exact h
          .
            exfalso; apply hm_ndiv5
            have hm_gcd : Nat.gcd m 5 ∣ m := Nat.gcd_dvd_left m 5
            rw [h] at hm_gcd
            exact hm_gcd
        have hc15 : Nat.Coprime m 15 := by
          have h15 : 15 = 3 * 5 := by rfl
          rw [h15]
          exact Nat.Coprime.mul_right hc3 hc5
        have hc45 : Nat.Coprime m 45 := by
          have h45 : 45 = 3 * 15 := by rfl
          rw [h45]
          exact Nat.Coprime.mul_right hc3 hc15
        have hc135 : Nat.Coprime m 135 := by
          have h135 : 135 = 3 * 45 := by rfl
          rw [h135]
          exact Nat.Coprime.mul_right hc3 hc45
        have h_euler_dvd : m ∣ 135 ^ Nat.totient m - 1 := by
          by_cases m_eq_1 : m = 1
          .
            subst m_eq_1; exact one_dvd _
          .
            have hm_gt_1 : 1 < m := by omega
            have hc135_symm : Nat.Coprime 135 m := hc135.symm
            have euler_eq : 135 ^ Nat.totient m % m = 1 % m := Nat.ModEq.pow_totient hc135_symm
            rw [Nat.mod_eq_of_lt hm_gt_1] at euler_eq
            have h_div_mod := Nat.div_add_mod (135 ^ Nat.totient m) m
            rw [euler_eq] at h_div_mod
            use 135 ^ Nat.totient m / m
            omega
        have h_totient_lt : Nat.totient m < current := by
          by_cases hm1 : m = 1
          .
            rw [hm1]
            have h_tot : Nat.totient 1 = 1 := by rfl
            rw [h_tot]
            omega
          .
            have hm_gt_1 : 1 < m := by omega
            have h_tot : Nat.totient m < m := by
              apply Nat.totient_lt
              exact hm_gt_1
            have h3_pos : 1 ≤ 3^u := pow_pos 3 u (by decide)
            have h5_pos : 1 ≤ 5^v := pow_pos 5 v (by decide)
            have hm_le_y : m ≤ current := by
              have h_y : current = (3^u * 5^v) * m := by
                calc current = 3^u * 5^v * m := h_y_final
                     _ = (3^u * 5^v) * m := by ring
              rw [h_y]
              nth_rw 1 [← one_mul m]
              apply Nat.mul_le_mul_right
              calc 1 = 1 * 1 := by rfl
                   _ ≤ 3^u * 5^v := Nat.mul_le_mul h3_pos h5_pos
            omega
        have hm_gt_0 : 0 < m := by omega
        have h_tot_pos_m : 0 < Nat.totient m := by exact putnam_2025_b3_0_1_2 m hm_pos hm_pos
        have h_tot_pos : 1 ≤ Nat.totient m := by omega
        rcases ih (Nat.totient m) h_totient_lt h_tot_pos with ⟨K, hK⟩
        have hu_le_y : u ≤ current := by
          have hu_bound : u ≤ 3 ^ u := by
            induction u with
            | zero => exact Nat.zero_le _
            | succ u ihu =>
              have h_pow : 3 ^ (u + 1) = 3 * 3 ^ u := by rw [pow_succ, mul_comm]
              exact putnam_2025_b3_0_1_3 u
          have h3_pos : 1 ≤ 3^u := pow_pos 3 u (by decide)
          have h5_pos : 1 ≤ 5^v := pow_pos 5 v (by decide)
          have h2 : 3^u ≤ 3^u * 5^v * m := by
            calc 3^u = 3^u * 1 := by ring
                 _ ≤ 3^u * (5^v * m) := by
                   apply Nat.mul_le_mul_left
                   calc 1 = 1 * 1 := by rfl
                        _ ≤ 5^v * m := Nat.mul_le_mul h5_pos hm_pos
                 _ = 3^u * 5^v * m := by ring
          omega
        have hv_le_y : v ≤ current := by
          have hv_bound : v ≤ 5 ^ v := by
            induction v with
            | zero => exact Nat.zero_le _
            | succ v ihv =>
              have h_pow : 5 ^ (v + 1) = 5 * 5 ^ v := by rw [pow_succ, mul_comm]
              exact putnam_2025_b3_0_1_4 v h_pow
          have h3_pos : 1 ≤ 3^u := pow_pos 3 u (by decide)
          have h5_pos : 1 ≤ 5^v := pow_pos 5 v (by decide)
          have h2 : 5^v ≤ 3^u * 5^v * m := by
            calc 5^v = 1 * 5^v := by ring
                 _ ≤ (3^u * m) * 5^v := by
                   apply Nat.mul_le_mul_right
                   calc 1 = 1 * 1 := by rfl
                        _ ≤ 3^u * m := Nat.mul_le_mul h3_pos hm_pos
                 _ = 3^u * 5^v * m := by ring
          omega
        let N := max K current
        have hN_K : K ≤ N := le_max_left K current
        have hNy_y : current ≤ N := le_max_right K current
        have h_z_K_dvd : z K ∣ z N := z_dvd_of_le K N hN_K
        have h_tot_dvd_z : Nat.totient m ∣ z N := dvd_trans hK h_z_K_dvd
        rcases h_tot_dvd_z with ⟨r, hr⟩
        have h_135_tot_dvd : 135 ^ Nat.totient m - 1 ∣ 135 ^ z N - 1 := by
          rw [hr, pow_mul]
          let X := 135 ^ Nat.totient m
          have hX : 1 ≤ X := pow_pos 135 _ (by decide)
          rcases X_sub_one_dvd X r hX with ⟨k, hk⟩
          use k
        have h_m_dvd_135z : m ∣ 135 ^ z N - 1 := dvd_trans h_euler_dvd h_135_tot_dvd
        have h_zNy_ge_y : current ≤ z N := by
          calc current ≤ N := hNy_y
               _ ≤ z N := z_ge_id N
        have h_15y_dvd_15z : 15 ^ current ∣ 15 ^ z N := pow_dvd_pow 15 h_zNy_ge_y
        have h_c_dvd_15z : 3^u * 5^v ∣ 15 ^ z N := by
          have h3 : 3^u ∣ 3^current := pow_dvd_pow 3 hu_le_y
          have h5 : 5^v ∣ 5^current := pow_dvd_pow 5 hv_le_y
          have h15 : 15 ^ current = 3 ^ current * 5 ^ current := by
            have : 15 = 3 * 5 := rfl
            rw [this, Nat.mul_pow]
          have h_mul : 3^u * 5^v ∣ 3^current * 5^current := mul_dvd_mul h3 h5
          rw [← h15] at h_mul
          exact dvd_trans h_mul h_15y_dvd_15z
        have h_y_dvd_f : current ∣ f (z N) := by
          rcases h_c_dvd_15z with ⟨q1, hq1⟩
          rcases h_m_dvd_135z with ⟨q2, hq2⟩
          have h_f_val : f (z N) = 15 ^ z N * (135 ^ z N - 1) := f_eq (z N)
          rw [h_f_val, hq1, hq2]
          have : (3^u * 5^v * q1) * (m * q2) = (3^u * 5^v * m) * (q1 * q2) := by ring
          rw [this, ← h_y_final]
          exact dvd_mul_right current _
        have h_y_dvd_zNy : current ∣ z (N + 1) := by
          have hz_Ny : z (N + 1) = f (z N) := z_succ N
          rw [hz_Ny]
          exact h_y_dvd_f
        exact ⟨N + 1, h_y_dvd_zNy⟩
  have hy_ge1 : 1 ≤ y := by omega
  rcases H_P y hy_ge1 with ⟨Ny, hNy⟩
  rcases Ny with _ | N
  .
    have hy1 : y ∣ z 0 := hNy
    have h_z0 : z 0 = 1 := z_zero
    rw [h_z0] at hy1
    have h_one_pos : 0 < 1 := by decide
    have hy_le_1 : y ≤ 1 := Nat.le_of_dvd h_one_pos hy1
    have h_y_one : y = 1 := by omega
    subst h_y_one
    exact h1_in_S
  .
    have hz_Ny : z (N + 1) = f (z N) := z_succ N
    rw [hz_Ny, h_f] at hNy
    have hz_in_S : z N ∈ S := h_z_in_S N
    exact h_div (z N) hz_in_S y hy hNy

lemma putnam_2025_b3_0_0 (n : ℕ) (H3 : 1 ≤ 135 ^ n) (H4 : 135 ^ n = 135 ^ n - 1 + 1) :
  15 ^ n * 135 ^ n - 15 ^ n = 15 ^ n * (135 ^ n - 1) :=
by
  have _h_underflow : 1 ≤ 135 ^ n := H3
  have _h_split : 135 ^ n = 135 ^ n - 1 + 1 := H4
  have h_distrib : 15 ^ n * (135 ^ n - 1) = 15 ^ n * 135 ^ n - 15 ^ n * 1 :=
    Nat.mul_sub_left_distrib (15 ^ n) (135 ^ n) 1
  have h_mul_one : 15 ^ n * 1 = 15 ^ n := mul_one (15 ^ n)
  rw [h_mul_one] at h_distrib
  exact h_distrib.symm

lemma putnam_2025_b3_0 (S : Set ℕ) (h_nonempty : S.Nonempty) (h_pos : ∀ n ∈ S, 0 < n) (h_div : ∀ n ∈ S, ∀ (d : ℕ), 0 < d → d ∣ 2025 ^ n - 15 ^ n → d ∈ S) :
  ∀ y > 0, y ∈ S :=
by
  intro y hy
  let f := fun (n : ℕ) => 2025 ^ n - 15 ^ n
  have pow_pos_135 : ∀ n, 1 ≤ 135^n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      calc 1 = 1 * 1 := rfl
      _ ≤ 135^n * 135 := Nat.mul_le_mul ih (by decide)
      _ = 135^n * 135^1 := by rw [pow_one]
      _ = 135^(n+1) := by rw [← pow_add]
  have pow_pos_15 : ∀ n, 1 ≤ 15^n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      calc 1 = 1 * 1 := rfl
      _ ≤ 15^n * 15 := Nat.mul_le_mul ih (by decide)
      _ = 15^n * 15^1 := by rw [pow_one]
      _ = 15^(n+1) := by rw [← pow_add]
  have pow_pos_4 : ∀ n, 1 ≤ 4^n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      calc 1 = 1 * 1 := rfl
      _ ≤ 4^n * 4 := Nat.mul_le_mul ih (by decide)
      _ = 4^n * 4^1 := by rw [pow_one]
      _ = 4^(n+1) := by rw [← pow_add]
  have f_eq : ∀ n, f n = 15^n * (135^n - 1) := by
    intro n
    calc f n = 2025^n - 15^n := rfl
    _ = (15 * 135)^n - 15^n := rfl
    _ = 15^n * 135^n - 15^n := by rw [mul_pow]
    _ = 15^n * (135^n - 1) := by
      have H3 : 1 ≤ 135^n := pow_pos_135 n
      have H4 : 135^n = 135^n - 1 + 1 := by omega
      exact putnam_2025_b3_0_0 n (pow_pos_135 n) H4
  let z : ℕ → ℕ := fun n => Nat.rec 1 (fun _ ih => f ih) n
  have z_zero : z 0 = 1 := rfl
  have z_succ : ∀ n, z (n + 1) = f (z n) := fun n => rfl
  have z_ge_one : ∀ n, 1 ≤ z n := by
    intro n
    induction n with
    | zero => exact Nat.le_refl 1
    | succ k ih =>
      have eq : z (k + 1) = 15 ^ z k * (135 ^ z k - 1) := by rw [z_succ, f_eq]
      have p1 : 1 ≤ 15 ^ z k := pow_pos_15 (z k)
      have p2 : 1 ≤ 135 ^ z k - 1 := by
        have h_pow : 135^1 ≤ 135^(z k) := Nat.pow_le_pow_right (by decide) ih
        omega
      rw [eq]
      have hw1 : 1 * (135 ^ z k - 1) ≤ 15 ^ z k * (135 ^ z k - 1) := Nat.mul_le_mul_right _ p1
      have hw2 : 1 * 1 ≤ 1 * (135 ^ z k - 1) := Nat.mul_le_mul_left 1 p2
      omega
  exact putnam_2025_b3_0_1 S h_nonempty h_pos h_div y hy f rfl pow_pos_135 pow_pos_15 pow_pos_4 f_eq z rfl z_zero z_succ z_ge_one

theorem putnam_2025_b3 :
    ∀ S : Set ℕ,
      S.Nonempty →
      (∀ n ∈ S, 0 < n) →
      (∀ n ∈ S, ∀ d : ℕ, 0 < d → d ∣ (2025 ^ n - 15 ^ n) → d ∈ S) →
      S = {n : ℕ | 0 < n} := by
  intro S h_nonempty h_pos h_div
  apply Set.ext
  intro x
  constructor
  .
    intro hx
    exact h_pos x hx
  .
    intro hx_pos
    have H_all : ∀ y > 0, y ∈ S := by exact putnam_2025_b3_0 S h_nonempty h_pos h_div
    exact H_all x hx_pos

#print axioms putnam_2025_b3
