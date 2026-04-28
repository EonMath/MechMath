import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 0
set_option pp.showLetValues true
open Finset BigOperators
abbrev modInv (p : ℕ) (k : ℕ) : ℕ := ZMod.val ((k : ZMod p)⁻¹)
abbrev descentCount (p : ℕ) : ℕ :=
  #{k ∈ Finset.Icc 1 (p - 2) | modInv p (k + 1) < modInv p k}

lemma putnam_2025_b5_25_0_0 (a b : ℕ) :
  ∑ i ∈ Icc a b, (a + b - i) = ∑ i ∈ Icc a b, i := by
  refine sum_bij (fun i _ => a + b - i) ?_ ?_ ?_ ?_
  .
    simp only [mem_Icc]
    intro i ⟨h1, h2⟩
    omega
  .
    simp only [mem_Icc]
    intro i1 ⟨h1, h2⟩ i2 ⟨h3, h4⟩ h_eq
    omega
  .
    simp only [mem_Icc]
    intro j ⟨h1, h2⟩
    refine ⟨a + b - j, ?_, ?_⟩
    .
      omega
    .
      omega
  .
    intro i hi
    rfl

lemma putnam_2025_b5_25_0
  (p : ℕ)
  (hp_prime : Nat.Prime p)
  (hp_gt : (3 : ℕ) < p)
  (hp_ge : (11 : ℕ) ≤ p)
  (m : ℕ)
  (h_m : m = (p - (1 : ℕ)) / (2 : ℕ))
  (p_ge_11 : (11 : ℕ) ≤ p)
  (m_eq : m = (p - (1 : ℕ)) / (2 : ℕ))
  (p_ge_1 : (1 : ℕ) ≤ p)
  (m_ge_1 : (1 : ℕ) ≤ m)
  (p_ge_m : m ≤ p)
  (a : ℕ)
  (h_a : a = p - m)
  (b : ℕ)
  (h_b : b = p - (1 : ℕ)) :
  (2 : ℕ) * ∑ i ∈ Icc a b, i = (Icc a b).card * (a + b) := by
  have H1 : ∑ i ∈ Icc a b, (a + b - i) = ∑ i ∈ Icc a b, i := by
    exact putnam_2025_b5_25_0_0 a b
  calc
    (2 : ℕ) * ∑ i ∈ Icc a b, i = (∑ i ∈ Icc a b, i) + ∑ i ∈ Icc a b, (a + b - i) := by rw [H1, two_mul]
    _ = ∑ i ∈ Icc a b, (i + (a + b - i)) := by rw [← Finset.sum_add_distrib]
    _ = ∑ i ∈ Icc a b, (a + b) := Finset.sum_congr rfl (fun x hx => by rw [Finset.mem_Icc] at hx; omega)
    _ = (Icc a b).card * (a + b) := by simp only [Finset.sum_const, smul_eq_mul]

lemma putnam_2025_b5_25
  (p : ℕ)
  (hp_prime : Nat.Prime p)
  (hp_gt : (3 : ℕ) < p)
  (hp_ge : (11 : ℕ) ≤ p)
  (m : ℕ)
  (h_m : m = (p - (1 : ℕ)) / (2 : ℕ))
  (T : Finset ℕ)
  (h_T : T = Icc (p - m) (p - (1 : ℕ)))
  (hT_card : T.card = m) :
  (2 : ℕ) * ∑ i ∈ T, i = m * ((2 : ℕ) * p - m - (1 : ℕ)) := by
  have p_ge_11 : (11 : ℕ) ≤ p := hp_ge
  have m_eq : m = (p - (1 : ℕ)) / (2 : ℕ) := h_m
  have p_ge_1 : 1 ≤ p := by omega
  have m_ge_1 : 1 ≤ m := by omega
  have p_ge_m : m ≤ p := by omega
  let a := p - m
  let b := p - (1 : ℕ)
  have step3 : T = Icc a b := h_T
  have step4 : (2 : ℕ) * ∑ i ∈ Icc a b, i = (Icc a b).card * (a + b) := by
    apply putnam_2025_b5_25_0 p hp_prime hp_gt hp_ge m h_m p_ge_11 m_eq p_ge_1 m_ge_1 p_ge_m a rfl b rfl
  have step5 : (2 : ℕ) * ∑ i ∈ T, i = T.card * (a + b) := by
    rw [step3]
    exact step4
  have step6 : (2 : ℕ) * ∑ i ∈ T, i = m * (a + b) := by
    rw [step5, hT_card]
  have step7 : a + b = (p - m) + (p - (1 : ℕ)) := rfl
  have step8 : (p - m) + (p - (1 : ℕ)) = ((p - m) + p) - (1 : ℕ) := by
    have this_ : ∀ x y z : ℕ, z ≤ y → x + (y - z) = (x + y) - z := by intros; omega
    apply this_
    exact p_ge_1
  have step9 : (p - m) + p = p + (p - m) := by rw [add_comm]
  have step10 : (p - m) + (p - (1 : ℕ)) = (p + (p - m)) - (1 : ℕ) := by
    rw [step8, step9]
  have step11 : p + (p - m) = (p + p) - m := by
    have this_ : ∀ x y z : ℕ, z ≤ y → x + (y - z) = (x + y) - z := by intros; omega
    apply this_
    exact p_ge_m
  have step12 : (p - m) + (p - (1 : ℕ)) = ((p + p) - m) - (1 : ℕ) := by
    rw [step10, step11]
  have step13 : p + p = (2 : ℕ) * p := by omega
  have step14 : (p - m) + (p - (1 : ℕ)) = ((2 : ℕ) * p - m) - (1 : ℕ) := by
    rw [step12, step13]
  have step15 : ((2 : ℕ) * p - m) - (1 : ℕ) = (2 : ℕ) * p - m - (1 : ℕ) := rfl
  have step16 : (2 : ℕ) * ∑ i ∈ T, i = m * ((2 : ℕ) * p - m - (1 : ℕ)) := by
    calc
      (2 : ℕ) * ∑ i ∈ T, i = m * (a + b) := step6
      _ = m * ((p - m) + (p - (1 : ℕ))) := by rfl
      _ = m * (((2 : ℕ) * p - m) - (1 : ℕ)) := by rw [step14]
      _ = m * ((2 : ℕ) * p - m - (1 : ℕ)) := by rfl
  exact step16

lemma putnam_2025_b5_23 (S T : Finset ℕ) :
  ∑ x ∈ S, x = ∑ x ∈ S ∩ T, x + ∑ x ∈ S \ T, x := by
  have h_disj : Disjoint (S ∩ T) (S \ T) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb heq
    rw [Finset.mem_inter] at ha
    rw [Finset.mem_sdiff] at hb
    have ha_in_T : a ∈ T := ha.2
    have hb_not_in_T : b ∉ T := hb.2
    rw [heq] at ha_in_T
    exact hb_not_in_T ha_in_T
  have h_union : (S ∩ T) ∪ (S \ T) = S := by
    ext a
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    .
      intro h
      exact Or.elim h (fun h1 => h1.1) (fun h2 => h2.1)
    .
      intro hS
      by_cases hT : a ∈ T
      .
        exact Or.inl ⟨hS, hT⟩
      .
        exact Or.inr ⟨hS, hT⟩
  have h_sum : ∑ x ∈ (S ∩ T) ∪ (S \ T), x = ∑ x ∈ S ∩ T, x + ∑ x ∈ S \ T, x :=
    Finset.sum_union h_disj
  rw [h_union] at h_sum
  exact h_sum

lemma putnam_2025_b5_22 (p m : ℕ) (S T : Finset ℕ) :
  ∑ _x ∈ T \ S, (p - m) = (T \ S).card * (p - m) := by
  simp only [Finset.sum_const, smul_eq_mul, nsmul_eq_mul, Nat.cast_id]

lemma putnam_2025_b5_20 (S T : Finset ℕ) (eq_inter : T ∩ S = S ∩ T) :
  (T \ S).card = T.card - (S ∩ T).card := by
  have h9 : T = (T \ S) ∪ (T ∩ S) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have h14 : (T \ S) ∩ (T ∩ S) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hx
    tauto
  have h15 : T.card = ((T \ S) ∪ (T ∩ S)).card := by
    exact congrArg Finset.card h9
  have h16 : T.card = (T \ S).card + (T ∩ S).card := by
    have hc := Finset.card_union_add_card_inter (T \ S) (T ∩ S)
    have hempty : ((T \ S) ∩ (T ∩ S)).card = 0 := by
      rw [h14, Finset.card_empty]
    omega
  have h17 : T.card - (T ∩ S).card = (T \ S).card + (T ∩ S).card - (T ∩ S).card := by
    omega
  have h18 : T.card - (T ∩ S).card = (T \ S).card := by
    omega
  have h19 : (T \ S).card = T.card - (T ∩ S).card := h18.symm
  rw [eq_inter] at h19
  exact h19

lemma putnam_2025_b5_27
  (p : ℕ)
  (hp_prime : Nat.Prime p)
  (hp_gt : (3 : ℕ) < p)
  (hp_ge : (11 : ℕ) ≤ p)
  (_hp_pos : (0 : ℤ) < (p : ℤ))
  (m : ℕ)
  (hm : m = (p - (1 : ℕ)) / (2 : ℕ))
  (R : ℕ → ℤ)
  (hR : R = fun (k : ℕ) => (modInv p (k * (k + (1 : ℕ))) : ℤ))
  (R_nat : ℕ → ℕ)
  (hR_nat : R_nat = fun (k : ℕ) => modInv p (k * (k + (1 : ℕ))))
  (S : Finset ℕ)
  (hS : S = image R_nat (Icc (1 : ℕ) m))
  (c1 : ((∑ y ∈ S, y) : ℤ) = ∑ y ∈ S, (y : ℤ))
  (heq_sum : ∑ y ∈ S, (y : ℤ) = ∑ k ∈ Icc (1 : ℕ) m, R k) :
  (((2 : ℕ) * ∑ y ∈ S, y) : ℤ) = (2 : ℤ) * ∑ k ∈ Icc (1 : ℕ) m, R k := by
  push_cast
  rw [heq_sum]

lemma putnam_2025_b5_21 (p m : ℕ) (S T : Finset ℕ) :
  ∑ _x ∈ S \ T, (p - m - (1 : ℕ)) = (S \ T).card * (p - m - (1 : ℕ)) :=
by
  simp only [Finset.sum_const, smul_eq_mul, nsmul_eq_mul]

lemma putnam_2025_b5_18_1 (p : ℕ) (hp_prime : Nat.Prime p) (hp_gt : (3 : ℕ) < p) (hp_ge : (11 : ℕ) ≤ p)
    (m : ℕ) (h_m : m = (p - (1 : ℕ)) / (2 : ℕ))
    [h_prime : Fact (Nat.Prime p)] [h_this : NeZero p]
    (k : ℕ) (hk : (1 : ℕ) ≤ k ∧ k ≤ m)
    (h_nz : (k : ZMod p) * ((k : ZMod p) + ((1 : ℕ) : ZMod p)) ≠ (0 : ZMod p)) :
    (1 : ℕ) ≤ modInv p (k * (k + (1 : ℕ))) ∧ modInv p (k * (k + (1 : ℕ))) ≤ p - (1 : ℕ) := by
  have hx : ((k * (k + (1 : ℕ)) : ℕ) : ZMod p) = (k : ZMod p) * ((k : ZMod p) + ((1 : ℕ) : ZMod p)) := by
    push_cast
    rfl
  have hx_ne_zero : ((k * (k + (1 : ℕ)) : ℕ) : ZMod p) ≠ 0 := by
    rw [hx]
    exact h_nz
  have hinv_ne_zero : (((k * (k + (1 : ℕ)) : ℕ) : ZMod p)⁻¹) ≠ 0 := by
    exact inv_ne_zero hx_ne_zero
  have hl1 : (1 : ℕ) ≤ modInv p (k * (k + (1 : ℕ))) := by
    have h_ne_zero : modInv p (k * (k + (1 : ℕ))) ≠ 0 := by
      intro h
      have ht1 : (ZMod.val (((k * (k + (1 : ℕ)) : ℕ) : ZMod p)⁻¹) : ZMod p) = (((k * (k + (1 : ℕ)) : ℕ) : ZMod p)⁻¹) := by simp
      have ht2 : (ZMod.val (((k * (k + (1 : ℕ)) : ℕ) : ZMod p)⁻¹) : ZMod p) = (0 : ZMod p) := by
        have hd : (ZMod.val (((k * (k + (1 : ℕ)) : ℕ) : ZMod p)⁻¹) : ZMod p) = ((modInv p (k * (k + (1 : ℕ)))) : ZMod p) := rfl
        rw [hd, h, Nat.cast_zero]
      have h_zero : (((k * (k + (1 : ℕ)) : ℕ) : ZMod p)⁻¹) = 0 := by
        rw [← ht1, ht2]
      exact hinv_ne_zero h_zero
    omega
  have hl2 : modInv p (k * (k + (1 : ℕ))) ≤ p - (1 : ℕ) := by
    have h_lt : modInv p (k * (k + (1 : ℕ))) < p := ZMod.val_lt (((k * (k + (1 : ℕ)) : ℕ) : ZMod p)⁻¹)
    omega
  exact ⟨hl1, hl2⟩

lemma putnam_2025_b5_18_0 (p : ℕ) (hp_prime : Nat.Prime p) (hp_gt : (3 : ℕ) < p) (hp_ge : (11 : ℕ) ≤ p)
  (m : ℕ) (h_m : m = (p - (1 : ℕ)) / (2 : ℕ))
  [h_prime : Fact (Nat.Prime p)] [h_this : NeZero p]
  (k : ℕ) (hk : (1 : ℕ) ≤ k ∧ k ≤ m) :
  (k : ZMod p) * ((k : ZMod p) + ((1 : ℕ) : ZMod p)) ≠ (0 : ZMod p) := by
  have hk0 : (k : ZMod p) ≠ (0 : ZMod p) := by
    intro h
    have hk_lt_p : k < p := by omega
    have hdvd : p ∣ k := (CharP.cast_eq_zero_iff (ZMod p) p k).mp h
    have hk_eq_0 : k = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hk_lt_p
    omega
  have hk1 : (k : ZMod p) + ((1 : ℕ) : ZMod p) ≠ (0 : ZMod p) := by
    intro h
    have h_add : ((k + 1 : ℕ) : ZMod p) = (0 : ZMod p) := by
      rw [Nat.cast_add]
      exact h
    have hk1_lt_p : k + 1 < p := by omega
    have hdvd : p ∣ (k + 1) := (CharP.cast_eq_zero_iff (ZMod p) p (k + 1)).mp h_add
    have hk1_eq_0 : k + 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hk1_lt_p
    omega
  exact mul_ne_zero hk0 hk1

lemma putnam_2025_b5_18 (p : ℕ) (hp_prime : Nat.Prime p) (hp_gt : (3 : ℕ) < p) (hp_ge : (11 : ℕ) ≤ p)
    (m : ℕ) (h_m : m = (p - (1 : ℕ)) / (2 : ℕ))
    (R_nat : ℕ → ℕ) (h_R_nat : R_nat = fun (k : ℕ) => modInv p (k * (k + (1 : ℕ))))
    (S : Finset ℕ) (h_S : S = image R_nat (Icc (1 : ℕ) m)) :
    S ⊆ Icc (1 : ℕ) (p - (1 : ℕ)) := by
  haveI h_prime : Fact (Nat.Prime p) := ⟨hp_prime⟩
  haveI : NeZero p := ⟨by omega⟩
  intro y hy
  rw [h_S, h_R_nat, mem_image] at hy
  rcases hy with ⟨k, hk, rfl⟩
  rw [mem_Icc] at hk ⊢
  have h_nz : ((k * (k + (1 : ℕ))) : ZMod p) ≠ 0 := by
    exact putnam_2025_b5_18_0 p hp_prime hp_gt hp_ge m h_m k hk
  exact putnam_2025_b5_18_1 p hp_prime hp_gt hp_ge m h_m k hk h_nz

lemma putnam_2025_b5_13
  (p : ℕ)
  (hp_prime : Nat.Prime p)
  (hp_gt : (3 : ℕ) < p)
  (hp_ge : (11 : ℕ) ≤ p)
  (_hp_pos : (0 : ℤ) < (p : ℤ))
  (m : ℕ)
  (h_m : m = (p - (1 : ℕ)) / (2 : ℕ))
  (R : ℕ → ℤ)
  (h_R : R = fun (k : ℕ) => (modInv p (k * (k + (1 : ℕ))) : ℤ)) :
  ∀ k ∈ Icc (1 : ℕ) (m - (1 : ℕ)), R k = R (p - (1 : ℕ) - k) :=
by
  intro k hk
  rw [mem_Icc] at hk
  have h_sum : p - 1 - k + 1 + k = p := by omega
  have h1 : ((p - 1 - k : ℕ) : ZMod p) = - (k : ZMod p) - 1 := by
    have H : (((p - 1 - k + 1 + k : ℕ) : ZMod p)) = (p : ZMod p) := congrArg (fun x : ℕ ↦ (x : ZMod p)) h_sum
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at H
    have hp0 : (p : ZMod p) = 0 := by simp
    rw [hp0] at H
    linear_combination H
  have h_eq : (((p - 1 - k) * (p - 1 - k + 1) : ℕ) : ZMod p) = ((k * (k + 1) : ℕ) : ZMod p) := by
    have hL : (((p - 1 - k) * (p - 1 - k + 1) : ℕ) : ZMod p) = ((p - 1 - k : ℕ) : ZMod p) * (((p - 1 - k : ℕ) : ZMod p) + 1) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hR : ((k * (k + 1) : ℕ) : ZMod p) = (k : ZMod p) * ((k : ZMod p) + 1) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [hL, hR, h1]
    ring
  have h_inv : (((p - 1 - k) * (p - 1 - k + 1) : ℕ) : ZMod p)⁻¹ = ((k * (k + 1) : ℕ) : ZMod p)⁻¹ := by
    rw [h_eq]
  have h_val : ZMod.val (((p - 1 - k) * (p - 1 - k + 1) : ℕ) : ZMod p)⁻¹ = ZMod.val ((k * (k + 1) : ℕ) : ZMod p)⁻¹ := by
    rw [h_inv]
  have h_goal : modInv p (k * (k + 1)) = modInv p ((p - 1 - k) * (p - 1 - k + 1)) := by
    unfold modInv
    exact h_val.symm
  simp only [h_R]
  exact congrArg (fun x : ℕ ↦ (x : ℤ)) h_goal

lemma putnam_2025_b5_10
  (p : ℕ)
  (hp_prime : Nat.Prime p)
  (hp_gt : (3 : ℕ) < p)
  (hp_ge : (11 : ℕ) ≤ p)
  (m : ℕ)
  (h_m : m = (p - (1 : ℕ)) / (2 : ℕ))
  (hcast : ((m * (m + (1 : ℕ)) : ℕ) : ZMod p) * ((-4 : ℤ) : ZMod p) - (1 : ZMod p) = (0 : ZMod p))
  (hc_eq : ((m * (m + (1 : ℕ)) : ℕ) : ZMod p) * ((-4 : ℤ) : ZMod p) = (1 : ZMod p))
  (hc2 : ((-4 : ℤ) : ZMod p) = ((p - (4 : ℕ) : ℕ) : ZMod p))
  (h_m_mul_ne_z : ((m * (m + (1 : ℕ)) : ℕ) : ZMod p) ≠ (0 : ZMod p))
  (hinv : (((m * (m + (1 : ℕ)) : ℕ) : ZMod p))⁻¹ = ((-4 : ℤ) : ZMod p)) :
  (((((m * (m + (1 : ℕ)) : ℕ) : ZMod p))⁻¹.val) : ZMod p) = (((m * (m + (1 : ℕ)) : ℕ) : ZMod p))⁻¹ := by
  haveI : NeZero p := ⟨by omega⟩
  simp

lemma putnam_2025_b5_5_1 (p : ℕ) (hp_prime : Nat.Prime p) (hp_gt : (3 : ℕ) < p) (h_this : Fact (Nat.Prime p)) :
  (modInv p (1 : ℕ) : ℤ) = (1 : ℤ) := by
  have h_def : modInv p (1 : ℕ) = ZMod.val (((1 : ℕ) : ZMod p)⁻¹) := rfl
  have h_val_inv : ZMod.val (((1 : ℕ) : ZMod p)⁻¹) = ZMod.val (1 : ZMod p) := by
    rw [Nat.cast_one, inv_one]
  have h_val_one : ZMod.val (1 : ZMod p) = (1 : ℕ) % p := by
    have h_back : (1 : ZMod p) = ((1 : ℕ) : ZMod p) := Nat.cast_one.symm
    rw [h_back, ZMod.val_natCast]
  have h_lt : 1 < p := by omega
  have h_mod : (1 : ℕ) % p = (1 : ℕ) := Nat.mod_eq_of_lt h_lt
  have h_val_one_eq_one : ZMod.val (1 : ZMod p) = (1 : ℕ) := by
    rw [h_val_one, h_mod]
  have h_modInv_eq : modInv p (1 : ℕ) = (1 : ℕ) := by
    rw [h_def, h_val_inv, h_val_one_eq_one]
  rw [h_modInv_eq]
  exact Nat.cast_one

lemma putnam_2025_b5_5_0 (p : ℕ) (hp_prime : Nat.Prime p) (hp_gt : (3 : ℕ) < p) (h_fact : Fact (Nat.Prime p)) :
  ∑ i ∈ range (p - (2 : ℕ)), ((modInv p ((1 : ℕ) + i) : ℤ) - (modInv p ((1 : ℕ) + (i + (1 : ℕ))) : ℤ)) =
    (modInv p ((1 : ℕ) + (0 : ℕ)) : ℤ) - (modInv p ((1 : ℕ) + (p - (2 : ℕ))) : ℤ) := by
  let A : ℕ → ℤ := fun i => (modInv p ((1 : ℕ) + i) : ℤ)
  have h_tele : ∀ N : ℕ, ∑ i ∈ range N, (A i - A (i + 1)) = A 0 - A N := by
    intro N
    induction N with
    | zero =>
      simp
    | succ n ih =>
      rw [sum_range_succ]
      rw [ih]
      ring
  exact h_tele (p - (2 : ℕ))

lemma putnam_2025_b5_5
  (p : ℕ)
  (hp_prime : Nat.Prime p)
  (hp_gt : (3 : ℕ) < p)
  (x : ℕ → ℤ)
  (h_x : x = fun (k : ℕ) => (modInv p k : ℤ)) :
  ∑ k ∈ Icc (1 : ℕ) (p - (2 : ℕ)), (x k - x (k + (1 : ℕ))) = (2 : ℤ) - (p : ℤ) := by
  haveI : Fact p.Prime := ⟨hp_prime⟩
  have h_x_eq : ∀ k, x k = (modInv p k : ℤ) := congr_fun h_x
  simp_rw [h_x_eq]
  have H_sum : ∑ k ∈ Icc 1 (p - 2), ((modInv p k : ℤ) - (modInv p (k + 1) : ℤ)) = (modInv p 1 : ℤ) - (modInv p (p - 1) : ℤ) := by
    have h_Icc_Ico : Icc 1 (p - 2) = Ico 1 (p - 1) := by
      ext a
      simp only [mem_Icc, mem_Ico]
      omega
    rw [h_Icc_Ico]
    have h_shift : ∑ k ∈ Ico 1 (p - 1), ((modInv p k : ℤ) - (modInv p (k + 1) : ℤ)) = ∑ i ∈ range (p - 1 - 1), ((modInv p (1 + i) : ℤ) - (modInv p (1 + i + 1) : ℤ)) := by
      exact sum_Ico_eq_sum_range (fun k => (modInv p k : ℤ) - (modInv p (k + 1) : ℤ)) 1 (p - 1)
    rw [h_shift]
    have h_range : p - 1 - 1 = p - 2 := by omega
    rw [h_range]
    have h_eq_args : ∑ i ∈ range (p - 2), ((modInv p (1 + i) : ℤ) - (modInv p (1 + i + 1) : ℤ)) = ∑ i ∈ range (p - 2), ((modInv p (1 + i) : ℤ) - (modInv p (1 + (i + 1)) : ℤ)) := by
      apply sum_congr rfl
      intro i _
      have h_idx : 1 + i + 1 = 1 + (i + 1) := by omega
      rw [h_idx]
    rw [h_eq_args]
    have h_tele : ∑ i ∈ range (p - 2), ((modInv p (1 + i) : ℤ) - (modInv p (1 + (i + 1)) : ℤ)) = (modInv p (1 + 0) : ℤ) - (modInv p (1 + (p - 2)) : ℤ) := by
      exact putnam_2025_b5_5_0 p hp_prime hp_gt this
    rw [h_tele]
    have h_start : 1 + 0 = 1 := by omega
    have h_end : 1 + (p - 2) = p - 1 := by omega
    rw [h_start, h_end]
  have H1 : (modInv p 1 : ℤ) = 1 := by exact putnam_2025_b5_5_1 p hp_prime hp_gt this
  have H_pm1 : (modInv p (p - 1) : ℤ) = ((p - 1 : ℕ) : ℤ) := by
    dsimp [modInv]
    have h_m1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega), CharP.cast_eq_zero (ZMod p) p]
      ring
    rw [h_m1, inv_neg_one, ← h_m1, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [H_sum, H1, H_pm1, Nat.cast_sub (by omega), Nat.cast_one]
  ring

lemma putnam_2025_b5_4
  (p : ℕ)
  (hp_prime : Nat.Prime p)
  (hp_gt : (3 : ℕ) < p)
  (hp_ge : (11 : ℕ) ≤ p)
  (_hp_pos : (0 : ℤ) < (p : ℤ))
  (x : ℕ → ℤ)
  (hx : x = fun (k : ℕ) => (modInv p k : ℤ))
  (D_set : Finset ℕ)
  (h_D_set : D_set = ({k ∈ Icc (1 : ℕ) (p - (2 : ℕ)) | x (k + (1 : ℕ)) < x k} : Finset ℕ)) :
  (∑ k ∈ Icc (1 : ℕ) (p - (2 : ℕ)), if x (k + (1 : ℕ)) < x k then (0 : ℤ) else (1 : ℤ)) = (p : ℤ) - (2 : ℤ) - (D_set.card : ℤ) := by
  have h_ite : ∀ k, (if x (k + (1 : ℕ)) < x k then (0 : ℤ) else (1 : ℤ)) = (1 : ℤ) - (if x (k + (1 : ℕ)) < x k then (1 : ℤ) else (0 : ℤ)) := by
    intro k
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl (fun k _ => h_ite k)]
  rw [Finset.sum_sub_distrib, h_D_set]
  simp [Finset.sum_boole]
  omega

lemma putnam_2025_b5_0 (p : ℕ) (b : ZMod p) (h_zero : b.val = (0 : ℕ)) :
  b = (0 : ZMod p) := by
  cases p with
  | zero =>
    have h_abs : Int.natAbs b = 0 := h_zero
    exact Int.natAbs_eq_zero.mp h_abs
  | succ n =>
    have h_id : b = (b.val : ZMod (n + 1)) := by simp
    rw [h_zero, Nat.cast_zero] at h_id
    exact h_id

lemma putnam_2025_b5_28 (p : ℕ) (hp_gt : (3 : ℕ) < p) (m : ℕ) (hm : m = (p - (1 : ℕ)) / (2 : ℕ)) :
  (((m * ((2 : ℕ) * p - m - (1 : ℕ))) : ℕ) : ℤ) = (m : ℤ) * ((2 : ℤ) * (p : ℤ) - (m : ℤ) - (1 : ℤ)) := by
  have h1 : m ≤ 2 * p := by omega
  have h2 : 1 ≤ 2 * p - m := by omega
  push_cast [h1, h2]
  ring

lemma putnam_2025_b5_24 (S T : Finset ℕ) :
  ∑ x ∈ T, x = ∑ x ∈ T ∩ S, x + ∑ x ∈ T \ S, x := by
  have h_eq : (T ∩ S) ∪ (T \ S) = T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have h_disj : Disjoint (T ∩ S) (T \ S) := by
    rw [Finset.disjoint_left]
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_sdiff] at *
    tauto
  calc
    ∑ x ∈ T, x = ∑ x ∈ (T ∩ S) ∪ (T \ S), x := by rw [h_eq]
    _ = ∑ x ∈ T ∩ S, x + ∑ x ∈ T \ S, x := by rw [Finset.sum_union h_disj]

lemma putnam_2025_b5_16 (p : ℕ) (hp_prime : Nat.Prime p) (hp_gt : (3 : ℕ) < p) (hp_ge : (11 : ℕ) ≤ p)
    (m : ℕ) (h_m : m = (p - (1 : ℕ)) / (2 : ℕ))
    (R_nat : ℕ → ℕ) (h_R_nat : R_nat = fun (k : ℕ) => modInv p (k * (k + (1 : ℕ)))) :
    ∀ a ∈ Icc (1 : ℕ) m, ∀ b ∈ Icc (1 : ℕ) m, R_nat a = R_nat b → a = b := by
  intro a ha b hb hab
  haveI : Fact p.Prime := ⟨hp_prime⟩
  rw [mem_Icc] at ha hb
  have h_val : modInv p (a * (a + 1)) = modInv p (b * (b + 1)) := by
    rw [h_R_nat] at hab
    exact hab
  have h_inv_eq : ((a * (a + 1) : ℕ) : ZMod p)⁻¹ = ((b * (b + 1) : ℕ) : ZMod p)⁻¹ := by
    have h1 : (modInv p (a * (a + 1)) : ZMod p) = (modInv p (b * (b + 1)) : ZMod p) := by rw [h_val]
    have h2 : (modInv p (a * (a + 1)) : ZMod p) = ((a * (a + 1) : ℕ) : ZMod p)⁻¹ := by simp
    have h3 : (modInv p (b * (b + 1)) : ZMod p) = ((b * (b + 1) : ℕ) : ZMod p)⁻¹ := by simp
    rw [← h2, ← h3]
    exact h1
  have h_eq : ((a * (a + 1) : ℕ) : ZMod p) = ((b * (b + 1) : ℕ) : ZMod p) := by
    rw [← inv_inv ((a * (a + 1) : ℕ) : ZMod p), h_inv_eq, inv_inv]
  have h_diff : ((a : ZMod p) - (b : ZMod p)) * ((a : ZMod p) + (b : ZMod p) + 1) = 0 := by
    have h1 : ((a : ZMod p) - (b : ZMod p)) * ((a : ZMod p) + (b : ZMod p) + 1) = (a : ZMod p) * ((a : ZMod p) + 1) - (b : ZMod p) * ((b : ZMod p) + 1) := by ring
    have h2 : ((a * (a + 1) : ℕ) : ZMod p) = (a : ZMod p) * ((a : ZMod p) + 1) := by push_cast; ring
    have h3 : ((b * (b + 1) : ℕ) : ZMod p) = (b : ZMod p) * ((b : ZMod p) + 1) := by push_cast; ring
    rw [h1, ← h2, ← h3, h_eq, sub_self]
  cases mul_eq_zero.mp h_diff with
  | inl h_sub =>
    have hab_eq : (a : ZMod p) = (b : ZMod p) := sub_eq_zero.mp h_sub
    have h_a_lt : a < p := by omega
    have h_b_lt : b < p := by omega
    have h_a_val : (a : ZMod p).val = a := ZMod.val_cast_of_lt h_a_lt
    have h_b_val : (b : ZMod p).val = b := ZMod.val_cast_of_lt h_b_lt
    have h_eq_val : (a : ZMod p).val = (b : ZMod p).val := congrArg ZMod.val hab_eq
    rw [h_a_val, h_b_val] at h_eq_val
    exact h_eq_val
  | inr h_sum =>
    have h_sum_eq : ((a + b + 1 : ℕ) : ZMod p) = 0 := by
      calc ((a + b + 1 : ℕ) : ZMod p)
        _ = (a : ZMod p) + (b : ZMod p) + 1 := by push_cast; ring
        _ = 0 := h_sum
    have h_val_zero : ((a + b + 1 : ℕ) : ZMod p).val = 0 := by
      rw [h_sum_eq]
      exact ZMod.val_zero
    have h_bound : a + b + 1 < p ∨ a + b + 1 = p := by omega
    cases h_bound with
    | inl h_lt_p =>
      have h_val_sum : ((a + b + 1 : ℕ) : ZMod p).val = a + b + 1 := ZMod.val_cast_of_lt h_lt_p
      rw [h_val_sum] at h_val_zero
      omega
    | inr h_eq_p =>
      omega

lemma putnam_2025_b5_15
  (p : ℕ)
  (hp_prime : Nat.Prime p)
  (hp_gt : (3 : ℕ) < p)
  (m : ℕ)
  (h_m : m = (p - (1 : ℕ)) / (2 : ℕ))
  (R : ℕ → ℤ)
  (h_R : R = fun (k : ℕ) => (modInv p (k * (k + (1 : ℕ))) : ℤ)) :
  ∑ k ∈ Icc (1 : ℕ) m, R k = ∑ k ∈ Ico (1 : ℕ) m, R k + R m := by
  have hm : 1 ≤ m := by omega
  have h_eq : Icc (1 : ℕ) m = Ico (1 : ℕ) m ∪ {m} := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]
    omega
  have h_disj : Disjoint (Ico (1 : ℕ) m) {m} := by
    simp only [Finset.disjoint_left, Finset.mem_Ico, Finset.mem_singleton]
    intro k hk1 hk2
    omega
  rw [h_eq]
  rw [Finset.sum_union h_disj]
  rw [Finset.sum_singleton]

lemma putnam_2025_b5_12 (p : ℕ) (hp_prime : Nat.Prime p) (hp_gt : (3 : ℕ) < p) (hp_ge : (11 : ℕ) ≤ p)
    (m : ℕ) (h_m : m = (p - (1 : ℕ)) / (2 : ℕ)) :
    Icc (1 : ℕ) (p - (2 : ℕ)) = Icc (1 : ℕ) m ∪ Icc (m + (1 : ℕ)) ((2 : ℕ) * m - (1 : ℕ)) := by
  ext x
  simp only [mem_union, mem_Icc]
  have h_odd : p % 2 = 1 := by
    have := hp_prime.eq_two_or_odd
    omega
  omega

lemma putnam_2025_b5_11_1
  (p : ℕ)
  (hp_prime : Nat.Prime p)
  (hp_gt : (3 : ℕ) < p)
  (hp_ge : (11 : ℕ) ≤ p)
  (_hp_pos : (0 : ℤ) < (p : ℤ))
  (m : ℕ)
  (hm_eq : m = (p - (1 : ℕ)) / (2 : ℕ))
  (hdvd_int : (p : ℤ) ∣ (m : ℤ) * ((m : ℤ) + ((1 : ℕ) : ℤ)) * (-4 : ℤ) - (1 : ℤ))
  (hcast : ((m * (m + (1 : ℕ)) : ℕ) : ZMod p) * ((-4 : ℤ) : ZMod p) - (1 : ZMod p) = (0 : ZMod p))
  (hc_eq : ((m * (m + (1 : ℕ)) : ℕ) : ZMod p) * ((-4 : ℤ) : ZMod p) = (1 : ZMod p))
  (hc2 : ((-4 : ℤ) : ZMod p) = ((p - (4 : ℕ) : ℕ) : ZMod p))
  (h_m_mul_ne_z : ((m * (m + (1 : ℕ)) : ℕ) : ZMod p) ≠ (0 : ZMod p))
  (hinv : (((m * (m + (1 : ℕ)) : ℕ) : ZMod p))⁻¹ = ((-4 : ℤ) : ZMod p))
  (h1 : ((ZMod.val (((m * (m + (1 : ℕ)) : ℕ) : ZMod p)⁻¹)) : ZMod p) = (((m * (m + (1 : ℕ)) : ℕ) : ZMod p))⁻¹)
  (heq_zmod : ((ZMod.val (((m * (m + (1 : ℕ)) : ℕ) : ZMod p)⁻¹)) : ZMod p) = ((p - (4 : ℕ) : ℕ) : ZMod p))
  (h_lt : p - (4 : ℕ) < p)
  (hv_eq : ZMod.val (((m : ZMod p) * ((m : ZMod p) + ((1 : ℕ) : ZMod p)))⁻¹) = p - (4 : ℕ)) :
  (modInv p (m * (m + (1 : ℕ))) : ℤ) = (p : ℤ) - (4 : ℤ) := by
  have h_cast : (((m * (m + (1 : ℕ))) : ℕ) : ZMod p) = (m : ZMod p) * ((m : ZMod p) + ((1 : ℕ) : ZMod p)) := by push_cast; rfl
  change (ZMod.val ((((m * (m + (1 : ℕ))) : ℕ) : ZMod p)⁻¹) : ℤ) = (p : ℤ) - (4 : ℤ)
  rw [h_cast, hv_eq]
  omega

lemma putnam_2025_b5_11_0
  (p : ℕ)
  (hp_prime : Nat.Prime p)
  (hp_gt : (3 : ℕ) < p)
  (hp_ge : (11 : ℕ) ≤ p)
  (_hp_pos : (0 : ℤ) < (p : ℤ))
  (m : ℕ)
  (hm_eq : m = (p - (1 : ℕ)) / (2 : ℕ))
  (h_m_mul_ne_z : ((m * (m + (1 : ℕ)) : ℕ) : ZMod p) ≠ (0 : ZMod p))
  (hinv : (((m * (m + (1 : ℕ)) : ℕ) : ZMod p))⁻¹ = ((-4 : ℤ) : ZMod p))
  (h1 : ((ZMod.val (((m * (m + (1 : ℕ)) : ℕ) : ZMod p)⁻¹)) : ZMod p) = (((m * (m + (1 : ℕ)) : ℕ) : ZMod p))⁻¹)
  (heq_zmod : ((ZMod.val (((m * (m + (1 : ℕ)) : ℕ) : ZMod p)⁻¹)) : ZMod p) = ((p - (4 : ℕ) : ℕ) : ZMod p))
  (h_lt : p - (4 : ℕ) < p) :
  ZMod.val (((m : ZMod p) * ((m : ZMod p) + ((1 : ℕ) : ZMod p)))⁻¹) = p - (4 : ℕ) := by
  -- Establish that p is not zero, which is required for evaluating ZMod.val bounds
  haveI : NeZero p := ⟨by omega⟩
  have h_cast : (((m * (m + (1 : ℕ)) : ℕ) : ZMod p)) = ((m : ZMod p) * ((m : ZMod p) + ((1 : ℕ) : ZMod p))) := by
    rw [Nat.cast_mul, Nat.cast_add]
  rw [h_cast] at heq_zmod
  have h2 := congrArg ZMod.val heq_zmod
  have hA : ZMod.val (((m : ZMod p) * ((m : ZMod p) + ((1 : ℕ) : ZMod p)))⁻¹) < p := ZMod.val_lt _
  simp only [ZMod.val_natCast] at h2
  rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt h_lt] at h2
  exact h2

lemma putnam_2025_b5_11
  (p : ℕ)
  (hp_prime : Nat.Prime p)
  (hp_gt : (3 : ℕ) < p)
  (hp_ge : (11 : ℕ) ≤ p)
  (_hp_pos : (0 : ℤ) < (p : ℤ))
  (m : ℕ)
  (hm_eq : m = (p - (1 : ℕ)) / (2 : ℕ))
  (R : ℕ → ℤ)
  (hR_eq : R = fun (k : ℕ) => (modInv p (k * (k + (1 : ℕ))) : ℤ))
  (hdvd_int : (p : ℤ) ∣ ((m * (m + (1 : ℕ))) : ℤ) * (-4 : ℤ) - (1 : ℤ))
  (hcast : ((m * (m + (1 : ℕ)) : ℕ) : ZMod p) * ((-4 : ℤ) : ZMod p) - (1 : ZMod p) = (0 : ZMod p))
  (hc_eq : ((m * (m + (1 : ℕ)) : ℕ) : ZMod p) * ((-4 : ℤ) : ZMod p) = (1 : ZMod p))
  (hc2 : ((-4 : ℤ) : ZMod p) = ((p - (4 : ℕ) : ℕ) : ZMod p))
  (h_m_mul_ne_z : ((m * (m + (1 : ℕ)) : ℕ) : ZMod p) ≠ (0 : ZMod p))
  (hinv : (((m * (m + (1 : ℕ)) : ℕ) : ZMod p))⁻¹ = ((-4 : ℤ) : ZMod p))
  (h1 : ((ZMod.val (((m * (m + (1 : ℕ)) : ℕ) : ZMod p)⁻¹)) : ZMod p) = (((m * (m + (1 : ℕ)) : ℕ) : ZMod p))⁻¹)
  (heq_zmod : ((ZMod.val (((m * (m + (1 : ℕ)) : ℕ) : ZMod p)⁻¹)) : ZMod p) = ((p - (4 : ℕ) : ℕ) : ZMod p)) :
  R m = (p : ℤ) - (4 : ℤ) := by
  have h_lt : p - (4 : ℕ) < p := by omega
  have hv_eq : ZMod.val (((m * (m + (1 : ℕ))) : ZMod p)⁻¹) = p - (4 : ℕ) := by
    exact
      putnam_2025_b5_11_0 p hp_prime hp_gt hp_ge _hp_pos m hm_eq h_m_mul_ne_z hinv h1 heq_zmod h_lt
  simp only [hR_eq]
  exact
    putnam_2025_b5_11_1 p hp_prime hp_gt hp_ge _hp_pos m hm_eq hdvd_int hcast hc_eq hc2 h_m_mul_ne_z
      hinv h1 heq_zmod h_lt hv_eq

lemma putnam_2025_b5_9 (p : ℕ) (hp_prime : Nat.Prime p) (m : ℕ) (h_m : m = (p - (1 : ℕ)) / (2 : ℕ))
    (hc_eq : ((m * (m + (1 : ℕ))) : ZMod p) * ((-4 : ℤ) : ZMod p) = (1 : ZMod p))
    (h_m_mul_ne_z : ((m * (m + (1 : ℕ))) : ZMod p) ≠ (0 : ZMod p)) :
    ((m * (m + (1 : ℕ))) : ZMod p)⁻¹ = ((-4 : ℤ) : ZMod p) := by
  have hp : Fact p.Prime := ⟨hp_prime⟩
  calc
    ((m * (m + (1 : ℕ))) : ZMod p)⁻¹
      = ((m * (m + (1 : ℕ))) : ZMod p)⁻¹ * (1 : ZMod p) := by rw [mul_one]
    _ = ((m * (m + (1 : ℕ))) : ZMod p)⁻¹ * (((m * (m + (1 : ℕ))) : ZMod p) * ((-4 : ℤ) : ZMod p)) := by rw [hc_eq]
    _ = (((m * (m + (1 : ℕ))) : ZMod p)⁻¹ * ((m * (m + (1 : ℕ))) : ZMod p)) * ((-4 : ℤ) : ZMod p) := by rw [← mul_assoc]
    _ = (1 : ZMod p) * ((-4 : ℤ) : ZMod p) := by rw [inv_mul_cancel₀ h_m_mul_ne_z]
    _ = ((-4 : ℤ) : ZMod p) := by rw [one_mul]

lemma putnam_2025_b5_6 (p : ℕ) (hp_prime : Nat.Prime p) (hp_gt : (3 : ℕ) < p) (m : ℕ) (h_m : m = (p - (1 : ℕ)) / (2 : ℕ)) :
  (2 : ℤ) * (m : ℤ) + (1 : ℤ) = (p : ℤ) := by
  have hp_odd : p % 2 = 1 := by
    by_contra h
    have h2 : p % 2 = 0 := by omega
    have hp_eq : p = 2 * (p / 2) := by omega
    have h3 : 2 ∣ p := ⟨p / 2, hp_eq⟩
    have h4 : 2 = p := (Nat.dvd_prime_two_le hp_prime (by omega)).mp h3
    omega
  have h5 : 2 * m + 1 = p := by omega
  omega

lemma putnam_2025_b5_29
  (p : ℕ)
  (hp_prime : Nat.Prime p)
  (hp_gt : (3 : ℕ) < p)
  (m : ℕ)
  (hm : m = (p - (1 : ℕ)) / (2 : ℕ)) :
  (p : ℤ) = (2 : ℤ) * (m : ℤ) + (1 : ℤ) :=
by
  have step2a : p > 2 := by omega
  have step2b : p ≥ 1 := by omega
  have step3 : p ≠ 2 := by omega
  have h_even_sub : Even (p - 1) := Nat.Prime.even_sub_one hp_prime step3
  have step4 : p % 2 = 1 := by
    rcases h_even_sub with ⟨k, hk⟩
    omega
  have step5 : p = 2 * (p / 2) + 1 := by omega
  have step6 : p - 1 = 2 * (p / 2) := by omega
  have step7 : (p - 1) / 2 = (2 * (p / 2)) / 2 := by omega
  have step8 : (2 * (p / 2)) / 2 = p / 2 := by omega
  have step9 : (p - 1) / 2 = p / 2 := by omega
  have step10 : m = p / 2 := by omega
  have step11 : p = 2 * m + 1 := by omega
  have step12 : (p : ℤ) = ((2 * m + 1 : ℕ) : ℤ) := by omega
  have step13 : ((2 * m + 1 : ℕ) : ℤ) = (2 : ℤ) * (m : ℤ) + (1 : ℤ) := by
    push_cast
    ring
  have step14 : (p : ℤ) = (2 : ℤ) * (m : ℤ) + (1 : ℤ) := by
    rw [step12, step13]
  exact step14

lemma putnam_2025_b5_17
  (p : ℕ)
  (hp_prime : Nat.Prime p)
  (hp_gt : (3 : ℕ) < p)
  (m : ℕ)
  (h_m : m = (p - (1 : ℕ)) / (2 : ℕ))
  (R_nat : ℕ → ℕ)
  (h_R_nat : R_nat = fun (k : ℕ) => modInv p (k * (k + (1 : ℕ))))
  (S : Finset ℕ)
  (h_S : S = image R_nat (Icc (1 : ℕ) m))
  (hj : ∀ a ∈ Icc (1 : ℕ) m, ∀ b ∈ Icc (1 : ℕ) m, R_nat a = R_nat b → a = b) :
  S.card = m := by
  have h_inj : Set.InjOn R_nat (Icc (1 : ℕ) m) := by
    intro a ha b hb hab
    exact hj a ha b hb hab
  rw [h_S]
  rw [Finset.card_image_of_injOn h_inj]
  rw [Nat.card_Icc]
  omega

lemma putnam_2025_b5_7 (p : ℕ) (hp_prime : Nat.Prime p) (hp_gt : (3 : ℕ) < p) (hp_ge : (11 : ℕ) ≤ p) (_hp_pos : (0 : ℤ) < (p : ℤ)) :
  ((-4 : ℤ) : ZMod p) - ((p - (4 : ℕ) : ℕ) : ZMod p) = (0 : ZMod p) := by
  have h_le : 4 ≤ p := by omega
  push_cast [h_le]
  have hp : (p : ZMod p) = 0 := ZMod.natCast_self p
  rw [hp]
  ring

lemma putnam_2025_b5_3_3
  (p : ℕ)
  (hp_prime : Nat.Prime p)
  (h_fact : Fact (Nat.Prime p))
  (x : ℕ → ℤ)
  (R : ℕ → ℤ)
  (k : ℕ)
  (hk_ne_z : ((k : ℕ) : ZMod p) ≠ (0 : ZMod p))
  (hk1_ne_z : (((k + 1 : ℕ) : ZMod p)) ≠ (0 : ZMod p))
  (eq_xk : x k = ((modInv p k : ℕ) : ℤ))
  (eq_xk1 : x (k + (1 : ℕ)) = ((modInv p (k + (1 : ℕ)) : ℕ) : ℤ))
  (eq_Rk : R k = ((modInv p (k * (k + (1 : ℕ))) : ℕ) : ℤ))
  (to_zmod : ∀ (y : ℕ), ((modInv p y : ℤ) : ZMod p) = ((y : ℕ) : ZMod p)⁻¹)
  (eq1 : ((k : ℕ) : ZMod p)⁻¹ - (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))⁻¹ = (((k * (k + (1 : ℕ))) : ℕ) : ZMod p)⁻¹) :
  (((x k - x (k + (1 : ℕ)) - R k) : ℤ) : ZMod p) = (0 : ZMod p) := by
  have h1 : (((x k - x (k + (1 : ℕ)) - R k) : ℤ) : ZMod p) = (x k : ZMod p) - (x (k + (1 : ℕ)) : ZMod p) - (R k : ZMod p) := by
    push_cast
    rfl
  have h2 : (x k : ZMod p) = ((k : ℕ) : ZMod p)⁻¹ := by
    rw [eq_xk]
    have hc : (((modInv p k : ℕ) : ℤ) : ZMod p) = ((modInv p k : ℕ) : ZMod p) := by push_cast; rfl
    exact to_zmod k
  have h3 : (x (k + (1 : ℕ)) : ZMod p) = (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))⁻¹ := by
    rw [eq_xk1]
    have hc : (((modInv p (k + (1 : ℕ)) : ℕ) : ℤ) : ZMod p) = ((modInv p (k + (1 : ℕ)) : ℕ) : ZMod p) := by push_cast; rfl
    rw [to_zmod]
    have h_add : (((k + (1 : ℕ)) : ℕ) : ZMod p) = ((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) := by push_cast; rfl
    rw [h_add]
  have h4 : (R k : ZMod p) = (((k * (k + (1 : ℕ))) : ℕ) : ZMod p)⁻¹ := by
    rw [eq_Rk]
    have hc : (((modInv p (k * (k + (1 : ℕ))) : ℕ) : ℤ) : ZMod p) = ((modInv p (k * (k + (1 : ℕ))) : ℕ) : ZMod p) := by push_cast; rfl
    rw [to_zmod]
  rw [h1, h2, h3, h4]
  rw [eq1]
  exact sub_self _

lemma putnam_2025_b5_3_1
  (p : ℕ)
  (k : ℕ)
  (hp_prime : Nat.Prime p)
  [Fact (Nat.Prime p)]
  (hk : (1 : ℕ) ≤ k ∧ k ≤ p - (2 : ℕ))
  (hk_ne_z : ((k : ℕ) : ZMod p) ≠ (0 : ZMod p))
  (hk1_ne_z : ((k + (1 : ℕ) : ℕ) : ZMod p) ≠ (0 : ZMod p)) :
  (((k * (k + (1 : ℕ))) : ℕ) : ZMod p) ≠ (0 : ZMod p) := by
  exact_mod_cast mul_ne_zero hk_ne_z hk1_ne_z

lemma putnam_2025_b5_3_2
  (p : ℕ)
  (hp_prime : Nat.Prime p)
  (hp_gt : (3 : ℕ) < p)
  (hp_ge : (11 : ℕ) ≤ p)
  (k : ℕ)
  (hk : (1 : ℕ) ≤ k ∧ k ≤ p - (2 : ℕ))
  (hk_ne_z : ((k : ℕ) : ZMod p) ≠ (0 : ZMod p))
  (hk1_ne_z : ((k + 1 : ℕ) : ZMod p) ≠ (0 : ZMod p))
  [Fact (Nat.Prime p)]
  (hRk_nz : (((k * (k + (1 : ℕ))) : ℕ) : ZMod p) ≠ (0 : ZMod p)) :
  (((k : ℕ) : ZMod p))⁻¹ - (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))⁻¹ = (((k * (k + (1 : ℕ))) : ℕ) : ZMod p)⁻¹ := by
  have h_mul : (((k * (k + (1 : ℕ))) : ℕ) : ZMod p) = ((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p)) := by
    push_cast
    rfl
  have h3 : ((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p)) ≠ 0 := by
    rw [← h_mul]
    exact hRk_nz
  have H1 : (((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))) * (((k : ℕ) : ZMod p))⁻¹ -
            (((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))⁻¹
            = (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p)) * (((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p))⁻¹) -
              ((k : ℕ) : ZMod p) * ((((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p)) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))⁻¹) := by ring
  have H2 : (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p)) * (((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p))⁻¹) -
            ((k : ℕ) : ZMod p) * ((((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p)) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))⁻¹)
            = 1 := by
    have h1_inv : ((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p))⁻¹ = 1 := mul_inv_cancel₀ hk_ne_z
    have h2_inv : (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p)) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))⁻¹ = 1 := by aesop
    rw [h1_inv, h2_inv]
    ring
  have H3 : (((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))) * ((((k : ℕ) : ZMod p))⁻¹ - (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))⁻¹) = 1 := by
    calc
      (((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))) * ((((k : ℕ) : ZMod p))⁻¹ - (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))⁻¹)
        = (((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))) * (((k : ℕ) : ZMod p))⁻¹ -
          (((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))⁻¹ := by rw [mul_sub]
        _ = (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p)) * (((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p))⁻¹) -
            ((k : ℕ) : ZMod p) * ((((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p)) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))⁻¹) := H1
        _ = 1 := H2
  have H4 : (((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p)))⁻¹ *
    ((((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))) * ((((k : ℕ) : ZMod p))⁻¹ - (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))⁻¹)) =
    (((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p)))⁻¹ * 1 := by
    exact congrArg (fun x => (((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p)))⁻¹ * x) H3
  have H5 : ((((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p)))⁻¹ *
    (((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p)))) * ((((k : ℕ) : ZMod p))⁻¹ - (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))⁻¹) =
    (((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p)))⁻¹ * 1 := by
    calc
      ((((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p)))⁻¹ *
        (((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p)))) * ((((k : ℕ) : ZMod p))⁻¹ - (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))⁻¹)
        = (((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p)))⁻¹ *
          ((((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))) * ((((k : ℕ) : ZMod p))⁻¹ - (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))⁻¹)) := by rw [mul_assoc]
      _ = (((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p)))⁻¹ * 1 := H4
  have h_inv_mul : (((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p)))⁻¹ *
    (((k : ℕ) : ZMod p) * (((k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p))) = 1 := inv_mul_cancel₀ h3
  rw [h_inv_mul, one_mul, mul_one] at H5
  rw [h_mul]
  exact H5

lemma putnam_2025_b5_3_0_0
  (p : ℕ)
  (hp_prime : Nat.Prime p)
  (hp_gt : (3 : ℕ) < p)
  (hp_ge : (11 : ℕ) ≤ p)
  (_hp_pos : (0 : ℤ) < (p : ℤ))
  (h_zmod_bounds : ∀ (b : ZMod p), b ≠ (0 : ZMod p) → (1 : ℤ) ≤ (b.val : ℤ) ∧ (b.val : ℤ) ≤ (p : ℤ) - (1 : ℤ))
  (to_zmod : ∀ (y : ℕ), ((modInv p y : ℤ) : ZMod p) = ((y : ℕ) : ZMod p)⁻¹)
  (k : ℕ)
  (hk : (1 : ℕ) ≤ k ∧ k ≤ p - (2 : ℕ))
  (hk_ne_z : ((k : ℕ) : ZMod p) ≠ (0 : ZMod p))
  (hk1_ne_z : ((k + (1 : ℕ) : ℕ) : ZMod p) ≠ (0 : ZMod p))
  [Fact (Nat.Prime p)] :
  (1 : ℤ) ≤ (modInv p (k + (1 : ℕ)) : ℤ) ∧ (modInv p (k + (1 : ℕ)) : ℤ) ≤ (p : ℤ) - (1 : ℤ) := by
  have h_inner : (((k + (1 : ℕ)) : ℕ) : ZMod p) = ((k + (1 : ℕ)) : ZMod p) := by
    push_cast
    rfl
  have h_eq : modInv p (k + (1 : ℕ)) = ZMod.val (((k + (1 : ℕ)) : ZMod p)⁻¹) := by
    change ZMod.val ((((k + (1 : ℕ)) : ℕ) : ZMod p)⁻¹) = ZMod.val (((k + (1 : ℕ)) : ZMod p)⁻¹)
    rw [h_inner]
  rw [h_eq]
  apply h_zmod_bounds (((k + (1 : ℕ)) : ZMod p)⁻¹) (inv_ne_zero _)
  exact Ne.symm (ne_of_ne_of_eq (id (Ne.symm hk1_ne_z)) h_inner)

lemma putnam_2025_b5_3_0
  (p : ℕ)
  (hp_prime : Nat.Prime p)
  (hp_gt : (3 : ℕ) < p)
  (hp_ge : (11 : ℕ) ≤ p)
  (_hp_pos : (0 : ℤ) < (p : ℤ))
  (x : ℕ → ℤ)
  (hx : x = fun (k : ℕ) => (modInv p k : ℤ))
  (h_zmod_bounds : ∀ (b : ZMod p), b ≠ (0 : ZMod p) → (1 : ℤ) ≤ (b.val : ℤ) ∧ (b.val : ℤ) ≤ (p : ℤ) - (1 : ℤ))
  (to_zmod : ∀ (y : ℕ), ((modInv p y : ℤ) : ZMod p) = ((y : ℕ) : ZMod p)⁻¹)
  (k : ℕ)
  (hk : (1 : ℕ) ≤ k ∧ k ≤ p - (2 : ℕ))
  (hk_ne_z : ((k : ℕ) : ZMod p) ≠ (0 : ZMod p))
  (hk1_ne_z : ((k + (1 : ℕ) : ℕ) : ZMod p) ≠ (0 : ZMod p))
  [Fact (Nat.Prime p)]
  (eq_xk1 : x (k + (1 : ℕ)) = (modInv p (k + (1 : ℕ)) : ℤ)) :
  (1 : ℤ) ≤ x (k + (1 : ℕ)) ∧ x (k + (1 : ℕ)) ≤ (p : ℤ) - (1 : ℤ) := by
  rw [eq_xk1]
  exact
    putnam_2025_b5_3_0_0 p hp_prime hp_gt hp_ge _hp_pos h_zmod_bounds to_zmod k hk hk_ne_z hk1_ne_z

lemma putnam_2025_b5_3
  (p : ℕ)
  (hp_prime : Nat.Prime p)
  (hp_gt : (3 : ℕ) < p)
  (hp_ge : (11 : ℕ) ≤ p)
  (_hp_pos : (0 : ℤ) < (p : ℤ))
  (x : ℕ → ℤ)
  (hx : x = fun (k : ℕ) => (modInv p k : ℤ))
  (R : ℕ → ℤ)
  (hR : R = fun (k : ℕ) => (modInv p (k * (k + (1 : ℕ))) : ℤ))
  (h_zmod_bounds : ∀ (b : ZMod p), b ≠ (0 : ZMod p) → (1 : ℤ) ≤ (b.val : ℤ) ∧ (b.val : ℤ) ≤ (p : ℤ) - (1 : ℤ))
  (to_zmod : ∀ (y : ℕ), ((modInv p y : ℤ) : ZMod p) = ((y : ℕ) : ZMod p)⁻¹)
  (k : ℕ)
  (hk : (1 : ℕ) ≤ k ∧ k ≤ p - (2 : ℕ))
  (hk_ne_z : ((k : ℕ) : ZMod p) ≠ (0 : ZMod p))
  (hk1_ne_z : ((k + (1 : ℕ) : ℕ) : ZMod p) ≠ (0 : ZMod p)) :
  x k - x (k + (1 : ℕ)) = if x (k + (1 : ℕ)) < x k then R k else R k - (p : ℤ) := by
  haveI : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have eq_xk : x k = (modInv p k : ℤ) := congr_fun hx k
  have eq_xk1 : x (k + (1 : ℕ)) = (modInv p (k + (1 : ℕ)) : ℤ) := congr_fun hx (k + (1 : ℕ))
  have eq_Rk : R k = (modInv p (k * (k + (1 : ℕ))) : ℤ) := congr_fun hR k
  have ⟨bxk_l, bxk_r⟩ : (1 : ℤ) ≤ x k ∧ x k ≤ (p : ℤ) - 1 := by
    rw [eq_xk]
    exact h_zmod_bounds ((k : ℕ) : ZMod p)⁻¹ (inv_ne_zero hk_ne_z)
  have ⟨bxk1_l, bxk1_r⟩ : (1 : ℤ) ≤ x (k + (1 : ℕ)) ∧ x (k + (1 : ℕ)) ≤ (p : ℤ) - 1 := by
    exact
      putnam_2025_b5_3_0 p hp_prime hp_gt hp_ge _hp_pos x hx h_zmod_bounds to_zmod k hk hk_ne_z
        hk1_ne_z eq_xk1
  have hRk_nz : ((k * (k + (1 : ℕ)) : ℕ) : ZMod p) ≠ 0 := by
    exact putnam_2025_b5_3_1 p k hp_prime hk hk_ne_z hk1_ne_z
  have ⟨bRk_l, bRk_r⟩ : (1 : ℤ) ≤ R k ∧ R k ≤ (p : ℤ) - 1 := by
    rw [eq_Rk]
    exact h_zmod_bounds ((k * (k + (1 : ℕ)) : ℕ) : ZMod p)⁻¹ (inv_ne_zero hRk_nz)
  have eq1 : ((k : ℕ) : ZMod p)⁻¹ - ((k + (1 : ℕ)) : ZMod p)⁻¹ = ((k * (k + (1 : ℕ)) : ℕ) : ZMod p)⁻¹ := by
    exact putnam_2025_b5_3_2 p hp_prime hp_gt hp_ge k hk hk_ne_z hk1_ne_z hRk_nz
  have h_zmod_eq : (((x k - x (k + (1 : ℕ)) - R k : ℤ) : ZMod p) = 0) := by
    exact
      putnam_2025_b5_3_3 p hp_prime this x R k hk_ne_z hk1_ne_z eq_xk eq_xk1 eq_Rk to_zmod eq1
  have hdvd : (p : ℤ) ∣ (x k - x (k + (1 : ℕ)) - R k) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h_zmod_eq
  obtain ⟨m, hm⟩ : ∃ (m : ℤ), x k - x (k + (1 : ℕ)) - R k = (p : ℤ) * m := hdvd
  have hm_upper : (p : ℤ) * m ≤ (p : ℤ) - 3 := by linarith [hm, bxk_r, bxk1_l, bRk_l]
  have hm_lower : 3 - 2 * (p : ℤ) ≤ (p : ℤ) * m := by linarith [hm, bxk_l, bxk1_r, bRk_r]
  have hm_bound_1 : m ≤ 0 := by
    by_contra! hc
    have hc' : 1 ≤ m := by omega
    nlinarith [hm_upper, _hp_pos, hc']
  have hm_bound_2 : -1 ≤ m := by
    by_contra! hc
    have hc' : m ≤ -2 := by omega
    nlinarith [hm_lower, _hp_pos, hc']
  have hm_cases : m = 0 ∨ m = -1 := by omega
  rcases hm_cases with rfl | rfl
  .
    split_ifs with h_cond
    .
      linarith [hm]
    .
      exfalso; linarith [hm, bRk_l, h_cond]
  .
    split_ifs with h_cond
    .
      exfalso; linarith [hm, bRk_r, h_cond]
    .
      linarith [hm]

lemma putnam_2025_b5_1 (p : ℕ) (hp_prime : Nat.Prime p) (hp_gt : (3 : ℕ) < p) (hp_ge : (11 : ℕ) ≤ p)
    (b : ZMod p) (hb : b ≠ (0 : ZMod p)) (h1 : b.val ≠ (0 : ℕ)) :
    b.val < p := by
  have step8 : (0 : ℕ) < 11 := by norm_num
  have step9 : ∀ (x y z : ℕ), x < y → y ≤ z → x < z := fun x y z h1 h2 => lt_of_lt_of_le h1 h2
  have step10 : (0 : ℕ) < 11 → 11 ≤ p → 0 < p := step9 0 11 p
  have step11 : 0 < p := step10 step8 hp_ge
  have step12 : ∀ (n : ℕ), 0 < n → n ≠ 0 := fun n h => ne_of_gt h
  have step13 : 0 < p → p ≠ 0 := step12 p
  have step14 : p ≠ 0 := step13 step11
  have step15_16 : p ≠ 0 → b.val < p := fun h => by
    first
    | exact ZMod.val_lt p b h
    | exact ZMod.val_lt b h
    | exact ZMod.val_lt h
    | exact ZMod.val_lt h b
    | haveI : NeZero p := ⟨h⟩; exact ZMod.val_lt p b
    | haveI : NeZero p := ⟨h⟩; exact ZMod.val_lt b
    | haveI : NeZero p := ⟨h⟩; exact ZMod.val_lt (a := b)
    | haveI : NeZero p := ⟨h⟩; exact ZMod.val_lt
  have step17 : b.val < p := step15_16 step14
  exact step17

lemma putnam_2025_b5_26
  (p : ℕ)
  (m : ℕ)
  (h_m : m = (p - (1 : ℕ)) / (2 : ℕ))
  (R : ℕ → ℤ)
  (h_R : R = fun (k : ℕ) => (modInv p (k * (k + (1 : ℕ))) : ℤ))
  (R_nat : ℕ → ℕ)
  (h_R_nat : R_nat = fun (k : ℕ) => modInv p (k * (k + (1 : ℕ))))
  (S : Finset ℕ)
  (h_S : S = image R_nat (Icc (1 : ℕ) m))
  (hs_eq : ∑ y ∈ S, y = ∑ k ∈ Icc (1 : ℕ) m, R_nat k)
  (c1 : ((∑ y ∈ S, y) : ℤ) = ∑ y ∈ S, (y : ℤ))
  (c2 : ((∑ k ∈ Icc (1 : ℕ) m, R_nat k) : ℤ) = ∑ k ∈ Icc (1 : ℕ) m, (R_nat k : ℤ)) :
  ∑ y ∈ S, (y : ℤ) = ∑ k ∈ Icc (1 : ℕ) m, R k := by
  have step1 := congrArg (fun x : ℕ => (x : ℤ)) hs_eq
  have step2 : (fun x : ℕ => (x : ℤ)) (∑ y ∈ S, y) = ∑ y ∈ S, (y : ℤ) := by
    change (Nat.cast (∑ y ∈ S, y) : ℤ) = ∑ y ∈ S, (y : ℤ)
    push_cast
    rfl
  have step3 : ∑ y ∈ S, (y : ℤ) = (fun x : ℕ => (x : ℤ)) (∑ y ∈ S, y) := step2.symm
  have step4 : ∑ y ∈ S, (y : ℤ) = (fun x : ℕ => (x : ℤ)) (∑ k ∈ Icc (1 : ℕ) m, R_nat k) :=
    Eq.trans step3 step1
  have step5 : (fun x : ℕ => (x : ℤ)) (∑ k ∈ Icc (1 : ℕ) m, R_nat k) = ∑ k ∈ Icc (1 : ℕ) m, (R_nat k : ℤ) := by
    change (Nat.cast (∑ k ∈ Icc (1 : ℕ) m, R_nat k) : ℤ) = ∑ k ∈ Icc (1 : ℕ) m, (R_nat k : ℤ)
    push_cast
    rfl
  have step6 : ∑ y ∈ S, (y : ℤ) = ∑ k ∈ Icc (1 : ℕ) m, (R_nat k : ℤ) :=
    Eq.trans step4 step5
  have step7 : ∀ k, R_nat k = modInv p (k * (k + (1 : ℕ))) := by
    intro k
    exact congr_fun h_R_nat k
  have step8 : ∀ k, (R_nat k : ℤ) = (modInv p (k * (k + (1 : ℕ))) : ℤ) := by
    intro k
    exact congrArg (fun x : ℕ => (x : ℤ)) (step7 k)
  have step9 : ∀ k, R k = (modInv p (k * (k + (1 : ℕ))) : ℤ) := by
    intro k
    exact congr_fun h_R k
  have step10 : ∀ k, (modInv p (k * (k + (1 : ℕ))) : ℤ) = (R_nat k : ℤ) := by
    intro k
    exact (step8 k).symm
  have step11 : ∀ k, R k = (R_nat k : ℤ) := by
    intro k
    exact Eq.trans (step9 k) (step10 k)
  have step12 : ∀ k, (R_nat k : ℤ) = R k := by
    intro k
    exact (step11 k).symm
  have step13 : ∑ k ∈ Icc (1 : ℕ) m, (R_nat k : ℤ) = ∑ k ∈ Icc (1 : ℕ) m, R k := by
    refine Finset.sum_congr rfl fun k _ => step12 k
  have step14 : ∑ y ∈ S, (y : ℤ) = ∑ k ∈ Icc (1 : ℕ) m, R k :=
    Eq.trans step6 step13
  exact step14

lemma putnam_2025_b5_19 (S T : Finset ℕ) :
  (S \ T).card = S.card - (S ∩ T).card := by
  have h_eq : S \ T = S \ (S ∩ T) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [h_eq]
  apply Finset.card_sdiff_of_subset
  intro x hx
  simp only [Finset.mem_inter] at hx
  exact hx.1

lemma putnam_2025_b5_14
  (p : ℕ)
  (hp_prime : Nat.Prime p)
  (hp_gt : (3 : ℕ) < p)
  (hp_ge : (11 : ℕ) ≤ p)
  (_hp_pos : (0 : ℤ) < (p : ℤ))
  (m : ℕ)
  (hm : m = (p - (1 : ℕ)) / (2 : ℕ))
  (R : ℕ → ℤ)
  (hR : R = fun (k : ℕ) => (modInv p (k * (k + (1 : ℕ))) : ℤ))
  (hRm : R m = (p : ℤ) - (4 : ℤ))
  (hs : Icc (1 : ℕ) (p - (2 : ℕ)) = Icc (1 : ℕ) m ∪ Icc (m + (1 : ℕ)) ((2 : ℕ) * m - (1 : ℕ)))
  (hsym : ∀ k ∈ Icc (1 : ℕ) (m - (1 : ℕ)), R k = R (p - (1 : ℕ) - k))
  (hj_disj : Disjoint (Icc (1 : ℕ) m) (Icc (m + (1 : ℕ)) ((2 : ℕ) * m - (1 : ℕ)))) :
  ∑ k ∈ Icc (m + (1 : ℕ)) ((2 : ℕ) * m - (1 : ℕ)), R k = ∑ k ∈ Ico (1 : ℕ) m, R k := by
  have h2m : (2 : ℕ) * m = p - (1 : ℕ) := by
    rcases hp_prime.eq_two_or_odd with h2 | h_odd <;> omega
  have hIcc_eq_Ico : Icc (1 : ℕ) (m - (1 : ℕ)) = Ico (1 : ℕ) m := by
    ext a
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have h_sum_bij : ∑ k ∈ Icc (1 : ℕ) (m - (1 : ℕ)), R ((2 : ℕ) * m - k) = ∑ k ∈ Icc (m + (1 : ℕ)) ((2 : ℕ) * m - (1 : ℕ)), R k := by
    refine Finset.sum_bij (fun k _ => (2 : ℕ) * m - k) ?_ ?_ ?_ (fun _ _ => rfl)
    .
      intro a ha
      simp only [Finset.mem_Icc] at ha ⊢
      omega
    .
      intro a1 ha1 a2 ha2 heq
      change (2 : ℕ) * m - a1 = (2 : ℕ) * m - a2 at heq
      simp only [Finset.mem_Icc] at ha1 ha2
      omega
    .
      intro b hb
      simp only [Finset.mem_Icc] at hb
      refine ⟨(2 : ℕ) * m - b, ?_, ?_⟩
      .
        simp only [Finset.mem_Icc]
        omega
      .
        change (2 : ℕ) * m - ((2 : ℕ) * m - b) = b
        omega
  calc
    ∑ k ∈ Icc (m + (1 : ℕ)) ((2 : ℕ) * m - (1 : ℕ)), R k
      = ∑ k ∈ Icc (1 : ℕ) (m - (1 : ℕ)), R ((2 : ℕ) * m - k) := h_sum_bij.symm
    _ = ∑ k ∈ Icc (1 : ℕ) (m - (1 : ℕ)), R k                 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [h2m]
      exact (hsym k hk).symm
    _ = ∑ k ∈ Ico (1 : ℕ) m, R k                             := by rw [hIcc_eq_Ico]

lemma putnam_2025_b5_30
    (p : ℕ)
    (hp_prime : Nat.Prime p)
    (hp_gt : (3 : ℕ) < p)
    (hp_ge : (11 : ℕ) ≤ p)
    (_hp_pos : (0 : ℤ) < (p : ℤ))
    (D_set : Finset ℕ)
    (H_des_eq : (descentCount p : ℤ) = (D_set.card : ℤ))
    (h_bound_D : (4 : ℤ) * (D_set.card : ℤ) > (p : ℤ) - (4 : ℤ)) :
    (p : ℚ) / (4 : ℚ) - (1 : ℚ) < (descentCount p : ℚ) := by
  have step4 : (p : ℤ) - (4 : ℤ) < (4 : ℤ) * (descentCount p : ℤ) := by
    calc (p : ℤ) - (4 : ℤ) < (4 : ℤ) * (D_set.card : ℤ) := h_bound_D
      _ = (4 : ℤ) * (descentCount p : ℤ) := by rw [← H_des_eq]
  have step5 : (((p : ℤ) - (4 : ℤ) : ℤ) : ℚ) < (((4 : ℤ) * (descentCount p : ℤ) : ℤ) : ℚ) :=
    Int.cast_lt.mpr step4
  have step6 : (p : ℚ) - (4 : ℚ) < (4 : ℚ) * (descentCount p : ℚ) := by
    have h : (((p : ℤ) - (4 : ℤ) : ℤ) : ℚ) < (((4 : ℤ) * (descentCount p : ℤ) : ℤ) : ℚ) := step5
    push_cast at h
    exact h
  have step7 : (1 / 4 : ℚ) * ((p : ℚ) - (4 : ℚ)) < (1 / 4 : ℚ) * ((4 : ℚ) * (descentCount p : ℚ)) := by
    linarith [step6]
  have step8 : (1 / 4 : ℚ) * ((4 : ℚ) * (descentCount p : ℚ)) = ((1 / 4 : ℚ) * (4 : ℚ)) * (descentCount p : ℚ) := by
    rw [← mul_assoc]
  have step9 : (1 / 4 : ℚ) * (4 : ℚ) = (1 : ℚ) := by
    norm_num
  have step10 : ((1 / 4 : ℚ) * (4 : ℚ)) * (descentCount p : ℚ) = (descentCount p : ℚ) := by
    rw [step9, one_mul]
  have step11 : (1 / 4 : ℚ) * ((p : ℚ) - (4 : ℚ)) = (1 / 4 : ℚ) * (p : ℚ) - (1 / 4 : ℚ) * (4 : ℚ) := by
    ring
  have step12 : (1 / 4 : ℚ) * (p : ℚ) = (p : ℚ) / (4 : ℚ) := by
    ring
  have step13 : (1 / 4 : ℚ) * (4 : ℚ) = (1 : ℚ) := by
    norm_num
  have step14 : (1 / 4 : ℚ) * ((p : ℚ) - (4 : ℚ)) = (p : ℚ) / (4 : ℚ) - (1 : ℚ) := by
    rw [step11, step12, step13]
  have step15 : (p : ℚ) / (4 : ℚ) - (1 : ℚ) < (descentCount p : ℚ) := by
    calc (p : ℚ) / (4 : ℚ) - (1 : ℚ) = (1 / 4 : ℚ) * ((p : ℚ) - (4 : ℚ)) := step14.symm
      _ < (1 / 4 : ℚ) * ((4 : ℚ) * (descentCount p : ℚ)) := step7
      _ = ((1 / 4 : ℚ) * (4 : ℚ)) * (descentCount p : ℚ) := step8
      _ = (descentCount p : ℚ) := step10
  have step16 : (p : ℚ) / (4 : ℚ) - (1 : ℚ) < (descentCount p : ℚ) := step15
  exact step16

lemma putnam_2025_b5_8 (p : ℕ) (hp_prime : Nat.Prime p) (hp_gt : (3 : ℕ) < p) (hp_ge : (11 : ℕ) ≤ p)
    (_hp_pos : (0 : ℤ) < (p : ℤ)) (m : ℕ)
    (hm : m = (p - (1 : ℕ)) / (2 : ℕ))
    (hdvd_int : (p : ℤ) ∣ ((m * (m + (1 : ℕ)) : ℕ) : ℤ) * (-4 : ℤ) - (1 : ℤ))
    (hcast : ((m * (m + (1 : ℕ)) : ℕ) : ZMod p) * ((-4 : ℤ) : ZMod p) - (1 : ZMod p) = (0 : ZMod p))
    (hc_eq : ((m * (m + (1 : ℕ)) : ℕ) : ZMod p) * ((-4 : ℤ) : ZMod p) = (1 : ZMod p))
    (hc2 : ((-4 : ℤ) : ZMod p) = (((p - (4 : ℕ)) : ℕ) : ZMod p)) :
    ((m * (m + (1 : ℕ)) : ℕ) : ZMod p) ≠ (0 : ZMod p) := by
  intro h
  haveI : Fact p.Prime := ⟨hp_prime⟩
  rw [h, zero_mul] at hc_eq
  exact zero_ne_one hc_eq

lemma putnam_2025_b5_2 (p : ℕ) (hp_prime : Nat.Prime p) :
  ∀ (y : ℕ), ((modInv p y : ℤ) : ZMod p) = (y : ZMod p)⁻¹ := by
  haveI : NeZero p := ⟨hp_prime.ne_zero⟩
  intro y
  simp

theorem putnam_2025_b5
    (p : ℕ)
    (hp_prime : p.Prime)
    (hp_gt : 3 < p) :
    (p : ℚ) / 4 - 1 < descentCount p := by
  rcases lt_or_ge p 11 with hp_lt | hp_ge
  .
    interval_cases p
    .
      exact False.elim (by revert hp_prime; decide)
    .
      have hc : descentCount 5 = 1 := rfl; rw [hc]; norm_num
    .
      exact False.elim (by revert hp_prime; decide)
    .
      have hc : descentCount 7 = 1 := rfl; rw [hc]; norm_num
    .
      exact False.elim (by revert hp_prime; decide)
    .
      exact False.elim (by revert hp_prime; decide)
    .
      exact False.elim (by revert hp_prime; decide)
  have _hp_pos : 0 < (p : ℤ) := by exact_mod_cast hp_prime.pos
  let m := (p - 1) / 2
  let x := fun k : ℕ ↦ (modInv p k : ℤ)
  let R := fun k : ℕ ↦ (modInv p (k * (k + 1)) : ℤ)
  let D_set := Finset.filter (fun k : ℕ ↦ x (k + 1) < x k) (Finset.Icc 1 (p - 2))
  have H_des_eq : (descentCount p : ℤ) = (D_set.card : ℤ) := by
    dsimp [descentCount, D_set, x]
    have h_eq : Finset.filter (fun k ↦ modInv p (k + 1) < modInv p k) (Finset.Icc 1 (p - 2)) = Finset.filter (fun k ↦ (modInv p (k + 1) : ℤ) < (modInv p k : ℤ)) (Finset.Icc 1 (p - 2)) := by
      apply Finset.filter_congr; intro k _hk; exact Int.ofNat_lt.symm
    rw [h_eq]
  have sum_eq : (p : ℤ) * D_set.card = p^2 - 3*p + 2 - ∑ k ∈ Finset.Icc 1 (p - 2), R k := by
    have h_zmod_bounds : ∀ b : ZMod p, b ≠ 0 → 1 ≤ (b.val : ℤ) ∧ (b.val : ℤ) ≤ p - 1 := by
      intro b hb
      have h1 : b.val ≠ 0 := by
        intro h_zero
        have : b = 0 := by exact putnam_2025_b5_0 p b h_zero
        exact hb this
      have h2 : b.val < p := by exact putnam_2025_b5_1 p hp_prime hp_gt hp_ge b hb h1
      omega
    have to_zmod : ∀ y : ℕ, (((modInv p y : ℤ) : ZMod p)) = (y : ZMod p)⁻¹ := by
      exact fun (y : ℕ) ↦ putnam_2025_b5_2 p hp_prime y
    have H_diff : ∀ k ∈ Finset.Icc 1 (p - 2), x k - x (k + 1) = if x (k + 1) < x k then R k else R k - p := by
      intro k hk; rw [mem_Icc] at hk
      have hk_ne_z : (k : ZMod p) ≠ 0 := by
        intro h; have hdvd : p ∣ k := (ZMod.natCast_zmod_eq_zero_iff_dvd k p).mp h
        have : p ≤ k := Nat.le_of_dvd (by omega) hdvd; omega
      have hk1_ne_z : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h; have hdvd : p ∣ (k + 1) := (ZMod.natCast_zmod_eq_zero_iff_dvd (k + 1) p).mp h
        have : p ≤ k + 1 := Nat.le_of_dvd (by omega) hdvd; omega
      apply putnam_2025_b5_3 p hp_prime hp_gt hp_ge _hp_pos x rfl R rfl h_zmod_bounds to_zmod k hk hk_ne_z hk1_ne_z
    have H_A_card : ∑ k ∈ Finset.Icc 1 (p - 2), (if x (k + 1) < x k then (0 : ℤ) else 1) = (p - 2 : ℤ) - (D_set.card : ℤ) := by
      exact putnam_2025_b5_4 p hp_prime hp_gt hp_ge _hp_pos x rfl D_set rfl
    have sum_mod : ∑ k ∈ Finset.Icc 1 (p - 2), (x k - x (k + 1)) = (2 - (p : ℤ)) := by
      exact putnam_2025_b5_5 p hp_prime hp_gt x rfl
    have H_sum_Rhs : ∑ k ∈ Finset.Icc 1 (p - 2), (if x (k + 1) < x k then R k else R k - p) = ∑ k ∈ Finset.Icc 1 (p - 2), R k - p * ∑ k ∈ Finset.Icc 1 (p - 2), (if x (k + 1) < x k then (0 : ℤ) else 1) := by
      have hd : ∀ k ∈ Finset.Icc 1 (p - 2), (if x (k + 1) < x k then R k else R k - p) = R k - p * (if x (k + 1) < x k then (0:ℤ) else 1) := by intro k _hk; split_ifs <;> ring
      rw [sum_congr rfl hd, sum_sub_distrib, ← mul_sum]
    have H_tot : ∑ k ∈ Finset.Icc 1 (p - 2), (x k - x (k + 1)) = ∑ k ∈ Finset.Icc 1 (p - 2), (if x (k + 1) < x k then R k else R k - p) := sum_congr rfl H_diff
    rw [sum_mod, H_sum_Rhs, H_A_card] at H_tot; linarith
  have hRm : R m = (p : ℤ) - 4 := by
    have hdvd_int : (p : ℤ) ∣ (((m * (m + 1) : ℕ) : ℤ) * (-4) - 1) := by
      have hid : (((m * (m + 1) : ℕ) : ℤ) * (-4) - 1) = -(2 * (m : ℤ) + 1) * (2 * (m : ℤ) + 1) := by push_cast; ring
      have hm_sub : 2 * (m : ℤ) + 1 = p := by exact putnam_2025_b5_6 p hp_prime hp_gt m rfl
      rw [hid, hm_sub]; use -p; ring
    have hcast : ((m * (m + 1) : ℕ) : ZMod p) * (-4 : ℤ) - 1 = 0 := by
      have hh : (((((m * (m + 1) : ℕ) : ℤ) * (-4) - 1) : ℤ) : ZMod p) = ((m * (m + 1) : ℕ) : ZMod p) * (-4 : ℤ) - 1 := by push_cast; rfl
      rw [← hh]; exact (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr hdvd_int
    have hc_eq : ((m * (m + 1) : ℕ) : ZMod p) * (-4 : ℤ) = 1 := sub_eq_zero.mp hcast
    have hc2 : ((-4 : ℤ) : ZMod p) = ((p - 4 : ℕ) : ZMod p) := by
      have h_sub : ((-4 : ℤ) : ZMod p) - ((p - 4 : ℕ) : ZMod p) = 0 := by
        apply putnam_2025_b5_7 p hp_prime hp_gt hp_ge _hp_pos
      exact sub_eq_zero.mp h_sub
    have h_m_mul_ne_z : ((m * (m + 1) : ℕ) : ZMod p) ≠ 0 := by
      exact putnam_2025_b5_8 p hp_prime hp_gt hp_ge _hp_pos m rfl hdvd_int hcast hc_eq hc2
    have hinv : ((m * (m + 1) : ℕ) : ZMod p)⁻¹ = (-4 : ℤ) := by
      exact ZMod.inv_eq_of_mul_eq_one p (↑(m * (m + (1 : ℕ)))) (↑(-4 : ℤ)) hc_eq
    have h1 : ((((m*(m+1) : ℕ) : ZMod p)⁻¹.val : ℕ) : ZMod p) = ((m*(m+1) : ℕ) : ZMod p)⁻¹ := by
      exact putnam_2025_b5_10 p hp_prime hp_gt hp_ge m rfl hcast hc_eq hc2 h_m_mul_ne_z hinv
    have heq_zmod : ((((m*(m+1) : ℕ) : ZMod p)⁻¹.val : ℕ) : ZMod p) = ((p - 4 : ℕ) : ZMod p) := by rw [h1, hinv, hc2]
    apply putnam_2025_b5_11 p hp_prime hp_gt hp_ge _hp_pos m rfl R rfl hdvd_int hcast hc_eq hc2 h_m_mul_ne_z hinv h1 heq_zmod
  have h_boundR : ∑ k ∈ Finset.Icc 1 (p - 2), R k ≤ (m : ℤ) * (2 * (p:ℤ) - (m:ℤ) - 1) - ((p:ℤ) - 4) := by
    have hs : Finset.Icc 1 (p - 2) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m - 1) := by
      exact putnam_2025_b5_12 p hp_prime hp_gt hp_ge m rfl
    have hsym : ∀ k ∈ Finset.Icc 1 (m - 1), R k = R (p - 1 - k) := by
      exact fun (k : ℕ) (a : k ∈ Icc (1 : ℕ) (m - (1 : ℕ))) ↦
        putnam_2025_b5_13 p hp_prime hp_gt hp_ge _hp_pos ((p - (1 : ℕ)) / (2 : ℕ)) rfl R rfl k a
    have hj_disj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m - 1)) := by rw [Finset.disjoint_left]; intro a ha1 ha2; rw [Finset.mem_Icc] at ha1 ha2; omega
    have hs2 : ∑ k ∈ Finset.Icc (m + 1) (2 * m - 1), R k = ∑ k ∈ Finset.Ico 1 m, R k := by
      apply putnam_2025_b5_14 p hp_prime hp_gt hp_ge _hp_pos m rfl R rfl hRm hs hsym hj_disj
    have ht : ∑ k ∈ Finset.Icc 1 m, R k = ∑ k ∈ Finset.Ico 1 m, R k + R m := by
      exact putnam_2025_b5_15 p hp_prime hp_gt m rfl R rfl
    let R_nat := fun k : ℕ ↦ modInv p (k * (k + 1))
    let S := Finset.image R_nat (Finset.Icc 1 m)
    have hj : ∀ a ∈ Finset.Icc 1 m, ∀ b ∈ Finset.Icc 1 m, R_nat a = R_nat b → a = b := by
      apply putnam_2025_b5_16 p hp_prime hp_gt hp_ge m rfl R_nat rfl
    have hc : S.card = m := by
      apply putnam_2025_b5_17 p hp_prime hp_gt m rfl R_nat rfl S rfl hj
    have hsubR : S ⊆ Finset.Icc 1 (p - 1) := by
      exact
        putnam_2025_b5_18 p hp_prime hp_gt hp_ge ((p - (1 : ℕ)) / (2 : ℕ)) rfl
          (fun (k : ℕ) ↦ modInv p (k * (k + (1 : ℕ)))) rfl S rfl
    let T := Finset.Icc (p - m) (p - 1); have hT_card : T.card = m := by dsimp [T]; rw [Nat.card_Icc]; omega
    have hbound1 : ∑ y ∈ S, y ≤ ∑ i ∈ T, i := by
      have eq_inter : T ∩ S = S ∩ T := Finset.inter_comm T S
      have h1 : (S \ T).card = S.card - (S ∩ T).card := by
        exact putnam_2025_b5_19 S T
      have h2 : (T \ S).card = T.card - (S ∩ T).card := by
        exact putnam_2025_b5_20 S T eq_inter
      have hC : (S \ T).card = (T \ S).card := by rw [h1, h2, hc, hT_card]
      have hSA : ∑ x ∈ S \ T, x ≤ (S \ T).card * (p - m - 1) := by
        have h_const : ∑ _x ∈ S \ T, (p - m - 1) = (S \ T).card * (p - m - 1) := by
          exact putnam_2025_b5_21 p m S T
        rw [← h_const]; apply Finset.sum_le_sum; intro i hi
        have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1; have hi_not_T : i ∉ T := (Finset.mem_sdiff.mp hi).2; have hi_bounds : i ∈ Finset.Icc 1 (p - 1) := hsubR hiS
        dsimp [T] at hi_not_T; rw [Finset.mem_Icc] at hi_bounds; have hi_not_T_eq : ¬ (p - m ≤ i ∧ i ≤ p - 1) := by intro h_bad; exact hi_not_T (by rw [Finset.mem_Icc] ; exact h_bad)
        omega
      have hC2 : (S \ T).card * (p - m - 1) ≤ (T \ S).card * (p - m) := by rw [hC]; exact Nat.mul_le_mul_left _ (by omega)
      have hSB : (T \ S).card * (p - m) ≤ ∑ x ∈ T \ S, x := by
        have h_const : ∑ _x ∈ T \ S, (p - m) = (T \ S).card * (p - m) := by
          exact putnam_2025_b5_22 p m S T
        rw [← h_const]; apply Finset.sum_le_sum; intro i hi
        have hiT : i ∈ T := (Finset.mem_sdiff.mp hi).1; dsimp [T] at hiT; rw [Finset.mem_Icc] at hiT; omega
      have h_sum_le : ∑ x ∈ S \ T, x ≤ ∑ x ∈ T \ S, x := le_trans hSA (le_trans hC2 hSB)
      have eqS : ∑ x ∈ S, x = ∑ x ∈ S ∩ T, x + ∑ x ∈ S \ T, x := by
        exact putnam_2025_b5_24 T S
      have eqT : ∑ x ∈ T, x = ∑ x ∈ T ∩ S, x + ∑ x ∈ T \ S, x := by
        exact putnam_2025_b5_24 S T
      have eq_inter_sum : ∑ x ∈ T ∩ S, x = ∑ x ∈ S ∩ T, x := by rw [eq_inter]
      omega
    have hbound2 : 2 * ∑ y ∈ S, y ≤ m * (2 * p - m - 1) := by
      have ht : 2 * ∑ i ∈ T, i = m * (2 * p - m - 1) := by
        exact putnam_2025_b5_25 p hp_prime hp_gt hp_ge m rfl T rfl hT_card
      omega
    have hs_eq : ∑ y ∈ S, y = ∑ k ∈ Finset.Icc 1 m, R_nat k := Finset.sum_image hj
    have c1 : ((∑ y ∈ S, y : ℕ) : ℤ) = ∑ y ∈ S, (y : ℤ) := by exact Nat.cast_sum S (fun y ↦ y)
    have c2 : ((∑ k ∈ Finset.Icc 1 m, R_nat k : ℕ) : ℤ) = ∑ k ∈ Finset.Icc 1 m, (R_nat k : ℤ) := by exact Nat.cast_sum _ _
    have heq_sum : ∑ y ∈ S, (y : ℤ) = ∑ k ∈ Finset.Icc 1 m, R k := by exact sum_image hj
    have hcast_le : ((2 * ∑ y ∈ S, y : ℕ) : ℤ) ≤ (((m * (2 * p - m - 1)) : ℕ) : ℤ) := by exact_mod_cast hbound2
    have h_left : ((2 * ∑ y ∈ S, y : ℕ) : ℤ) = 2 * ∑ k ∈ Finset.Icc 1 m, R k := by
      apply putnam_2025_b5_27 p hp_prime hp_gt hp_ge _hp_pos m rfl R rfl R_nat rfl S rfl rfl heq_sum
    have hp3 : (((m * (2 * p - m - 1)) : ℕ) : ℤ) = (m : ℤ) * (2 * (p:ℤ) - (m:ℤ) - 1) := by
      apply putnam_2025_b5_28 p hp_gt m rfl
    have h_final_int : 2 * ∑ k ∈ Finset.Icc 1 m, R k ≤ (m : ℤ) * (2 * (p:ℤ) - (m:ℤ) - 1) := by omega
    have hsub_sum : ∑ k ∈ Finset.Icc 1 (p - 2), R k = 2 * ∑ k ∈ Finset.Icc 1 m, R k - R m := by rw [hs, Finset.sum_union hj_disj, hs2, ht]; omega
    omega
  have h_result : (p : ℤ) * (4 * (D_set.card : ℤ) - ((p:ℤ) - 4)) ≥ -9 := by
    have h_id : 4 * ((p:ℤ)^2 - 3 * (p:ℤ) + 2 - ((m : ℤ) * (2 * (p:ℤ) - (m:ℤ) - 1) - ((p:ℤ) - 4))) = (p : ℤ) * ((p:ℤ) - 4) - 9 := by
      have hp_m : (p : ℤ) = 2 * (m : ℤ) + 1 := by
        exact putnam_2025_b5_29 p hp_prime hp_gt m rfl
      calc 4 * ((p:ℤ)^2 - 3 * (p:ℤ) + 2 - ((m : ℤ) * (2 * (p:ℤ) - (m:ℤ) - 1) - ((p:ℤ) - 4)))
        _ = 4 * ((2*(m:ℤ)+1)^2 - 3*(2*(m:ℤ)+1) + 2 - ((m:ℤ) * (2*(2*(m:ℤ)+1) - (m:ℤ) - 1) - ((2*(m:ℤ)+1) - 4))) := by rw [hp_m]
        _ = (2*(m:ℤ)+1) * ((2*(m:ℤ)+1) - 4) - 9 := by ring
        _ = (p : ℤ) * ((p:ℤ) - 4) - 9 := by rw [← hp_m]
    calc (p : ℤ) * (4 * D_set.card - ((p:ℤ) - 4))
      _ = 4 * ((p:ℤ) * D_set.card) - (p:ℤ) * ((p:ℤ) - 4) := by ring
      _ = 4 * ((p:ℤ)^2 - 3 * (p:ℤ) + 2 - ∑ k ∈ Finset.Icc 1 (p - 2), R k) - (p:ℤ) * ((p:ℤ) - 4) := by rw [sum_eq]
      _ ≥ 4 * ((p:ℤ)^2 - 3 * (p:ℤ) + 2 - ((m : ℤ) * (2 * (p:ℤ) - (m:ℤ) - 1) - ((p:ℤ) - 4))) - (p:ℤ) * ((p:ℤ) - 4) := by linarith [h_boundR]
      _ = -9 := by linarith [h_id]
  have h_bound_D : 4 * (D_set.card : ℤ) > (p : ℤ) - 4 := by
    by_contra h_not
    push_neg at h_not
    have p_odd : (p : ℤ) % 2 = 1 := by
      have h1 : (p : ℤ) % 2 = 0 ∨ (p : ℤ) % 2 = 1 := by omega
      rcases h1 with h0 | h1
      .
        have hp2_mod : p % 2 = 0 := by exact_mod_cast h0
        have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero hp2_mod
        have hp2_eq : 2 = p := (Nat.dvd_prime hp_prime).mp hdvd |>.resolve_left (by decide)
        omega
      .
        exact h1
    have h_even : (4 * (D_set.card : ℤ)) % 2 = 0 := by omega
    have h_odd : ((p : ℤ) - 4) % 2 = 1 := by omega
    have h_neq : 4 * (D_set.card : ℤ) ≠ p - 4 := by intro h; rw [h] at h_even; omega
    have h_le_1 : 4 * (D_set.card : ℤ) - ((p : ℤ) - 4) ≤ -1 := by omega
    have hp_neg : (p : ℤ) * (4 * (D_set.card : ℤ) - ((p : ℤ) - 4)) ≤ -p := by nlinarith [_hp_pos, h_le_1]
    have hp_lim : (p : ℤ) ≤ 9 := by linarith [h_result]
    omega
  exact putnam_2025_b5_30 p hp_prime hp_gt hp_ge _hp_pos D_set H_des_eq h_bound_D

#print axioms putnam_2025_b5
