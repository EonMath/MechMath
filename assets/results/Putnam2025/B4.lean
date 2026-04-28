import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 0
open BigOperators Finset Matrix

lemma putnam_2025_b4_14
  (m : ℕ)
  (A : Matrix (Fin (m + (2 : ℕ))) (Fin (m + (2 : ℕ))) ℕ)
  (S : ℕ)
  (hS : S = ∑ i : Fin (m + (2 : ℕ)), ∑ j : Fin (m + (2 : ℕ)), A i j)
  (N : ℕ)
  (H1 : ∀ (i j : Fin (m + (2 : ℕ))), A i j ≠ (0 : ℕ) → A i j + m ≤ (i : ℕ) + (j : ℕ))
  (P : Finset (Fin (m + (2 : ℕ)) × Fin (m + (2 : ℕ))))
  (hP : P = Finset.filter (fun p => A p.1 p.2 ≠ (0 : ℕ)) Finset.univ)
  (h_N_eq_card : P.card = N) :
  S + m * N ≤ ∑ p ∈ P, (p.1 : ℕ) + ∑ p ∈ P, (p.2 : ℕ) :=
by
  have hS_eq : S = ∑ p ∈ P, A p.1 p.2 := by
    have h1 : ∑ i : Fin (m + (2 : ℕ)), ∑ j : Fin (m + (2 : ℕ)), A i j = ∑ p ∈ (Finset.univ : Finset (Fin (m + (2 : ℕ)) × Fin (m + (2 : ℕ)))), A p.1 p.2 := by
      rw [← Finset.sum_product']
      rw [Finset.univ_product_univ]
    rw [hS, h1, hP]
    symm
    apply Finset.sum_filter_of_ne
    intro x _ hx
    exact hx
  have H2 : ∀ p ∈ P, A p.1 p.2 + m ≤ (p.1 : ℕ) + (p.2 : ℕ) := by
    intro p hp
    have hp_ne_zero : A p.1 p.2 ≠ (0 : ℕ) := by
      rw [hP, Finset.mem_filter] at hp
      exact hp.2
    exact H1 p.1 p.2 hp_ne_zero
  calc
    S + m * N = (∑ p ∈ P, A p.1 p.2) + m * P.card := by rw [hS_eq, ← h_N_eq_card]
    _ = (∑ p ∈ P, A p.1 p.2) + P.card * m := by rw [mul_comm m P.card]
    _ = (∑ p ∈ P, A p.1 p.2) + ∑ p ∈ P, m := by
      rw [Finset.sum_const]
      simp
    _ = ∑ p ∈ P, (A p.1 p.2 + m) := Finset.sum_add_distrib.symm
    _ ≤ ∑ p ∈ P, ((p.1 : ℕ) + (p.2 : ℕ)) := Finset.sum_le_sum H2
    _ = (∑ p ∈ P, (p.1 : ℕ)) + ∑ p ∈ P, (p.2 : ℕ) := Finset.sum_add_distrib

lemma putnam_2025_b4_13
  (m : ℕ)
  (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
  (S N : ℕ)
  (P : Finset (Fin (m + 2) × Fin (m + 2)))
  (hS : S = ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), A i j)
  (h_N_eq_card : P.card = N)
  (H_row : ∀ (i : Fin (m + 2)), ∑ j : Fin (m + 2), A i j ≤ ∑ j : Fin (m + 2), if A i j ≠ 0 then m + 2 - (j : ℕ) else 0)
  (H_RHS_row : (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), if A i j ≠ 0 then m + 2 - (j : ℕ) else 0) = ∑ p ∈ P, (m + 2 - (p.2 : ℕ))) :
  S + ∑ p ∈ P, (p.2 : ℕ) ≤ (m + 2) * N := by
  have h1 : ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), A i j ≤ ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), if A i j ≠ 0 then m + 2 - (j : ℕ) else 0 := by
    apply sum_le_sum
    intro i _
    exact H_row i
  have h2 : S ≤ ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), if A i j ≠ 0 then m + 2 - (j : ℕ) else 0 := by
    calc
      S = ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), A i j := hS
      _ ≤ ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), if A i j ≠ 0 then m + 2 - (j : ℕ) else 0 := h1
  have h3 : S ≤ ∑ p ∈ P, (m + 2 - (p.2 : ℕ)) := by
    calc
      S ≤ ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), if A i j ≠ 0 then m + 2 - (j : ℕ) else 0 := h2
      _ = ∑ p ∈ P, (m + 2 - (p.2 : ℕ)) := H_RHS_row
  have h4 : (∑ p ∈ P, (m + 2 - (p.2 : ℕ))) + ∑ p ∈ P, (p.2 : ℕ) = ∑ p ∈ P, (m + 2 - (p.2 : ℕ) + (p.2 : ℕ)) := by
    rw [← sum_add_distrib]
  have h5 : ∑ p ∈ P, (m + 2 - (p.2 : ℕ) + (p.2 : ℕ)) = ∑ p ∈ P, (m + 2) := by
    apply sum_congr rfl
    intro p _
    have hl : (p.2 : ℕ) < m + 2 := p.2.isLt
    omega
  have h6 : ∑ p ∈ P, (m + 2) = (m + 2) * N := by
    calc
      ∑ p ∈ P, (m + 2) = P.card * (m + 2) := by simp only [sum_const, smul_eq_mul, nsmul_eq_mul]
      _ = N * (m + 2) := by rw [h_N_eq_card]
      _ = (m + 2) * N := mul_comm N (m + 2)
  calc
    S + ∑ p ∈ P, (p.2 : ℕ) ≤ (∑ p ∈ P, (m + 2 - (p.2 : ℕ))) + ∑ p ∈ P, (p.2 : ℕ) := by omega
    _ = ∑ p ∈ P, (m + 2 - (p.2 : ℕ) + (p.2 : ℕ)) := h4
    _ = ∑ p ∈ P, (m + 2) := h5
    _ = (m + 2) * N := h6

lemma putnam_2025_b4_11 (m : ℕ) (A : Matrix (Fin (m + (2 : ℕ))) (Fin (m + (2 : ℕ))) ℕ) :
  (∑ i : Fin (m + (2 : ℕ)), ∑ j : Fin (m + (2 : ℕ)), if A i j ≠ (0 : ℕ) then m + (2 : ℕ) - (j : ℕ) else (0 : ℕ)) =
    ∑ p : Fin (m + (2 : ℕ)) × Fin (m + (2 : ℕ)), if A p.1 p.2 ≠ (0 : ℕ) then m + (2 : ℕ) - (p.2 : ℕ) else (0 : ℕ) := by
  symm
  exact Fintype.sum_prod_type _

lemma putnam_2025_b4_10
  (m : ℕ)
  (A : Matrix (Fin (m + (2 : ℕ))) (Fin (m + (2 : ℕ))) ℕ)
  (S : ℕ)
  (hS : S = ∑ i : Fin (m + (2 : ℕ)), ∑ j : Fin (m + (2 : ℕ)), A i j)
  (N : ℕ)
  (P : Finset (Fin (m + (2 : ℕ)) × Fin (m + (2 : ℕ))))
  (h_N_eq_card : P.card = N)
  (H_col : ∀ j : Fin (m + (2 : ℕ)), ∑ i : Fin (m + (2 : ℕ)), A i j ≤ ∑ i : Fin (m + (2 : ℕ)), if A i j ≠ (0 : ℕ) then m + (2 : ℕ) - (i : ℕ) else (0 : ℕ))
  (H_RHS_col : (∑ j : Fin (m + (2 : ℕ)), ∑ i : Fin (m + (2 : ℕ)), if A i j ≠ (0 : ℕ) then m + (2 : ℕ) - (i : ℕ) else (0 : ℕ)) = ∑ p ∈ P, (m + (2 : ℕ) - (p.1 : ℕ))) :
  S + ∑ p ∈ P, (p.1 : ℕ) ≤ (m + (2 : ℕ)) * N := by
  have h_add : ∀ p ∈ P, m + (2 : ℕ) - (p.1 : ℕ) + (p.1 : ℕ) = m + (2 : ℕ) := by
    intro p _
    have h_lt : (p.1 : ℕ) < m + (2 : ℕ) := p.1.isLt
    omega
  have h_sum_add : ∑ p ∈ P, (m + (2 : ℕ) - (p.1 : ℕ) + (p.1 : ℕ)) = ∑ p ∈ P, (m + (2 : ℕ)) := by
    apply sum_congr rfl
    intro p hp
    exact h_add p hp
  have h_sum_const : ∑ p ∈ P, (m + (2 : ℕ)) = N * (m + (2 : ℕ)) := by
    calc
      ∑ p ∈ P, (m + (2 : ℕ)) = P.card * (m + (2 : ℕ)) := by simp only [sum_const, smul_eq_mul, nsmul_eq_mul]
      _ = N * (m + (2 : ℕ)) := by rw [h_N_eq_card]
  have h_id : (∑ p ∈ P, (m + (2 : ℕ) - (p.1 : ℕ))) + ∑ p ∈ P, (p.1 : ℕ) = (m + (2 : ℕ)) * N := by
    calc
      (∑ p ∈ P, (m + (2 : ℕ) - (p.1 : ℕ))) + ∑ p ∈ P, (p.1 : ℕ)
        = ∑ p ∈ P, (m + (2 : ℕ) - (p.1 : ℕ) + (p.1 : ℕ)) := by rw [← sum_add_distrib]
      _ = ∑ p ∈ P, (m + (2 : ℕ)) := h_sum_add
      _ = N * (m + (2 : ℕ)) := h_sum_const
      _ = (m + (2 : ℕ)) * N := by rw [mul_comm]
  have hS_swap : S = ∑ j : Fin (m + (2 : ℕ)), ∑ i : Fin (m + (2 : ℕ)), A i j := by
    calc
      S = ∑ i : Fin (m + (2 : ℕ)), ∑ j : Fin (m + (2 : ℕ)), A i j := hS
      _ = ∑ j : Fin (m + (2 : ℕ)), ∑ i : Fin (m + (2 : ℕ)), A i j := by rw [sum_comm]
  have S_le : S ≤ ∑ j : Fin (m + (2 : ℕ)), ∑ i : Fin (m + (2 : ℕ)), if A i j ≠ (0 : ℕ) then m + (2 : ℕ) - (i : ℕ) else (0 : ℕ) := by
    rw [hS_swap]
    apply sum_le_sum
    intro j _
    exact H_col j
  rw [H_RHS_col] at S_le
  omega

lemma putnam_2025_b4_9
  (m : ℕ)
  (A : Matrix (Fin (m + (2 : ℕ))) (Fin (m + (2 : ℕ))) ℕ)
  (P : Finset (Fin (m + (2 : ℕ)) × Fin (m + (2 : ℕ))))
  (h_P : (P : Set (Fin (m + (2 : ℕ)) × Fin (m + (2 : ℕ)))) = ({p : Fin (m + (2 : ℕ)) × Fin (m + (2 : ℕ)) | A p.1 p.2 ≠ (0 : ℕ)} : Set (Fin (m + (2 : ℕ)) × Fin (m + (2 : ℕ))))) :
  ∑ p ∈ P, (m + (2 : ℕ) - (p.1 : ℕ)) =
    ∑ p : Fin (m + (2 : ℕ)) × Fin (m + (2 : ℕ)), if A p.1 p.2 ≠ (0 : ℕ) then m + (2 : ℕ) - (p.1 : ℕ) else (0 : ℕ) := by
  have hp : ∀ p, p ∈ P ↔ A p.1 p.2 ≠ (0 : ℕ) := by
    intro p
    have h1 : p ∈ (P : Set (Fin (m + (2 : ℕ)) × Fin (m + (2 : ℕ)))) ↔ p ∈ {p : Fin (m + (2 : ℕ)) × Fin (m + (2 : ℕ)) | A p.1 p.2 ≠ (0 : ℕ)} := by rw [h_P]
    exact h1
  have hp_not : ∀ p, p ∉ P ↔ ¬(A p.1 p.2 ≠ (0 : ℕ)) := by
    intro p
    constructor
    .
      intro h1 h2
      exact h1 ((hp p).mpr h2)
    .
      intro h1 h2
      exact h1 ((hp p).mp h2)
  have h_split : ∑ p : Fin (m + (2 : ℕ)) × Fin (m + (2 : ℕ)), (if A p.1 p.2 ≠ (0 : ℕ) then (m + (2 : ℕ) - (p.1 : ℕ)) else (0 : ℕ)) =
      (∑ p ∈ P, (if A p.1 p.2 ≠ (0 : ℕ) then (m + (2 : ℕ) - (p.1 : ℕ)) else (0 : ℕ))) +
      ∑ p ∈ Finset.univ \ P, (if A p.1 p.2 ≠ (0 : ℕ) then (m + (2 : ℕ) - (p.1 : ℕ)) else (0 : ℕ)) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ P)]
    exact add_comm _ _
  have h_sum_P : ∑ p ∈ P, (if A p.1 p.2 ≠ (0 : ℕ) then (m + (2 : ℕ) - (p.1 : ℕ)) else (0 : ℕ)) = ∑ p ∈ P, (m + (2 : ℕ) - (p.1 : ℕ)) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx_A : A x.1 x.2 ≠ (0 : ℕ) := (hp x).mp hx
    rw [if_pos hx_A]
  have h_sum_not_P : ∑ p ∈ Finset.univ \ P, (if A p.1 p.2 ≠ (0 : ℕ) then (m + (2 : ℕ) - (p.1 : ℕ)) else (0 : ℕ)) = (0 : ℕ) := by
    have h_zero : ∑ p ∈ Finset.univ \ P, (if A p.1 p.2 ≠ (0 : ℕ) then (m + (2 : ℕ) - (p.1 : ℕ)) else (0 : ℕ)) = ∑ p ∈ Finset.univ \ P, (0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hx_notin : x ∉ P := (Finset.mem_sdiff.mp hx).2
      have hx_not_A : ¬(A x.1 x.2 ≠ (0 : ℕ)) := (hp_not x).mp hx_notin
      rw [if_neg hx_not_A]
    rw [h_zero]
    apply Finset.sum_eq_zero
    intro x _
    rfl
  rw [h_sum_P, h_sum_not_P] at h_split
  have h_split2 : ∑ p : Fin (m + (2 : ℕ)) × Fin (m + (2 : ℕ)), (if A p.1 p.2 ≠ (0 : ℕ) then (m + (2 : ℕ) - (p.1 : ℕ)) else (0 : ℕ)) = ∑ p ∈ P, (m + (2 : ℕ) - (p.1 : ℕ)) := by
    calc ∑ p : Fin (m + (2 : ℕ)) × Fin (m + (2 : ℕ)), (if A p.1 p.2 ≠ (0 : ℕ) then (m + (2 : ℕ) - (p.1 : ℕ)) else (0 : ℕ))
      _ = (∑ p ∈ P, (m + (2 : ℕ) - (p.1 : ℕ))) + (0 : ℕ) := h_split
      _ = ∑ p ∈ P, (m + (2 : ℕ) - (p.1 : ℕ)) := add_zero _
  exact h_split2.symm

lemma putnam_2025_b4_6
  (m : ℕ)
  (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
  (H1 : ∀ (i j : Fin (m + 2)), A i j ≠ 0 → A i j + m ≤ (i : ℕ) + (j : ℕ))
  (j : Fin (m + 2))
  (epos : A (0 : Fin (m + 2)) j > 0)
  (hz : A (0 : Fin (m + 2)) j ≠ 0)
  (H1_0 : A (0 : Fin (m + 2)) j + m ≤ ((0 : Fin (m + 2)) : ℕ) + (j : ℕ))
  (h_this : (j : ℕ) < m + 2) :
  A (0 : Fin (m + 2)) j ≤ 1 := by
  have h_step2 : ((0 : Fin (m + 2)) : ℕ) = 0 := rfl
  have h_step3 : A (0 : Fin (m + 2)) j + m ≤ 0 + (j : ℕ) := by
    calc A (0 : Fin (m + 2)) j + m ≤ ((0 : Fin (m + 2)) : ℕ) + (j : ℕ) := H1_0
      _ = 0 + (j : ℕ) := by rw [h_step2]
  have h_step4 : 0 + (j : ℕ) = (j : ℕ) := zero_add (j : ℕ)
  have h_step5 : A (0 : Fin (m + 2)) j + m ≤ (j : ℕ) := by
    calc A (0 : Fin (m + 2)) j + m ≤ 0 + (j : ℕ) := h_step3
      _ = (j : ℕ) := h_step4
  have h_step6 : m + 2 = (m + 1) + 1 := rfl
  have h_step7 : (j : ℕ) < (m + 1) + 1 := by omega
  have h_step9 : (j : ℕ) ≤ m + 1 := by omega
  have h_step10 : A (0 : Fin (m + 2)) j + m ≤ m + 1 := le_trans h_step5 h_step9
  have h_step11 : m + 1 = 1 + m := add_comm m 1
  have h_step12 : A (0 : Fin (m + 2)) j + m ≤ 1 + m := by
    calc A (0 : Fin (m + 2)) j + m ≤ m + 1 := h_step10
      _ = 1 + m := h_step11
  have h_step14 : A (0 : Fin (m + 2)) j ≤ 1 := by omega
  exact h_step14

lemma putnam_2025_b4_4 (m : ℕ) (v : Fin (m + (2 : ℕ)) → ℕ) (f : ℕ → ℕ)
  (h_f : f = fun (x : ℕ) => if h : x < m + (2 : ℕ) then v ⟨x, h⟩ else (0 : ℕ))
  (hf_eval : ∀ (x : ℕ) (hx : x < m + (2 : ℕ)), f x = v ⟨x, hx⟩) :
  ∑ x ∈ range (m + (2 : ℕ)), f x = ∑ i : Fin (m + (2 : ℕ)), v i := by
  apply Finset.sum_bij (fun x hx => (⟨x, Finset.mem_range.mp hx⟩ : Fin (m + (2 : ℕ))))
  .
    intro a ha
    exact Finset.mem_univ _
  .
    intro a₁ _ a₂ _ h_eq
    exact congrArg Fin.val h_eq
  .
    intro b _
    exact ⟨b.val, Finset.mem_range.mpr b.isLt, rfl⟩
  .
    intro a ha
    exact hf_eval a (Finset.mem_range.mp ha)

lemma putnam_2025_b4_0 :
  ∀ (M : ℕ) (f : ℕ → ℕ),
    f (0 : ℕ) ≤ (1 : ℕ) →
      (∀ x < M, f (x + (1 : ℕ)) ≤ f x + (1 : ℕ)) →
        f M ≤ ∑ x ∈ range (M + (1 : ℕ)), if f x ≠ (0 : ℕ) then (1 : ℕ) else (0 : ℕ) :=
by
  intro M f h0 h_step
  induction M with
  | zero =>
    rw [sum_range_one]
    split_ifs <;> omega
  | succ K ih =>
    have ih_K := ih (fun x hx => h_step x (by omega))
    rw [sum_range_succ]
    have h_f_succ : f (K + (1 : ℕ)) ≤ f K + (1 : ℕ) := h_step K (by omega)
    split_ifs <;> omega

lemma putnam_2025_b4_15
  (m S N : ℕ)
  (P : Finset (Fin (m + (2 : ℕ)) × Fin (m + (2 : ℕ))))
  (h1 : S + ∑ p ∈ P, (p.1 : ℕ) ≤ (m + (2 : ℕ)) * N)
  (h2 : S + ∑ p ∈ P, (p.2 : ℕ) ≤ (m + (2 : ℕ)) * N)
  (h3 : S + m * N ≤ ∑ p ∈ P, (p.1 : ℕ) + ∑ p ∈ P, (p.2 : ℕ)) :
  (3 : ℕ) * S ≤ (m + (4 : ℕ)) * N := by
  rw [Nat.add_mul] at h1
  rw [Nat.add_mul] at h2
  rw [Nat.add_mul]
  omega

lemma putnam_2025_b4_12 (m : ℕ) (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
  (P : Finset (Fin (m + 2) × Fin (m + 2)))
  (hP : P = {p : Fin (m + 2) × Fin (m + 2) | A p.1 p.2 ≠ 0}.toFinset) :
  ∑ p ∈ P, (m + 2 - (p.2 : ℕ)) =
    ∑ p : Fin (m + 2) × Fin (m + 2), if A p.1 p.2 ≠ 0 then m + 2 - (p.2 : ℕ) else 0 :=
by
  rw [hP]
  have h_eq : {p : Fin (m + 2) × Fin (m + 2) | A p.1 p.2 ≠ 0}.toFinset = Finset.univ.filter (fun p => A p.1 p.2 ≠ 0) := by
    ext p
    simp
  rw [h_eq, Finset.sum_filter]

lemma putnam_2025_b4_8
  (m : ℕ)
  (A : Matrix (Fin (m + (2 : ℕ))) (Fin (m + (2 : ℕ))) ℕ) :
  (∑ i : Fin (m + (2 : ℕ)), ∑ j : Fin (m + (2 : ℕ)), if A i j ≠ (0 : ℕ) then m + (2 : ℕ) - (i : ℕ) else (0 : ℕ)) =
    ∑ p : Fin (m + (2 : ℕ)) × Fin (m + (2 : ℕ)), if A p.1 p.2 ≠ (0 : ℕ) then m + (2 : ℕ) - (p.1 : ℕ) else (0 : ℕ) :=
by
  symm
  exact Fintype.sum_prod_type _

lemma putnam_2025_b4_7 (m : ℕ) (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ) (i : Fin (m + 2))
  (H1_0 : A i (0 : Fin (m + 2)) + m ≤ (i : ℕ) + ((0 : Fin (m + 2)) : ℕ)) :
  A i (0 : Fin (m + 2)) ≤ 1 := by
  have hz : ((0 : Fin (m + 2)) : ℕ) = 0 := rfl
  rw [hz] at H1_0
  have hi : (i : ℕ) ≤ m + 1 := by omega
  have h_bound : A i (0 : Fin (m + 2)) + m ≤ m + 1 := calc
    A i (0 : Fin (m + 2)) + m ≤ (i : ℕ) := by omega
    _ ≤ m + 1 := hi
  omega

lemma putnam_2025_b4_5
    (m : ℕ)
    (v : Fin (m + (2 : ℕ)) → ℕ)
    (f : ℕ → ℕ)
    (h_f : f = fun (x : ℕ) => if h : x < m + (2 : ℕ) then v ⟨x, h⟩ else (0 : ℕ))
    (hf_eval : ∀ (x : ℕ) (hx : x < m + (2 : ℕ)), f x = v ⟨x, hx⟩) :
    (∑ x ∈ range (m + (2 : ℕ)), if f x ≠ (0 : ℕ) then m + (2 : ℕ) - x else (0 : ℕ)) =
      ∑ i : Fin (m + (2 : ℕ)), if v i ≠ (0 : ℕ) then m + (2 : ℕ) - (i : ℕ) else (0 : ℕ) := by
  exact Finset.sum_bij (fun x hx => ⟨x, Finset.mem_range.mp hx⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congr_arg Fin.val h)
    (fun b _ => ⟨b.val, Finset.mem_range.mpr b.isLt, Fin.ext rfl⟩)
    (fun x hx => by
      dsimp only
      rw [hf_eval x (Finset.mem_range.mp hx)])

lemma putnam_2025_b4_2
  (m : ℕ)
  (i : Fin (m + 2))
  (hi : ¬(i : ℕ) = 0)
  (i' : Fin (m + 1))
  (h_i' : (i' : ℕ) = (i : ℕ) - 1) :
  i = i'.succ := by
  ext
  simp only [Fin.val_succ]
  omega

lemma putnam_2025_b4_1
  (f_max_helper : ∀ (M : ℕ) (f : ℕ → ℕ),
    f (0 : ℕ) ≤ (1 : ℕ) →
      (∀ x < M, f (x + (1 : ℕ)) ≤ f x + (1 : ℕ)) →
        f M ≤ ∑ x ∈ range (M + (1 : ℕ)), if f x ≠ (0 : ℕ) then (1 : ℕ) else (0 : ℕ)) :
  ∀ (M : ℕ) (f : ℕ → ℕ),
    f (0 : ℕ) ≤ (1 : ℕ) →
      (∀ x < M, f (x + (1 : ℕ)) ≤ f x + (1 : ℕ)) →
        ∑ x ∈ range (M + (1 : ℕ)), f x ≤ ∑ x ∈ range (M + (1 : ℕ)), if f x ≠ (0 : ℕ) then M + (1 : ℕ) - x else (0 : ℕ) :=
by
  intro M f H1 H2
  have step4 : ∀ m ∈ range (M + (1 : ℕ)), ∀ x < m, f (x + (1 : ℕ)) ≤ f x + (1 : ℕ) := by
    intro m hm x hx
    exact H2 x (by have := mem_range.mp hm; omega)
  have step5 : ∀ m ∈ range (M + (1 : ℕ)), f m ≤ ∑ y ∈ range (m + (1 : ℕ)), if f y ≠ (0 : ℕ) then (1 : ℕ) else (0 : ℕ) := by
    intro m hm
    exact f_max_helper m f H1 (step4 m hm)
  have step6 : ∑ m ∈ range (M + (1 : ℕ)), f m ≤ ∑ m ∈ range (M + (1 : ℕ)), ∑ y ∈ range (m + (1 : ℕ)), if f y ≠ (0 : ℕ) then (1 : ℕ) else (0 : ℕ) :=
    sum_le_sum step5
  have eq_final : (∑ m ∈ range (M + (1 : ℕ)), ∑ y ∈ range (m + (1 : ℕ)), if f y ≠ (0 : ℕ) then (1 : ℕ) else (0 : ℕ)) =
                  ∑ y ∈ range (M + (1 : ℕ)), if f y ≠ (0 : ℕ) then M + (1 : ℕ) - y else (0 : ℕ) := calc
    (∑ m ∈ range (M + (1 : ℕ)), ∑ y ∈ range (m + (1 : ℕ)), if f y ≠ (0 : ℕ) then (1 : ℕ) else (0 : ℕ))
    _ = ∑ m ∈ range (M + (1 : ℕ)), ∑ y ∈ range (M + (1 : ℕ)), (if y ≤ m then (if f y ≠ (0 : ℕ) then (1 : ℕ) else (0 : ℕ)) else (0 : ℕ)) := by
      apply sum_congr rfl
      intro m hm
      have h_le : m + (1 : ℕ) ≤ M + (1 : ℕ) := by
        have : m < M + (1 : ℕ) := mem_range.mp hm
        omega
      rw [← sum_range_add_sum_Ico _ h_le]
      have h_zero : (∑ y ∈ Ico (m + (1 : ℕ)) (M + (1 : ℕ)), if y ≤ m then (if f y ≠ (0 : ℕ) then (1 : ℕ) else (0 : ℕ)) else (0 : ℕ)) = 0 := by
        apply sum_eq_zero
        intro y hy
        have H_le : ¬(y ≤ m) := by
          have : m + (1 : ℕ) ≤ y := (mem_Ico.mp hy).1
          omega
        rw [if_neg H_le]
      rw [h_zero, add_zero]
      apply sum_congr rfl
      intro y hy
      have H_le : y ≤ m := by
        have : y < m + (1 : ℕ) := mem_range.mp hy
        omega
      rw [if_pos H_le]
    _ = ∑ y ∈ range (M + (1 : ℕ)), ∑ m ∈ range (M + (1 : ℕ)), (if y ≤ m then (if f y ≠ (0 : ℕ) then (1 : ℕ) else (0 : ℕ)) else (0 : ℕ)) := Finset.sum_comm
    _ = ∑ y ∈ range (M + (1 : ℕ)), ∑ m ∈ Ico y (M + (1 : ℕ)), (if f y ≠ (0 : ℕ) then (1 : ℕ) else (0 : ℕ)) := by
      apply sum_congr rfl
      intro y hy
      have h_le : y ≤ M + (1 : ℕ) := by
        have : y < M + (1 : ℕ) := mem_range.mp hy
        omega
      rw [← sum_range_add_sum_Ico _ h_le]
      have h_zero : (∑ m ∈ range y, if y ≤ m then (if f y ≠ (0 : ℕ) then (1 : ℕ) else (0 : ℕ)) else (0 : ℕ)) = 0 := by
        apply sum_eq_zero
        intro m hm
        have H_le : ¬(y ≤ m) := by
          have : m < y := mem_range.mp hm
          omega
        rw [if_neg H_le]
      rw [h_zero, zero_add]
      apply sum_congr rfl
      intro m hm
      have H_le : y ≤ m := (mem_Ico.mp hm).1
      rw [if_pos H_le]
    _ = ∑ y ∈ range (M + (1 : ℕ)), if f y ≠ (0 : ℕ) then M + (1 : ℕ) - y else (0 : ℕ) := by
      apply sum_congr rfl
      intro y _
      split_ifs with h
      .
        simp [sum_const, Nat.card_Ico]
      .
        simp
  rw [eq_final] at step6
  exact step6

lemma putnam_2025_b4_3
  (m : ℕ)
  (j : Fin (m + 2))
  (hj : ¬(j : ℕ) = 0)
  (j' : Fin (m + 1))
  (h_j' : (j' : ℕ) = (j : ℕ) - 1) :
  j = j'.succ := by
  apply Fin.ext
  have h_succ : (j'.succ : ℕ) = (j' : ℕ) + 1 := Fin.val_succ j'
  omega

theorem putnam_2025_b4
    (m : ℕ)
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (ha : ∀ (i j : Fin (m + 2)), (i : ℕ) + (j : ℕ) ≤ m → A i j = 0)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (S : ℕ)
    (hS : S = ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), A i j)
    (N : ℕ)
    (hN : N = #{p : Fin (m + 2) × Fin (m + 2) | A p.1 p.2 ≠ 0}) :
    3 * S ≤ (m + 4) * N := by
  have f_max_helper : ∀ (M : ℕ) (f : ℕ → ℕ),
    f 0 ≤ 1 →
    (∀ x < M, f (x + 1) ≤ f x + 1) →
    f M ≤ ∑ x ∈ Finset.range (M + 1), if f x ≠ 0 then (1 : ℕ) else 0 := by
    exact
      fun (M : ℕ) (f : ℕ → ℕ) (a : f (0 : ℕ) ≤ (1 : ℕ))
        (a_1 : ∀ x < M, f (x + (1 : ℕ)) ≤ f x + (1 : ℕ)) ↦
      putnam_2025_b4_0 M f a a_1
  have sum_bound : ∀ (M : ℕ) (f : ℕ → ℕ),
    f 0 ≤ 1 →
    (∀ x < M, f (x + 1) ≤ f x + 1) →
    ∑ x ∈ Finset.range (M + 1), f x ≤ ∑ x ∈ Finset.range (M + 1), if f x ≠ 0 then (M + 1 - x) else 0 := by
    exact
      fun (M : ℕ) (f : ℕ → ℕ) (a : f (0 : ℕ) ≤ (1 : ℕ))
        (a_1 : ∀ x < M, f (x + (1 : ℕ)) ≤ f x + (1 : ℕ)) ↦
      putnam_2025_b4_1 f_max_helper M f a a_1
  have H1 : ∀ i j : Fin (m+2), A i j ≠ 0 → A i j + m ≤ (i : ℕ) + (j : ℕ) := by
    intro i j hne
    generalize hk : (i : ℕ) + (j : ℕ) = k
    revert i j hne
    induction' k using Nat.strong_induction_on with k ih
    intro i j h_ne hk
    by_cases h_le : (i : ℕ) + (j : ℕ) ≤ m
    .
      have h0 := ha i j h_le
      omega
    .
      by_cases hj : (j : ℕ) = 0
      .
        by_cases hi : (i : ℕ) = 0
        .
          omega
        .
          let i' : Fin (m+1) := ⟨(i : ℕ) - 1, by omega⟩
          have hi_succ : i = Fin.succ i' := by exact putnam_2025_b4_3 m i hi i' rfl
          have h_cast : (Fin.castSucc i' : ℕ) = (i : ℕ) - 1 := rfl
          have hhb := hb i' j
          have H_A_le : A i j ≤ A (Fin.castSucc i') j + 1 := by
            rw [hi_succ]
            rcases hhb with h_eq | h_eq
            .
              rw [h_eq]; omega
            .
              rw [h_eq]
          by_cases h_prev : A (Fin.castSucc i') j = 0
          .
            omega
          .
            have hk_lt : (Fin.castSucc i' : ℕ) + (j : ℕ) < k := by omega
            have ih_prev := ih ((Fin.castSucc i' : ℕ) + (j : ℕ)) hk_lt (Fin.castSucc i') j h_prev rfl
            omega
      .
        let j' : Fin (m+1) := ⟨(j : ℕ) - 1, by omega⟩
        have hj_succ : j = Fin.succ j' := by exact putnam_2025_b4_3 m j hj j' rfl
        have h_cast : (Fin.castSucc j' : ℕ) = (j : ℕ) - 1 := rfl
        have hhc := hc i j'
        have H_A_le : A i j ≤ A i (Fin.castSucc j') + 1 := by
          rw [hj_succ]
          rcases hhc with h_eq | h_eq
          .
            rw [h_eq]; omega
          .
            rw [h_eq]
        by_cases h_prev : A i (Fin.castSucc j') = 0
        .
          omega
        .
          have hk_lt : (i : ℕ) + (Fin.castSucc j' : ℕ) < k := by omega
          have ih_prev := ih ((i : ℕ) + (Fin.castSucc j' : ℕ)) hk_lt i (Fin.castSucc j') h_prev rfl
          omega
  have H_generic : ∀ (v : Fin (m+2) → ℕ),
    (v ⟨0, by omega⟩ ≤ 1) →
    (∀ x : Fin (m+1), v (Fin.succ x) ≤ v (Fin.castSucc x) + 1) →
    ∑ i : Fin (m+2), v i ≤ ∑ i : Fin (m+2), if v i ≠ 0 then (m + 2 - (i:ℕ)) else 0 := by
    intro v hv0 hv_step
    let f : ℕ → ℕ := fun x => if h : x < m + 2 then v ⟨x, h⟩ else 0
    have hf_eval : ∀ (x : ℕ) (hx : x < m + 2), f x = v ⟨x, hx⟩ := by
      intro x hx; exact dif_pos hx
    have h_0 : f 0 ≤ 1 := by
      have h_lt : 0 < m + 2 := by omega
      rw [hf_eval 0 h_lt]
      exact hv0
    have h_step : ∀ x < m + 1, f (x + 1) ≤ f x + 1 := by
      intro x hx
      have h1 : x + 1 < m + 2 := by omega
      have h2 : x < m + 2 := by omega
      rw [hf_eval (x + 1) h1, hf_eval x h2]
      let x' : Fin (m+1) := ⟨x, hx⟩
      have h_succ : (⟨x + 1, h1⟩ : Fin (m+2)) = Fin.succ x' := Fin.ext rfl
      have h_cast : (⟨x, h2⟩ : Fin (m+2)) = Fin.castSucc x' := Fin.ext rfl
      rw [h_succ, h_cast]
      exact hv_step x'
    have Hm : m + 1 + 1 = m + 2 := by omega
    have h_bound := sum_bound (m + 1) f h_0 h_step
    rw [Hm] at h_bound
    have eq_range : ∑ x ∈ Finset.range (m + 2), f x = ∑ i : Fin (m + 2), v i := by
      exact putnam_2025_b4_4 m v f rfl hf_eval
    have eq_RHS : ∑ x ∈ Finset.range (m + 2), (if f x ≠ 0 then (m + 2 - x) else 0) =
      ∑ i : Fin (m + 2), if v i ≠ 0 then (m + 2 - (i:ℕ)) else 0 := by
        exact putnam_2025_b4_5 m v f rfl hf_eval
    rw [eq_range, eq_RHS] at h_bound
    exact h_bound
  have H_col : ∀ j : Fin (m + 2), ∑ i : Fin (m + 2), A i j ≤ ∑ i : Fin (m + 2), if A i j ≠ 0 then (m + 2 - (i:ℕ)) else 0 := by
    intro j
    apply H_generic (fun i => A i j)
    .
      rcases Nat.eq_zero_or_pos (A ⟨0, by omega⟩ j) with e0 | epos
      .
        omega
      .
        have hz : A ⟨0, by omega⟩ j ≠ 0 := by omega
        have H1_0 := H1 ⟨0, by omega⟩ j hz
        have : (j:ℕ) < m + 2 := j.isLt
        exact putnam_2025_b4_6 m A H1 j epos hz (H1 (0 : Fin (m + (2 : ℕ))) j hz) this
    .
      intro x
      have hhb := hb x j
      rcases hhb with h_eq | h_eq
      .
        rw [h_eq]; omega
      .
        rw [h_eq]
  have H_row : ∀ i : Fin (m + 2), ∑ j : Fin (m + 2), A i j ≤ ∑ j : Fin (m + 2), if A i j ≠ 0 then (m + 2 - (j:ℕ)) else 0 := by
    intro i
    apply H_generic (fun j => A i j)
    .
      rcases Nat.eq_zero_or_pos (A i ⟨0, by omega⟩) with e0 | epos
      .
        omega
      .
        have hz : A i ⟨0, by omega⟩ ≠ 0 := by omega
        have H1_0 := H1 i ⟨0, by omega⟩ hz
        have : (i:ℕ) < m + 2 := i.isLt
        exact putnam_2025_b4_7 m A i (H1 i (0 : Fin (m + (2 : ℕ))) hz)
    .
      intro x
      have hhc := hc i x
      rcases hhc with h_eq | h_eq
      .
        rw [h_eq]; omega
      .
        rw [h_eq]
  let P := (Finset.univ : Finset (Fin (m+2) × Fin (m+2))).filter (fun p => A p.1 p.2 ≠ 0)
  have h_N_eq_card : P.card = N := by rw [hN]
  have H_RHS_col : ∑ j : Fin (m + 2), ∑ i : Fin (m + 2), (if A i j ≠ 0 then (m + 2 - (i:ℕ)) else 0) = ∑ p ∈ P, (m + 2 - (p.1 : ℕ)) := by
    rw [Finset.sum_comm]
    have H_prod : ∑ i : Fin (m+2), ∑ j : Fin (m+2), (if A i j ≠ 0 then (m + 2 - (i:ℕ)) else 0) =
      ∑ p ∈ (Finset.univ : Finset (Fin (m+2) × Fin (m+2))), (if A p.1 p.2 ≠ 0 then (m + 2 - (p.1:ℕ)) else 0) := by
        exact putnam_2025_b4_8 m A
    rw [H_prod]
    have eq_filter : ∑ p ∈ P, (m + 2 - (p.1:ℕ)) = ∑ p ∈ (Finset.univ : Finset (Fin (m+2) × Fin (m+2))), (if A p.1 p.2 ≠ 0 then (m + 2 - (p.1:ℕ)) else 0) := by
      exact
        sum_filter (fun (a : Fin (m + (2 : ℕ)) × Fin (m + (2 : ℕ))) ↦ A a.1 a.2 ≠ (0 : ℕ))
          fun (a : Fin (m + (2 : ℕ)) × Fin (m + (2 : ℕ))) ↦ m + (2 : ℕ) - ↑a.1
    rw [← eq_filter]
  have H_S_col_final : S + ∑ p ∈ P, (p.1 : ℕ) ≤ (m + 2) * N := by
    exact putnam_2025_b4_10 m A S hS N P h_N_eq_card H_col H_RHS_col
  have H_RHS_row : ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), (if A i j ≠ 0 then (m + 2 - (j:ℕ)) else 0) = ∑ p ∈ P, (m + 2 - (p.2 : ℕ)) := by
    have H_prod : ∑ i : Fin (m+2), ∑ j : Fin (m+2), (if A i j ≠ 0 then (m + 2 - (j:ℕ)) else 0) =
      ∑ p ∈ (Finset.univ : Finset (Fin (m+2) × Fin (m+2))), (if A p.1 p.2 ≠ 0 then (m + 2 - (p.2:ℕ)) else 0) := by
        exact putnam_2025_b4_11 m A
    rw [H_prod]
    have eq_filter : ∑ p ∈ P, (m + 2 - (p.2:ℕ)) = ∑ p ∈ (Finset.univ : Finset (Fin (m+2) × Fin (m+2))), (if A p.1 p.2 ≠ 0 then (m + 2 - (p.2:ℕ)) else 0) := by
      exact
        sum_filter (fun (a : Fin (m + (2 : ℕ)) × Fin (m + (2 : ℕ))) ↦ A a.1 a.2 ≠ (0 : ℕ))
          fun (a : Fin (m + (2 : ℕ)) × Fin (m + (2 : ℕ))) ↦ m + (2 : ℕ) - ↑a.2
    rw [← eq_filter]
  have H_S_row_final : S + ∑ p ∈ P, (p.2 : ℕ) ≤ (m + 2) * N := by
    exact putnam_2025_b4_13 m A S N P hS h_N_eq_card H_row H_RHS_row
  have H_diag : S + m * N ≤ ∑ p ∈ P, (p.1 : ℕ) + ∑ p ∈ P, (p.2 : ℕ) := by
    exact putnam_2025_b4_14 m A S hS N H1 P rfl h_N_eq_card
  have h1 := H_S_col_final
  have h2 := H_S_row_final
  have h3 := H_diag
  exact putnam_2025_b4_15 m S N P H_S_col_final H_S_row_final H_diag

#print axioms putnam_2025_b4
