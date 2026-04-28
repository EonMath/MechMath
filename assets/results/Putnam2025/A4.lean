import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 0
set_option pp.showLetValues true

lemma putnam_2025_a4_8
  (A : Fin (2025 : ℕ) → Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℝ)
  (eq_yz0 :
    A (0 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ)) *
        A (1 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) =
      A (1 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ)) *
        A (0 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)))
  (eq_y0 :
    A (1 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ)) *
        (A (0 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) -
          A (0 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ))) =
      A (0 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ)) *
        (A (1 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) -
          A (1 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ))))
  (eq_z0 :
    A (1 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) *
        (A (0 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) -
          A (0 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ))) =
      A (0 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) *
        (A (1 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) -
          A (1 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ))))
  (eq_yz2 :
    A (1 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ)) *
        A (2 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) =
      A (2 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ)) *
        A (1 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)))
  (eq_y2 :
    A (1 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ)) *
        (A (2 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) -
          A (2 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ))) =
      A (2 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ)) *
        (A (1 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) -
          A (1 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ))))
  (eq_z2 :
    A (1 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) *
        (A (2 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) -
          A (2 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ))) =
      A (2 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) *
        (A (1 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) -
          A (1 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ))))
  (h_not_sc :
    A (1 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ)) ≠ (0 : ℝ) ∨
      A (1 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) ≠ (0 : ℝ) ∨
        A (1 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) -
            A (1 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ)) ≠
          (0 : ℝ)) :
  A (0 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ)) *
        A (2 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) =
      A (2 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ)) *
        A (0 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) ∧
    A (0 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ)) *
          (A (2 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) -
            A (2 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ))) =
        A (2 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ)) *
          (A (0 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) -
            A (0 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ))) ∧
      A (0 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) *
          (A (2 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) -
            A (2 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ))) =
        A (2 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) *
          (A (0 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) -
            A (0 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ))) := by
  let y0 := A (0 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ))
  let z0 := A (0 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ))
  let d0 := A (0 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) - A (0 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ))
  let y1 := A (1 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ))
  let z1 := A (1 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ))
  let d1 := A (1 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) - A (1 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ))
  let y2 := A (2 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ))
  let z2 := A (2 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ))
  let d2 := A (2 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) - A (2 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ))
  have H1 : y0 * z1 = y1 * z0 := eq_yz0
  have H2 : y1 * d0 = y0 * d1 := eq_y0
  have H3 : z1 * d0 = z0 * d1 := eq_z0
  have H4 : y1 * z2 = y2 * z1 := eq_yz2
  have H5 : y1 * d2 = y2 * d1 := eq_y2
  have H6 : z1 * d2 = z2 * d1 := eq_z2
  cases h_not_sc with
  | inl hy1 =>
    have eq1 : y1 * (y0 * z2) = y1 * (y2 * z0) := calc
      y1 * (y0 * z2) = y0 * (y1 * z2) := by ring
      _ = y0 * (y2 * z1) := by rw [H4]
      _ = y2 * (y0 * z1) := by ring
      _ = y2 * (y1 * z0) := by rw [H1]
      _ = y1 * (y2 * z0) := by ring
    have g1 : y0 * z2 = y2 * z0 := mul_left_cancel₀ hy1 eq1
    have eq2 : y1 * (y0 * d2) = y1 * (y2 * d0) := calc
      y1 * (y0 * d2) = y0 * (y1 * d2) := by ring
      _ = y0 * (y2 * d1) := by rw [H5]
      _ = y2 * (y0 * d1) := by ring
      _ = y2 * (y1 * d0) := by rw [← H2]
      _ = y1 * (y2 * d0) := by ring
    have g2 : y0 * d2 = y2 * d0 := mul_left_cancel₀ hy1 eq2
    have eq3 : y1 * (z0 * d2) = y1 * (z2 * d0) := calc
      y1 * (z0 * d2) = (y1 * z0) * d2 := by ring
      _ = (y0 * z1) * d2 := by rw [← H1]
      _ = y0 * (z1 * d2) := by ring
      _ = y0 * (z2 * d1) := by rw [H6]
      _ = z2 * (y0 * d1) := by ring
      _ = z2 * (y1 * d0) := by rw [← H2]
      _ = y1 * (z2 * d0) := by ring
    have g3 : z0 * d2 = z2 * d0 := mul_left_cancel₀ hy1 eq3
    exact ⟨g1, g2, g3⟩
  | inr h_rest =>
    cases h_rest with
    | inl hz1 =>
      have eq1 : z1 * (y0 * z2) = z1 * (y2 * z0) := calc
        z1 * (y0 * z2) = (y0 * z1) * z2 := by ring
        _ = (y1 * z0) * z2 := by rw [H1]
        _ = z0 * (y1 * z2) := by ring
        _ = z0 * (y2 * z1) := by rw [H4]
        _ = z1 * (y2 * z0) := by ring
      have g1 : y0 * z2 = y2 * z0 := mul_left_cancel₀ hz1 eq1
      have eq2 : z1 * (y0 * d2) = z1 * (y2 * d0) := calc
        z1 * (y0 * d2) = (y0 * z1) * d2 := by ring
        _ = (y1 * z0) * d2 := by rw [H1]
        _ = z0 * (y1 * d2) := by ring
        _ = z0 * (y2 * d1) := by rw [H5]
        _ = y2 * (z0 * d1) := by ring
        _ = y2 * (z1 * d0) := by rw [← H3]
        _ = z1 * (y2 * d0) := by ring
      have g2 : y0 * d2 = y2 * d0 := mul_left_cancel₀ hz1 eq2
      have eq3 : z1 * (z0 * d2) = z1 * (z2 * d0) := calc
        z1 * (z0 * d2) = z0 * (z1 * d2) := by ring
        _ = z0 * (z2 * d1) := by rw [H6]
        _ = z2 * (z0 * d1) := by ring
        _ = z2 * (z1 * d0) := by rw [← H3]
        _ = z1 * (z2 * d0) := by ring
      have g3 : z0 * d2 = z2 * d0 := mul_left_cancel₀ hz1 eq3
      exact ⟨g1, g2, g3⟩
    | inr hd1 =>
      have eq1 : d1 * (y0 * z2) = d1 * (y2 * z0) := calc
        d1 * (y0 * z2) = (y0 * d1) * z2 := by ring
        _ = (y1 * d0) * z2 := by rw [← H2]
        _ = d0 * (y1 * z2) := by ring
        _ = d0 * (y2 * z1) := by rw [H4]
        _ = y2 * (z1 * d0) := by ring
        _ = y2 * (z0 * d1) := by rw [H3]
        _ = d1 * (y2 * z0) := by ring
      have g1 : y0 * z2 = y2 * z0 := mul_left_cancel₀ hd1 eq1
      have eq2 : d1 * (y0 * d2) = d1 * (y2 * d0) := calc
        d1 * (y0 * d2) = (y0 * d1) * d2 := by ring
        _ = (y1 * d0) * d2 := by rw [← H2]
        _ = d0 * (y1 * d2) := by ring
        _ = d0 * (y2 * d1) := by rw [H5]
        _ = d1 * (y2 * d0) := by ring
      have g2 : y0 * d2 = y2 * d0 := mul_left_cancel₀ hd1 eq2
      have eq3 : d1 * (z0 * d2) = d1 * (z2 * d0) := calc
        d1 * (z0 * d2) = (z0 * d1) * d2 := by ring
        _ = (z1 * d0) * d2 := by rw [← H3]
        _ = d0 * (z1 * d2) := by ring
        _ = d0 * (z2 * d1) := by rw [H6]
        _ = d1 * (z2 * d0) := by ring
      have g3 : z0 * d2 = z2 * d0 := mul_left_cancel₀ hd1 eq3
      exact ⟨g1, g2, g3⟩

lemma putnam_2025_a4_1
  (L R : Fin 2025 → ℝ)
  (h_L : L = fun (i : Fin 2025) => if (i : ℕ) = (0 : ℕ) then (2024 : ℝ) else ((i : ℕ) : ℝ) - (1 : ℝ))
  (h_R : R = fun (i : Fin 2025) => if (i : ℕ) = (2024 : ℕ) then (0 : ℝ) else ((i : ℕ) : ℝ) + (1 : ℝ))
  (dp : Fin 2025 → Fin 2025 → ℝ)
  (i j : Fin 2025)
  (hij : i ≤ j)
  (h_dp_zero : ∀ (x y : Fin 2025), dp x y = (0 : ℝ) ↔ ((y : ℕ) : ℝ) = L x ∨ ((y : ℕ) : ℝ) = R x)
  (h1 : (j : ℕ) - (i : ℕ) = (1 : ℕ))
  (hi : (i : ℕ) ≠ (2024 : ℕ))
  (hj : (j : ℕ) ≠ (0 : ℕ)) :
  dp i j = (0 : ℝ) := by
  have step2 : R i = if (i : ℕ) = (2024 : ℕ) then (0 : ℝ) else ((i : ℕ) : ℝ) + (1 : ℝ) :=
    congr_fun h_R i
  have step3 : (i : ℕ) ≠ (2024 : ℕ) :=
    hi
  have step4 : ¬((i : ℕ) = (2024 : ℕ)) :=
    step3
  have step5 : R i = ((i : ℕ) : ℝ) + (1 : ℝ) := by
    rw [step2, if_neg step4]
  have step6 : (j : ℕ) - (i : ℕ) = (1 : ℕ) :=
    h1
  have step7 : (j : ℕ) = (i : ℕ) + (1 : ℕ) := by
    omega
  have step8 : ((j : ℕ) : ℝ) = (((i : ℕ) + (1 : ℕ) : ℕ) : ℝ) :=
    congrArg (fun (n : ℕ) => (n : ℝ)) step7
  have step9 : ((j : ℕ) : ℝ) = ((i : ℕ) : ℝ) + ((1 : ℕ) : ℝ) := by
    rw [step8]
    push_cast
    rfl
  have step10 : ((j : ℕ) : ℝ) = ((i : ℕ) : ℝ) + (1 : ℝ) := by
    rw [step9]
    push_cast
    rfl
  have step11 : ((i : ℕ) : ℝ) + (1 : ℝ) = R i :=
    step5.symm
  have step12 : ((j : ℕ) : ℝ) = R i :=
    Eq.trans step10 step11
  have step13 : ((j : ℕ) : ℝ) = L i ∨ ((j : ℕ) : ℝ) = R i :=
    Or.inr step12
  have step14 : dp i j = (0 : ℝ) ↔ ((j : ℕ) : ℝ) = L i ∨ ((j : ℕ) : ℝ) = R i :=
    h_dp_zero i j
  have step15 : dp i j = (0 : ℝ) :=
    step14.mpr step13
  exact step15

lemma putnam_2025_a4_4
  (L : Fin (2025 : ℕ) → ℝ)
  (h_L : L = fun (m : Fin (2025 : ℕ)) => if (m : ℕ) = (0 : ℕ) then (2024 : ℝ) else ((m : ℕ) : ℝ) - (1 : ℝ))
  (R : Fin (2025 : ℕ) → ℝ)
  (h_R : R = fun (m : Fin (2025 : ℕ)) => if (m : ℕ) = (2024 : ℕ) then (0 : ℝ) else ((m : ℕ) : ℝ) + (1 : ℝ))
  (i j : Fin (2025 : ℕ))
  (hij : i ≤ j)
  (dp : Fin (2025 : ℕ) → Fin (2025 : ℕ) → ℝ)
  (h_dp_eq : ∀ (x y : Fin (2025 : ℕ)), dp x y = (((y : ℕ) : ℝ) - L x) * (((y : ℕ) : ℝ) - R x))
  (h_dp_zero : ∀ (x y : Fin (2025 : ℕ)), dp x y = (0 : ℝ) ↔ ((y : ℕ) : ℝ) = L x ∨ ((y : ℕ) : ℝ) = R x)
  (h2024 : (j : ℕ) - (i : ℕ) = (2024 : ℕ))
  (hi : (i : ℕ) = (0 : ℕ))
  (hj : (j : ℕ) = (2024 : ℕ)) :
  dp j i = (0 : ℝ) :=
by
  have h2 : dp j i = (0 : ℝ) ↔ ((i : ℕ) : ℝ) = L j ∨ ((i : ℕ) : ℝ) = R j :=
    h_dp_zero j i
  have h3 : ((i : ℕ) : ℝ) = ((0 : ℕ) : ℝ) := by
    rw [hi]
  have h4 : ((i : ℕ) : ℝ) = (0 : ℝ) := by
    calc ((i : ℕ) : ℝ) = ((0 : ℕ) : ℝ) := h3
      _ = (0 : ℝ) := Nat.cast_zero
  have h5 : R j = if (j : ℕ) = (2024 : ℕ) then (0 : ℝ) else ((j : ℕ) : ℝ) + (1 : ℝ) := by
    calc R j = (fun (m : Fin (2025 : ℕ)) => if (m : ℕ) = (2024 : ℕ) then (0 : ℝ) else ((m : ℕ) : ℝ) + (1 : ℝ)) j := congr_fun h_R j
      _ = if (j : ℕ) = (2024 : ℕ) then (0 : ℝ) else ((j : ℕ) : ℝ) + (1 : ℝ) := rfl
  have h6 : R j = if (2024 : ℕ) = (2024 : ℕ) then (0 : ℝ) else ((2024 : ℕ) : ℝ) + (1 : ℝ) := by
    calc R j = if (j : ℕ) = (2024 : ℕ) then (0 : ℝ) else ((j : ℕ) : ℝ) + (1 : ℝ) := h5
      _ = if (2024 : ℕ) = (2024 : ℕ) then (0 : ℝ) else ((2024 : ℕ) : ℝ) + (1 : ℝ) := by rw [hj]
  have h7 : (2024 : ℕ) = (2024 : ℕ) :=
    rfl
  have h8 : R j = (0 : ℝ) := by
    calc R j = if (2024 : ℕ) = (2024 : ℕ) then (0 : ℝ) else ((2024 : ℕ) : ℝ) + (1 : ℝ) := h6
      _ = (0 : ℝ) := if_pos h7
  have h9 : (0 : ℝ) = R j :=
    h8.symm
  have h10 : ((i : ℕ) : ℝ) = R j :=
    Eq.trans h4 h9
  have h11 : ((i : ℕ) : ℝ) = L j ∨ ((i : ℕ) : ℝ) = R j :=
    Or.inr h10
  exact h2.mpr h11

lemma putnam_2025_a4_3
  (L R : Fin (2025 : ℕ) → ℝ)
  (h_L : L = fun (x : Fin (2025 : ℕ)) => if (x : ℕ) = (0 : ℕ) then (2024 : ℝ) else ((x : ℕ) : ℝ) - (1 : ℝ))
  (dp : Fin (2025 : ℕ) → Fin (2025 : ℕ) → ℝ)
  (i j : Fin (2025 : ℕ))
  (h_dp_zero : ∀ (x y : Fin (2025 : ℕ)), dp x y = (0 : ℝ) ↔ ((y : ℕ) : ℝ) = L x ∨ ((y : ℕ) : ℝ) = R x)
  (hi : (i : ℕ) = (0 : ℕ))
  (hj : (j : ℕ) = (2024 : ℕ)) :
  dp i j = (0 : ℝ) :=
by
  have step2 : L i = if (i : ℕ) = (0 : ℕ) then (2024 : ℝ) else ((i : ℕ) : ℝ) - (1 : ℝ) := by
    rw [h_L]
  have step3 : (i : ℕ) = (0 : ℕ) :=
    hi
  have step4 : ((i : ℕ) = (0 : ℕ)) = True :=
    eq_true step3
  have step5 : L i = (2024 : ℝ) := by
    rw [step2]
    exact if_pos step3
  have step6 : (j : ℕ) = (2024 : ℕ) :=
    hj
  have step7 : ((j : ℕ) : ℝ) = ((2024 : ℕ) : ℝ) := by
    rw [step6]
  have step8 : ((2024 : ℕ) : ℝ) = (2024 : ℝ) := by
    norm_num
  have step9 : ((j : ℕ) : ℝ) = (2024 : ℝ) := by
    exact Eq.trans step7 step8
  have step10 : (2024 : ℝ) = L i :=
    step5.symm
  have step11 : ((j : ℕ) : ℝ) = L i := by
    exact Eq.trans step9 step10
  have step12 : ((j : ℕ) : ℝ) = L i ∨ ((j : ℕ) : ℝ) = R i :=
    Or.inl step11
  have step13 : dp i j = (0 : ℝ) ↔ ((j : ℕ) : ℝ) = L i ∨ ((j : ℕ) : ℝ) = R i :=
    h_dp_zero i j
  have step14 : (((j : ℕ) : ℝ) = L i ∨ ((j : ℕ) : ℝ) = R i) → dp i j = (0 : ℝ) :=
    step13.mpr
  have step15 : dp i j = (0 : ℝ) :=
    step14 step12
  exact step15

lemma putnam_2025_a4_7 (A : Fin (2025 : ℕ) → Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℝ)
  (h_scalar : ∀ (c : ℝ), A (1 : Fin (2025 : ℕ)) ≠ c • (1 : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℝ)) :
  A (1 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ)) ≠ (0 : ℝ) ∨
    A (1 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) ≠ (0 : ℝ) ∨
      A (1 : Fin (2025 : ℕ)) (0 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) -
          A (1 : Fin (2025 : ℕ)) (1 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ)) ≠
        (0 : ℝ) :=
by
  by_contra h
  have step2 : ¬(A 1 0 1 ≠ 0) ∧ ¬(A 1 1 0 ≠ 0 ∨ A 1 0 0 - A 1 1 1 ≠ 0) :=
    And.intro (fun h1 => h (Or.inl h1)) (fun h2 => h (Or.inr h2))
  have step3 : ¬(A 1 0 1 ≠ 0) := step2.1
  have step4 : A 1 0 1 = 0 := by
    by_contra hc
    exact step3 hc
  have step5 : ¬(A 1 1 0 ≠ 0 ∨ A 1 0 0 - A 1 1 1 ≠ 0) := step2.2
  have step6 : ¬(A 1 1 0 ≠ 0) ∧ ¬(A 1 0 0 - A 1 1 1 ≠ 0) :=
    And.intro (fun h1 => step5 (Or.inl h1)) (fun h2 => step5 (Or.inr h2))
  have step7 : ¬(A 1 1 0 ≠ 0) := step6.1
  have step8 : A 1 1 0 = 0 := by
    by_contra hc
    exact step7 hc
  have step9 : ¬(A 1 0 0 - A 1 1 1 ≠ 0) := step6.2
  have step10 : A 1 0 0 - A 1 1 1 = 0 := by
    by_contra hc
    exact step9 hc
  have step11 : A 1 0 0 + -(A 1 1 1) = 0 := by
    have h_sub : A 1 0 0 - A 1 1 1 = A 1 0 0 + -(A 1 1 1) := sub_eq_add_neg (A 1 0 0) (A 1 1 1)
    rw [← h_sub]
    exact step10
  have step12 : (A 1 0 0 + -(A 1 1 1)) + A 1 1 1 = 0 + A 1 1 1 := by
    rw [step11]
  have step13 : A 1 0 0 + (-(A 1 1 1) + A 1 1 1) = 0 + A 1 1 1 := by
    have h_assoc : (A 1 0 0 + -(A 1 1 1)) + A 1 1 1 = A 1 0 0 + (-(A 1 1 1) + A 1 1 1) :=
      add_assoc (A 1 0 0) (-(A 1 1 1)) (A 1 1 1)
    rw [← h_assoc]
    exact step12
  have step14 : A 1 0 0 + 0 = 0 + A 1 1 1 := by
    have h_inv : -(A 1 1 1) + A 1 1 1 = 0 := neg_add_cancel (A 1 1 1)
    rw [h_inv] at step13
    exact step13
  have step15 : A 1 0 0 = 0 + A 1 1 1 := by
    have h_id : A 1 0 0 + 0 = A 1 0 0 := add_zero (A 1 0 0)
    rw [h_id] at step14
    exact step14
  have step16 : A 1 0 0 = A 1 1 1 := by
    have h_id2 : 0 + A 1 1 1 = A 1 1 1 := zero_add (A 1 1 1)
    rw [h_id2] at step15
    exact step15
  let k : ℝ := A 1 0 0
  have step17 : k = A 1 0 0 := rfl
  have step18_1 : k = A 1 1 1 := step17.trans step16
  have step18 : A 1 1 1 = k := step18_1.symm
  let I : Matrix (Fin 2) (Fin 2) ℝ := 1
  have step19_00 : I 0 0 = 1 := rfl
  have step19_01 : I 0 1 = 0 := rfl
  have step19_10 : I 1 0 = 0 := rfl
  have step19_11 : I 1 1 = 1 := rfl
  let P : Matrix (Fin 2) (Fin 2) ℝ := k • I
  have step20 : ∀ i j : Fin 2, P i j = k * I i j := by
    intro i j
    rfl
  have step21 : P 0 0 = k * I 0 0 := step20 0 0
  have step22 : P 0 0 = k * 1 := by
    rw [step19_00] at step21
    exact step21
  have step23 : P 0 0 = k := by
    have h_mul_one : k * 1 = k := mul_one k
    rw [h_mul_one] at step22
    exact step22
  have step24 : P 0 1 = k * I 0 1 := step20 0 1
  have step25 : P 0 1 = k * 0 := by
    rw [step19_01] at step24
    exact step24
  have step26 : P 0 1 = 0 := by
    have h_mul_zero : k * 0 = 0 := mul_zero k
    rw [h_mul_zero] at step25
    exact step25
  have step27 : P 1 0 = k * I 1 0 := step20 1 0
  have step28 : P 1 0 = k * 0 := by
    rw [step19_10] at step27
    exact step27
  have step29 : P 1 0 = 0 := by
    have h_mul_zero : k * 0 = 0 := mul_zero k
    rw [h_mul_zero] at step28
    exact step28
  have step30 : P 1 1 = k * I 1 1 := step20 1 1
  have step31 : P 1 1 = k * 1 := by
    rw [step19_11] at step30
    exact step30
  have step32 : P 1 1 = k := by
    have h_mul_one : k * 1 = k := mul_one k
    rw [h_mul_one] at step31
    exact step31
  have step33a : k = P 0 0 := step23.symm
  have step33b : A 1 0 0 = k := step17.symm
  have step33 : A 1 0 0 = P 0 0 := step33b.trans step33a
  have step34a : 0 = P 0 1 := step26.symm
  have step34 : A 1 0 1 = P 0 1 := step4.trans step34a
  have step35a : 0 = P 1 0 := step29.symm
  have step35 : A 1 1 0 = P 1 0 := step8.trans step35a
  have step36a : k = P 1 1 := step32.symm
  have step36 : A 1 1 1 = P 1 1 := step18.trans step36a
  have step37 : ∀ (X Y : Matrix (Fin 2) (Fin 2) ℝ), (∀ i j : Fin 2, X i j = Y i j) → X = Y := by
    intro X Y h_ext
    ext i j
    exact h_ext i j
  have step38 : ∀ i j : Fin 2, A 1 i j = P i j := by
    intro i j
    fin_cases i
    .
      fin_cases j
      .
        exact step33
      .
        exact step34
    .
      fin_cases j
      .
        exact step35
      .
        exact step36
  have step39 : A 1 = P := step37 (A 1) P step38
  have step40 : A 1 = k • (1 : Matrix (Fin 2) (Fin 2) ℝ) := step39
  have step41 : A 1 ≠ k • (1 : Matrix (Fin 2) (Fin 2) ℝ) := h_scalar k
  have step42 : False := step41 step40
  exact step42

lemma putnam_2025_a4_6 (A : Fin (2025 : ℕ) → Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℝ) (c : ℝ)
  (hc : A (1 : Fin (2025 : ℕ)) = c • (1 : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℝ)) :
  A (1 : Fin (2025 : ℕ)) * A (3 : Fin (2025 : ℕ)) = A (3 : Fin (2025 : ℕ)) * A (1 : Fin (2025 : ℕ)) :=
by
  have step3 : A (1 : Fin (2025 : ℕ)) * A (3 : Fin (2025 : ℕ)) = (c • (1 : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℝ)) * A (3 : Fin (2025 : ℕ)) := by
    rw [hc]
  have step4 : (c • (1 : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℝ)) * A (3 : Fin (2025 : ℕ)) = c • ((1 : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℝ) * A (3 : Fin (2025 : ℕ))) := by
    rw [smul_mul_assoc]
  have step5_1 : (1 : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℝ) * A (3 : Fin (2025 : ℕ)) = A (3 : Fin (2025 : ℕ)) := by
    rw [one_mul]
  have step5_2 : c • ((1 : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℝ) * A (3 : Fin (2025 : ℕ))) = c • A (3 : Fin (2025 : ℕ)) := by
    rw [step5_1]
  have step5 : A (1 : Fin (2025 : ℕ)) * A (3 : Fin (2025 : ℕ)) = c • A (3 : Fin (2025 : ℕ)) := by
    rw [step3, step4, step5_2]
  have step7 : A (3 : Fin (2025 : ℕ)) * A (1 : Fin (2025 : ℕ)) = A (3 : Fin (2025 : ℕ)) * (c • (1 : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℝ)) := by
    rw [hc]
  have step8 : A (3 : Fin (2025 : ℕ)) * (c • (1 : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℝ)) = c • (A (3 : Fin (2025 : ℕ)) * (1 : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℝ)) := by
    rw [mul_smul_comm]
  have step9_1 : A (3 : Fin (2025 : ℕ)) * (1 : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℝ) = A (3 : Fin (2025 : ℕ)) := by
    rw [mul_one]
  have step9_2 : c • (A (3 : Fin (2025 : ℕ)) * (1 : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℝ)) = c • A (3 : Fin (2025 : ℕ)) := by
    rw [step9_1]
  have step9 : A (3 : Fin (2025 : ℕ)) * A (1 : Fin (2025 : ℕ)) = c • A (3 : Fin (2025 : ℕ)) := by
    rw [step7, step8, step9_2]
  have step10_LHS_eq : A (1 : Fin (2025 : ℕ)) * A (3 : Fin (2025 : ℕ)) = c • A (3 : Fin (2025 : ℕ)) := by
    exact step5
  have step10_RHS_eq : A (3 : Fin (2025 : ℕ)) * A (1 : Fin (2025 : ℕ)) = c • A (3 : Fin (2025 : ℕ)) := by
    exact step9
  rw [step10_LHS_eq, step10_RHS_eq]

lemma putnam_2025_a4_5
  (A : Fin (2025 : ℕ) → Matrix (Fin (1 : ℕ)) (Fin (1 : ℕ)) ℝ)
  (h_le : (0 : Fin (2025 : ℕ)) ≤ (2 : Fin (2025 : ℕ)))
  (hA : ∀ (i j : Fin (2025 : ℕ)), i ≤ j → (A i * A j = A j * A i ↔ (j : ℕ) - (i : ℕ) ∈ ({(0 : ℕ), (1 : ℕ), (2024 : ℕ)} : Set ℕ))) :
  (A (0 : Fin (2025 : ℕ)) * A (2 : Fin (2025 : ℕ))) ((fun (i : Fin (1 : ℕ)) => i) (0 : Fin (1 : ℕ))) ((fun (i : Fin (1 : ℕ)) => i) (0 : Fin (1 : ℕ))) =
    (A (2 : Fin (2025 : ℕ)) * A (0 : Fin (2025 : ℕ))) ((fun (i : Fin (1 : ℕ)) => i) (0 : Fin (1 : ℕ))) ((fun (i : Fin (1 : ℕ)) => i) (0 : Fin (1 : ℕ))) :=
by
  let X := A (0 : Fin (2025 : ℕ))
  let Y := A (2 : Fin (2025 : ℕ))
  let idx : Fin (1 : ℕ) := (fun (i : Fin (1 : ℕ)) => i) (0 : Fin (1 : ℕ))
  have h_idx : idx = (0 : Fin (1 : ℕ)) := rfl
  have h4 : (X * Y) idx idx = ∑ k : Fin (1 : ℕ), X idx k * Y k idx := rfl
  have h5 : (∑ k : Fin (1 : ℕ), X idx k * Y k idx) = X idx (0 : Fin (1 : ℕ)) * Y (0 : Fin (1 : ℕ)) idx := by simp
  have h6 : X idx (0 : Fin (1 : ℕ)) * Y (0 : Fin (1 : ℕ)) idx = X (0 : Fin (1 : ℕ)) (0 : Fin (1 : ℕ)) * Y (0 : Fin (1 : ℕ)) (0 : Fin (1 : ℕ)) := by rw [h_idx]
  have h7 : (X * Y) idx idx = X (0 : Fin (1 : ℕ)) (0 : Fin (1 : ℕ)) * Y (0 : Fin (1 : ℕ)) (0 : Fin (1 : ℕ)) := by rw [h4, h5, h6]
  have h8 : (Y * X) idx idx = ∑ k : Fin (1 : ℕ), Y idx k * X k idx := rfl
  have h9 : (∑ k : Fin (1 : ℕ), Y idx k * X k idx) = Y idx (0 : Fin (1 : ℕ)) * X (0 : Fin (1 : ℕ)) idx := by simp
  have h10 : Y idx (0 : Fin (1 : ℕ)) * X (0 : Fin (1 : ℕ)) idx = Y (0 : Fin (1 : ℕ)) (0 : Fin (1 : ℕ)) * X (0 : Fin (1 : ℕ)) (0 : Fin (1 : ℕ)) := by rw [h_idx]
  have h11 : (Y * X) idx idx = Y (0 : Fin (1 : ℕ)) (0 : Fin (1 : ℕ)) * X (0 : Fin (1 : ℕ)) (0 : Fin (1 : ℕ)) := by rw [h8, h9, h10]
  have h13 : X (0 : Fin (1 : ℕ)) (0 : Fin (1 : ℕ)) * Y (0 : Fin (1 : ℕ)) (0 : Fin (1 : ℕ)) =
             Y (0 : Fin (1 : ℕ)) (0 : Fin (1 : ℕ)) * X (0 : Fin (1 : ℕ)) (0 : Fin (1 : ℕ)) :=
    mul_comm (X (0 : Fin (1 : ℕ)) (0 : Fin (1 : ℕ))) (Y (0 : Fin (1 : ℕ)) (0 : Fin (1 : ℕ)))
  have h14 : (X * Y) idx idx = (Y * X) idx idx := by rw [h7, h11, h13]
  exact h14

lemma putnam_2025_a4_2 (i j : Fin (2025 : ℕ)) (hij : i ≤ j)
  (L : Fin (2025 : ℕ) → ℝ)
  (h_L : L = fun (k : Fin (2025 : ℕ)) => if (k : ℕ) = (0 : ℕ) then (2024 : ℝ) else ((k : ℕ) : ℝ) - (1 : ℝ))
  (R : Fin (2025 : ℕ) → ℝ)
  (h_R : R = fun (k : Fin (2025 : ℕ)) => if (k : ℕ) = (2024 : ℕ) then (0 : ℝ) else ((k : ℕ) : ℝ) + (1 : ℝ))
  (dp : Fin (2025 : ℕ) → Fin (2025 : ℕ) → ℝ)
  (h_dp_eq : ∀ (x y : Fin (2025 : ℕ)), dp x y = (((y : ℕ) : ℝ) - L x) * (((y : ℕ) : ℝ) - R x))
  (h_dp_zero : ∀ (x y : Fin (2025 : ℕ)), dp x y = (0 : ℝ) ↔ ((y : ℕ) : ℝ) = L x ∨ ((y : ℕ) : ℝ) = R x)
  (h1 : (j : ℕ) - (i : ℕ) = (1 : ℕ))
  (hi : (i : ℕ) ≠ (2024 : ℕ))
  (hj : (j : ℕ) ≠ (0 : ℕ)) :
  dp j i = (0 : ℝ) :=
by
  have hj0 : (j : ℕ) ≠ (0 : ℕ) := hj
  have h_Lj_eq : L j = if (j : ℕ) = (0 : ℕ) then (2024 : ℝ) else ((j : ℕ) : ℝ) - (1 : ℝ) := by
    rw [h_L]
  have h_Lj_else : L j = ((j : ℕ) : ℝ) - (1 : ℝ) := by
    rw [h_Lj_eq, if_neg hj0]
  have hj_sub_i : (j : ℕ) - (i : ℕ) = (1 : ℕ) := h1
  have hj_eq_i_add_1 : (j : ℕ) = (i : ℕ) + (1 : ℕ) := by omega
  have h_cast : ((j : ℕ) : ℝ) = (((i : ℕ) + (1 : ℕ) : ℕ) : ℝ) := by
    rw [hj_eq_i_add_1]
  have h_cast_add : ((j : ℕ) : ℝ) = ((i : ℕ) : ℝ) + ((1 : ℕ) : ℝ) := by
    rw [h_cast, Nat.cast_add]
  have h_cast_one : ((j : ℕ) : ℝ) = ((i : ℕ) : ℝ) + (1 : ℝ) := by
    rw [h_cast_add, Nat.cast_one]
  have h_cast_sub : ((j : ℕ) : ℝ) - (1 : ℝ) = ((i : ℕ) : ℝ) := by
    calc
      ((j : ℕ) : ℝ) - (1 : ℝ) = ((i : ℕ) : ℝ) + (1 : ℝ) - (1 : ℝ) := by rw [h_cast_one]
      _ = ((i : ℕ) : ℝ) := by ring
  have h_Lj_eq_i : L j = ((i : ℕ) : ℝ) := by
    calc
      L j = ((j : ℕ) : ℝ) - (1 : ℝ) := h_Lj_else
      _ = ((i : ℕ) : ℝ) := h_cast_sub
  have h_i_eq_Lj : ((i : ℕ) : ℝ) = L j := h_Lj_eq_i.symm
  have h_dp_ji : dp j i = (((i : ℕ) : ℝ) - L j) * (((i : ℕ) : ℝ) - R j) := h_dp_eq j i
  have h_dp_ji_subst : dp j i = (L j - L j) * (((i : ℕ) : ℝ) - R j) := by
    calc
      dp j i = (((i : ℕ) : ℝ) - L j) * (((i : ℕ) : ℝ) - R j) := h_dp_ji
      _ = (L j - L j) * (((i : ℕ) : ℝ) - R j) := by
        have h_replace : ((i : ℕ) : ℝ) - L j = L j - L j := by rw [h_i_eq_Lj]
        rw [h_replace]
  have h_dp_ji_zero : dp j i = (0 : ℝ) * (((i : ℕ) : ℝ) - R j) := by
    calc
      dp j i = (L j - L j) * (((i : ℕ) : ℝ) - R j) := h_dp_ji_subst
      _ = (0 : ℝ) * (((i : ℕ) : ℝ) - R j) := by rw [sub_self (L j)]
  have h_dp_ji_final : dp j i = (0 : ℝ) := by
    calc
      dp j i = (0 : ℝ) * (((i : ℕ) : ℝ) - R j) := h_dp_ji_zero
      _ = (0 : ℝ) := by ring
  exact h_dp_ji_final

lemma putnam_2025_a4_0 (i j : Fin 2025) (hij : i ≤ j) (hj : ((j : ℕ) : ℝ) = ((i : ℕ) : ℝ) + (1 : ℝ)) :
  (j : ℕ) - (i : ℕ) = (1 : ℕ) := by
  have h : (j : ℕ) = (i : ℕ) + 1 := by exact_mod_cast hj
  omega

theorem putnam_2025_a4 :
  IsLeast {k : ℕ | ∃ A : Fin 2025 → Matrix (Fin k) (Fin k) ℝ,
    ∀ i j : Fin 2025, i ≤ j →
      (A i * A j = A j * A i ↔ j.val - i.val ∈ ({0, 1, 2024} : Set ℕ))} 3 := by
  constructor
  ·
    dsimp only [Set.mem_setOf_eq]
    let L : Fin 2025 → ℝ := fun i => if i.val = 0 then 2024 else (i.val : ℝ) - 1
    let R : Fin 2025 → ℝ := fun i => if i.val = 2024 then 0 else (i.val : ℝ) + 1
    let u : Fin 2025 → Fin 3 → ℝ := fun m i =>
      if i = 0 then 1 else if i = 1 then (m.val : ℝ) else (m.val : ℝ)^2
    let w : Fin 2025 → Fin 3 → ℝ := fun m i =>
      if i = 0 then L m * R m else if i = 1 then -(L m + R m) else 1
    let A : Fin 2025 → Matrix (Fin 3) (Fin 3) ℝ := fun m i j => u m i * w m j
    use A
    intro i j hij
    have hu0 : ∀ m, u m 0 = 1 := fun m => rfl
    have hu1 : ∀ m, u m 1 = m.val := fun m => rfl
    have hu2 : ∀ m, u m 2 = (m.val : ℝ)^2 := fun m => rfl
    have hw0 : ∀ m, w m 0 = L m * R m := fun m => rfl
    have hw1 : ∀ m, w m 1 = -(L m + R m) := fun m => rfl
    have hw2 : ∀ m, w m 2 = 1 := fun m => rfl
    have h_sum : ∀ f : Fin 3 → ℝ, (∑ k, f k) = f 0 + f 1 + f 2 := by
      intro f
      simp [Fin.sum_univ_succ]
      ring
    let dp (m n : Fin 2025) : ℝ := w m 0 * u n 0 + w m 1 * u n 1 + w m 2 * u n 2
    have mul_eq : ∀ m n a b, (A m * A n) a b = u m a * w n b * dp m n := by
      intro m n a b
      simp only [Matrix.mul_apply, A]
      rw [h_sum]
      dsimp [dp]
      ring
    have h_dp_eq : ∀ x y : Fin 2025, dp x y = ((y.val : ℝ) - L x) * ((y.val : ℝ) - R x) := by
      intro x y
      calc dp x y = w x 0 * u y 0 + w x 1 * u y 1 + w x 2 * u y 2 := rfl
      _ = (L x * R x) * 1 + -(L x + R x) * (y.val : ℝ) + 1 * (y.val : ℝ)^2 := by rw [hu0, hu1, hu2, hw0, hw1, hw2]
      _ = ((y.val : ℝ) - L x) * ((y.val : ℝ) - R x) := by ring
    have h_eval : A i * A j = A j * A i ↔ dp i j = 0 ∧ dp j i = 0 ∨ i = j := by
      constructor
      .
        intro h
        have h02 : (A i * A j) 0 2 = (A j * A i) 0 2 := by rw [h]
        have h12 : (A i * A j) 1 2 = (A j * A i) 1 2 := by rw [h]
        have h02' : dp i j = dp j i := by
          calc dp i j = u i 0 * w j 2 * dp i j := by rw [hu0, hw2]; ring
          _ = (A i * A j) 0 2 := (mul_eq i j 0 2).symm
          _ = (A j * A i) 0 2 := h02
          _ = u j 0 * w i 2 * dp j i := mul_eq j i 0 2
          _ = dp j i := by rw [hu0, hw2]; ring
        have h12' : (i.val : ℝ) * dp i j = (j.val : ℝ) * dp j i := by
          calc (i.val : ℝ) * dp i j = u i 1 * w j 2 * dp i j := by rw [hu1, hw2]; ring
          _ = (A i * A j) 1 2 := (mul_eq i j 1 2).symm
          _ = (A j * A i) 1 2 := h12
          _ = u j 1 * w i 2 * dp j i := mul_eq j i 1 2
          _ = (j.val : ℝ) * dp j i := by rw [hu1, hw2]; ring
        have h_sub : ((i.val : ℝ) - (j.val : ℝ)) * dp i j = 0 := by
          calc ((i.val : ℝ) - (j.val : ℝ)) * dp i j = (i.val : ℝ) * dp i j - (j.val : ℝ) * dp i j := by ring
          _ = (j.val : ℝ) * dp j i - (j.val : ℝ) * dp i j := by rw [h12']
          _ = (j.val : ℝ) * dp i j - (j.val : ℝ) * dp i j := by rw [h02']
          _ = 0 := by ring
        cases mul_eq_zero.mp h_sub with
        | inl hd =>
          right; apply Fin.ext; exact_mod_cast eq_of_sub_eq_zero hd
        | inr hd =>
          left; exact ⟨hd, by rw [←h02', hd]⟩
      .
        rintro (⟨h_dpi, h_dpj⟩ | hij)
        .
          ext a b
          calc (A i * A j) a b = u i a * w j b * dp i j := mul_eq i j a b
          _ = 0 := by rw [h_dpi, mul_zero]
          _ = u j a * w i b * dp j i := by rw [h_dpj, mul_zero]
          _ = (A j * A i) a b := (mul_eq j i a b).symm
        .
          rw [hij]
    have h_dp_zero : ∀ x y, dp x y = 0 ↔ (y.val : ℝ) = L x ∨ (y.val : ℝ) = R x := by
      intro x y
      rw [h_dp_eq, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    rw [h_eval]
    constructor
    .
      rintro (⟨h_dpi, _⟩ | hij_eq)
      .
        rw [h_dp_zero] at h_dpi
        rcases h_dpi with hL | hR
        .
          by_cases hi : i.val = 0
          .
            have eq : L i = 2024 := if_pos hi
            rw [eq] at hL
            have hj : j.val = 2024 := by exact_mod_cast hL
            have eq1 : j.val - i.val = 2024 := by omega
            rw [eq1]; right; right; rfl
          .
            have eq : L i = (i.val : ℝ) - 1 := if_neg hi
            rw [eq] at hL
            have hij_real : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hij
            exfalso; linarith [hL, hij_real]
        .
          by_cases hi : i.val = 2024
          .
            have eq : R i = 0 := if_pos hi
            rw [eq] at hR
            have hj : j.val = 0 := by exact_mod_cast hR
            exfalso; omega
          .
            have eq : R i = (i.val : ℝ) + 1 := if_neg hi
            rw [eq] at hR
            have hj : (j.val : ℝ) = (i.val : ℝ) + 1 := hR
            have : j.val - i.val = 1 := by exact putnam_2025_a4_0 i j hij hR
            right; left; exact this
      .
        have : j.val - i.val = 0 := by rw [hij_eq]; exact Nat.sub_self _
        left; exact this
    .
      intro h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h0 | h1 | h2024
      .
        right; ext; omega
      .
        left
        have hi : i.val ≠ 2024 := by omega
        have hj : j.val ≠ 0 := by omega
        constructor
        .
          exact
            putnam_2025_a4_1
              (fun (i : Fin (2025 : ℕ)) ↦ if ↑i = (0 : ℕ) then (2024 : ℝ) else ↑↑i - (1 : ℝ))
              (fun (i : Fin (2025 : ℕ)) ↦ if ↑i = (2024 : ℕ) then (0 : ℝ) else ↑↑i + (1 : ℝ)) rfl
              rfl dp i j hij h_dp_zero h1 hi hj
        .
          exact
            putnam_2025_a4_2 i j hij
              (fun (k : Fin (2025 : ℕ)) ↦ if ↑k = (0 : ℕ) then (2024 : ℝ) else ↑↑k - (1 : ℝ)) rfl
              (fun (k : Fin (2025 : ℕ)) ↦ if ↑k = (2024 : ℕ) then (0 : ℝ) else ↑↑k + (1 : ℝ)) rfl dp
              h_dp_eq h_dp_zero h1 hi hj
      .
        left
        have hi : i.val = 0 := by omega
        have hj : j.val = 2024 := by omega
        constructor
        .
          exact
            putnam_2025_a4_3
              (fun (x : Fin (2025 : ℕ)) ↦ if ↑x = (0 : ℕ) then (2024 : ℝ) else ↑↑x - (1 : ℝ)) R rfl
              dp i j h_dp_zero hi hj
        .
          exact
            putnam_2025_a4_4
              (fun (m : Fin (2025 : ℕ)) ↦ if ↑m = (0 : ℕ) then (2024 : ℝ) else ↑↑m - (1 : ℝ)) rfl
              (fun (m : Fin (2025 : ℕ)) ↦ if ↑m = (2024 : ℕ) then (0 : ℝ) else ↑↑m + (1 : ℝ)) rfl i
              j hij dp h_dp_eq h_dp_zero h2024 hi hj
  ·
    intro k hk
    dsimp only [Set.mem_setOf_eq] at hk
    rcases hk with ⟨A, hA⟩
    have h_le : (0 : Fin 2025) ≤ (2 : Fin 2025) := by decide
    have h_k_ge_2 : k ≥ 2 := by
      by_contra h_lt
      push_neg at h_lt
      have h_comm : A 0 * A 2 = A 2 * A 0 := by
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        .
          apply Subsingleton.elim
        .
          ext a b
          fin_cases a; fin_cases b
          exact putnam_2025_a4_5 A h_le hA
      have h_iff := hA 0 2 h_le
      rw [h_comm] at h_iff
      have h_in := h_iff.mp rfl
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h_in
      omega
    have step4 : k ≠ 2 := by
      intro hk2
      subst hk2
      have expand_mul : ∀ (M N : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2),
          (M * N) i j = M i 0 * N 0 j + M i 1 * N 1 j := by
        intro M N i j
        simp [Matrix.mul_apply, Fin.sum_univ_succ]
      by_cases h_scalar : ∃ c : ℝ, A 1 = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      .
        rcases h_scalar with ⟨c, hc⟩
        have h_le3 : (1 : Fin 2025) ≤ (3 : Fin 2025) := by decide
        have h_comm : A 1 * A 3 = A 3 * A 1 := by exact putnam_2025_a4_6 A c hc
        have h_iff := hA 1 3 h_le3
        rw [h_comm] at h_iff
        have h_in := h_iff.mp rfl
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h_in
        omega
      .
        push_neg at h_scalar
        have h01 : A 0 * A 1 = A 1 * A 0 := (hA 0 1 (by decide)).mpr (by simp)
        have h12 : A 1 * A 2 = A 2 * A 1 := (hA 1 2 (by decide)).mpr (by simp)
        have hc01 (i j) : (A 0 * A 1) i j = (A 1 * A 0) i j := by rw [h01]
        have hc12 (i j) : (A 1 * A 2) i j = (A 2 * A 1) i j := by rw [h12]
        have comm_01_00 : A 0 0 0 * A 1 0 0 + A 0 0 1 * A 1 1 0 = A 1 0 0 * A 0 0 0 + A 1 0 1 * A 0 1 0 := by
          rw [←expand_mul, hc01 0 0, expand_mul]
        have eq_yz0 : A 0 0 1 * A 1 1 0 = A 1 0 1 * A 0 1 0 := by linarith [comm_01_00]
        have comm_01_01 : A 0 0 0 * A 1 0 1 + A 0 0 1 * A 1 1 1 = A 1 0 0 * A 0 0 1 + A 1 0 1 * A 0 1 1 := by
          rw [←expand_mul, hc01 0 1, expand_mul]
        have eq_y0 : A 1 0 1 * (A 0 0 0 - A 0 1 1) = A 0 0 1 * (A 1 0 0 - A 1 1 1) := by
          calc A 1 0 1 * (A 0 0 0 - A 0 1 1) = A 1 0 1 * A 0 0 0 - A 1 0 1 * A 0 1 1 := by ring
          _ = A 0 0 0 * A 1 0 1 + A 0 0 1 * A 1 1 1 - A 0 0 1 * A 1 1 1 - A 1 0 1 * A 0 1 1 := by ring
          _ = A 1 0 0 * A 0 0 1 + A 1 0 1 * A 0 1 1 - A 0 0 1 * A 1 1 1 - A 1 0 1 * A 0 1 1 := by rw [comm_01_01]
          _ = A 0 0 1 * (A 1 0 0 - A 1 1 1) := by ring
        have comm_01_10 : A 0 1 0 * A 1 0 0 + A 0 1 1 * A 1 1 0 = A 1 1 0 * A 0 0 0 + A 1 1 1 * A 0 1 0 := by
          rw [←expand_mul, hc01 1 0, expand_mul]
        have eq_z0 : A 1 1 0 * (A 0 0 0 - A 0 1 1) = A 0 1 0 * (A 1 0 0 - A 1 1 1) := by
          calc A 1 1 0 * (A 0 0 0 - A 0 1 1) = A 1 1 0 * A 0 0 0 + A 1 1 1 * A 0 1 0 - A 1 1 1 * A 0 1 0 - A 1 1 0 * A 0 1 1 := by ring
          _ = A 0 1 0 * A 1 0 0 + A 0 1 1 * A 1 1 0 - A 1 1 1 * A 0 1 0 - A 1 1 0 * A 0 1 1 := by rw [←comm_01_10]
          _ = A 0 1 0 * (A 1 0 0 - A 1 1 1) := by ring
        have comm_12_00 : A 1 0 0 * A 2 0 0 + A 1 0 1 * A 2 1 0 = A 2 0 0 * A 1 0 0 + A 2 0 1 * A 1 1 0 := by
          rw [←expand_mul, hc12 0 0, expand_mul]
        have eq_yz2 : A 1 0 1 * A 2 1 0 = A 2 0 1 * A 1 1 0 := by linarith [comm_12_00]
        have comm_12_01 : A 1 0 0 * A 2 0 1 + A 1 0 1 * A 2 1 1 = A 2 0 0 * A 1 0 1 + A 2 0 1 * A 1 1 1 := by
          rw [←expand_mul, hc12 0 1, expand_mul]
        have eq_y2 : A 1 0 1 * (A 2 0 0 - A 2 1 1) = A 2 0 1 * (A 1 0 0 - A 1 1 1) := by
          calc A 1 0 1 * (A 2 0 0 - A 2 1 1) = A 2 0 0 * A 1 0 1 + A 2 0 1 * A 1 1 1 - A 2 0 1 * A 1 1 1 - A 1 0 1 * A 2 1 1 := by ring
          _ = A 1 0 0 * A 2 0 1 + A 1 0 1 * A 2 1 1 - A 2 0 1 * A 1 1 1 - A 1 0 1 * A 2 1 1 := by rw [←comm_12_01]
          _ = A 2 0 1 * (A 1 0 0 - A 1 1 1) := by ring
        have comm_12_10 : A 1 1 0 * A 2 0 0 + A 1 1 1 * A 2 1 0 = A 2 1 0 * A 1 0 0 + A 2 1 1 * A 1 1 0 := by
          rw [←expand_mul, hc12 1 0, expand_mul]
        have eq_z2 : A 1 1 0 * (A 2 0 0 - A 2 1 1) = A 2 1 0 * (A 1 0 0 - A 1 1 1) := by
          calc A 1 1 0 * (A 2 0 0 - A 2 1 1) = A 1 1 0 * A 2 0 0 + A 1 1 1 * A 2 1 0 - A 1 1 1 * A 2 1 0 - A 1 1 0 * A 2 1 1 := by ring
          _ = A 2 1 0 * A 1 0 0 + A 2 1 1 * A 1 1 0 - A 1 1 1 * A 2 1 0 - A 1 1 0 * A 2 1 1 := by rw [comm_12_10]
          _ = A 2 1 0 * (A 1 0 0 - A 1 1 1) := by ring
        have h_not_sc : A 1 0 1 ≠ 0 ∨ A 1 1 0 ≠ 0 ∨ (A 1 0 0 - A 1 1 1 ≠ 0) := by
          exact putnam_2025_a4_7 A h_scalar
        have h_cancel : A 0 0 1 * A 2 1 0 = A 2 0 1 * A 0 1 0 ∧
                        A 0 0 1 * (A 2 0 0 - A 2 1 1) = A 2 0 1 * (A 0 0 0 - A 0 1 1) ∧
                        A 0 1 0 * (A 2 0 0 - A 2 1 1) = A 2 1 0 * (A 0 0 0 - A 0 1 1) := by
                          exact putnam_2025_a4_8 A eq_yz0 eq_y0 eq_z0 eq_yz2 eq_y2 eq_z2 h_not_sc
        have h_comm : A 0 * A 2 = A 2 * A 0 := by
          ext a b; fin_cases a <;> fin_cases b
          .
            calc (A 0 * A 2) 0 0 = A 0 0 0 * A 2 0 0 + A 0 0 1 * A 2 1 0 := expand_mul _ _ 0 0
            _ = A 2 0 0 * A 0 0 0 + A 2 0 1 * A 0 1 0 := by rw [h_cancel.1]; ring
            _ = (A 2 * A 0) 0 0 := (expand_mul _ _ 0 0).symm
          .
            calc (A 0 * A 2) 0 1 = A 0 0 0 * A 2 0 1 + A 0 0 1 * A 2 1 1 := expand_mul _ _ 0 1
            _ = A 2 0 0 * A 0 0 1 + A 2 0 1 * A 0 1 1 - (A 0 0 1 * (A 2 0 0 - A 2 1 1) - A 2 0 1 * (A 0 0 0 - A 0 1 1)) := by ring
            _ = A 2 0 0 * A 0 0 1 + A 2 0 1 * A 0 1 1 - 0 := by rw [h_cancel.2.1, sub_self]
            _ = A 2 0 0 * A 0 0 1 + A 2 0 1 * A 0 1 1 := by ring
            _ = (A 2 * A 0) 0 1 := (expand_mul _ _ 0 1).symm
          .
            calc (A 0 * A 2) 1 0 = A 0 1 0 * A 2 0 0 + A 0 1 1 * A 2 1 0 := expand_mul _ _ 1 0
            _ = A 2 1 0 * A 0 0 0 + A 2 1 1 * A 0 1 0 + (A 0 1 0 * (A 2 0 0 - A 2 1 1) - A 2 1 0 * (A 0 0 0 - A 0 1 1)) := by ring
            _ = A 2 1 0 * A 0 0 0 + A 2 1 1 * A 0 1 0 + 0 := by rw [h_cancel.2.2, sub_self]
            _ = A 2 1 0 * A 0 0 0 + A 2 1 1 * A 0 1 0 := by ring
            _ = (A 2 * A 0) 1 0 := (expand_mul _ _ 1 0).symm
          .
            calc (A 0 * A 2) 1 1 = A 0 1 0 * A 2 0 1 + A 0 1 1 * A 2 1 1 := expand_mul _ _ 1 1
            _ = A 2 0 1 * A 0 1 0 + A 0 1 1 * A 2 1 1 := by ring
            _ = A 0 0 1 * A 2 1 0 + A 2 1 1 * A 0 1 1 := by rw [←h_cancel.1]; ring
            _ = A 2 1 0 * A 0 0 1 + A 2 1 1 * A 0 1 1 := by ring
            _ = (A 2 * A 0) 1 1 := (expand_mul _ _ 1 1).symm
        have h_iff := hA 0 2 h_le
        rw [h_comm] at h_iff
        have h_in := h_iff.mp rfl
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h_in
        omega
    omega

#print axioms putnam_2025_a4
