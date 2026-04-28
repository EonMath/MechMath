import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 0
set_option pp.showLetValues true
set_option linter.unusedVariables false
open Affine EuclideanGeometry

lemma putnam_2025_b1_0_0_1 (p0 p1 p2 : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (w : Fin (Nat.succ (2 : ℕ)) → ℝ) :
  (∑ i : Fin (3 : ℕ), w i • ![p0, p1, p2] i).ofLp (0 : Fin (2 : ℕ)) =
    w (0 : Fin (Nat.succ (2 : ℕ))) * p0.ofLp (0 : Fin (2 : ℕ)) +
        w (1 : Fin (Nat.succ (2 : ℕ))) * p1.ofLp (0 : Fin (2 : ℕ)) +
      w (2 : Fin (Nat.succ (2 : ℕ))) * p2.ofLp (0 : Fin (2 : ℕ)) :=
by
  have h_sum : (∑ i : Fin (3 : ℕ), w i • ![p0, p1, p2] i) =
      w 0 • p0 + w 1 • p1 + w 2 • p2 := by
    simp [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [h_sum]
  simp [PiLp.add_apply, PiLp.smul_apply]


lemma putnam_2025_b1_0_0_3
  (p0 p1 p2 : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (w : Fin (Nat.succ (2 : ℕ)) → ℝ) :
  (∑ i : Fin (3 : ℕ), w i • ![p0, p1, p2] i).ofLp (1 : Fin (2 : ℕ)) =
    w (0 : Fin (Nat.succ (2 : ℕ))) * p0.ofLp (1 : Fin (2 : ℕ)) +
        w (1 : Fin (Nat.succ (2 : ℕ))) * p1.ofLp (1 : Fin (2 : ℕ)) +
      w (2 : Fin (Nat.succ (2 : ℕ))) * p2.ofLp (1 : Fin (2 : ℕ)) :=
by
  simp [Fin.sum_univ_three, smul_eq_mul]


lemma putnam_2025_b1_0_0_6
  (u0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (u1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (d2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_d2 : d2 = u0 ^ (2 : ℕ) + u1 ^ (2 : ℕ))
  (s3 : ℝ)
  (h_s3 : s3 = √(3 : ℝ))
  (hs3 : s3 * s3 = (3 : ℝ))
  (va0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_va0 : va0 = u0 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) +
    u1 * s3 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (va1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (h_va1 : va1 = u1 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) -
    u0 * s3 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))) :
  u0 * va0 + u1 * va1 = d2 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) :=
by
  calc
    u0 * va0 + u1 * va1 = u0 * (u0 / (2 : ℝ) + u1 * s3 / (2 : ℝ)) + u1 * va1 := by rw [h_va0]
    _ = u0 * (u0 / (2 : ℝ) + u1 * s3 / (2 : ℝ)) + u1 * (u1 / (2 : ℝ) - u0 * s3 / (2 : ℝ)) := by rw [h_va1]
    _ = (u0 ^ (2 : ℕ) + u1 ^ (2 : ℕ)) / (2 : ℝ) := by ring
    _ = d2 / (2 : ℝ) := by rw [← h_d2]


lemma putnam_2025_b1_0_0_23
  (color : EuclideanSpace ℝ (Fin (2 : ℕ)) → Bool)
  (h : ∀ (s : Simplex ℝ (EuclideanSpace ℝ (Fin (2 : ℕ))) (2 : ℕ)), (∀ (i j : Fin (3 : ℕ)), color (s.points i) = color (s.points j)) → color s.circumcenter = color (s.points (0 : Fin ((2 : ℕ) + (1 : ℕ)))))
  (h_not_const : ∀ (c : Bool), ∃ (P : EuclideanSpace ℝ (Fin (2 : ℕ))), color P ≠ c)
  (P O : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (hP : color P = false)
  (hO : color O = true)
  (h_diff : color P ≠ color O)
  (dist_sq_eq : ∀ (X Y : EuclideanSpace ℝ (Fin (2 : ℕ))), dist X Y ^ (2 : ℕ) = (X.ofLp (0 : Fin (2 : ℕ)) - Y.ofLp (0 : Fin (2 : ℕ))) ^ (2 : ℕ) + (X.ofLp (1 : Fin (2 : ℕ)) - Y.ofLp (1 : Fin (2 : ℕ))) ^ (2 : ℕ))
  (unique_point : ∀ (X Y p0 p1 p2 : EuclideanSpace ℝ (Fin (2 : ℕ))), dist X p1 ^ (2 : ℕ) = dist X p0 ^ (2 : ℕ) → dist X p2 ^ (2 : ℕ) = dist X p0 ^ (2 : ℕ) → dist Y p1 ^ (2 : ℕ) = dist Y p0 ^ (2 : ℕ) → dist Y p2 ^ (2 : ℕ) = dist Y p0 ^ (2 : ℕ) → (p1.ofLp (0 : Fin (2 : ℕ)) - p0.ofLp (0 : Fin (2 : ℕ))) * (p2.ofLp (1 : Fin (2 : ℕ)) - p0.ofLp (1 : Fin (2 : ℕ))) - (p1.ofLp (1 : Fin (2 : ℕ)) - p0.ofLp (1 : Fin (2 : ℕ))) * (p2.ofLp (0 : Fin (2 : ℕ)) - p0.ofLp (0 : Fin (2 : ℕ))) ≠ (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) → X = Y)
  (indep_of_det : ∀ (p0 p1 p2 : EuclideanSpace ℝ (Fin (2 : ℕ))), (p1.ofLp (0 : Fin (2 : ℕ)) - p0.ofLp (0 : Fin (2 : ℕ))) * (p2.ofLp (1 : Fin (2 : ℕ)) - p0.ofLp (1 : Fin (2 : ℕ))) - (p1.ofLp (1 : Fin (2 : ℕ)) - p0.ofLp (1 : Fin (2 : ℕ))) * (p2.ofLp (0 : Fin (2 : ℕ)) - p0.ofLp (0 : Fin (2 : ℕ))) ≠ (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) → AffineIndependent ℝ ![p0, p1, p2])
  (apply_triangle : ∀ (X p0 p1 p2 : EuclideanSpace ℝ (Fin (2 : ℕ))) (c : Bool) (R2 : ℝ), dist X p0 ^ (2 : ℕ) = R2 → dist X p1 ^ (2 : ℕ) = R2 → dist X p2 ^ (2 : ℕ) = R2 → (p1.ofLp (0 : Fin (2 : ℕ)) - p0.ofLp (0 : Fin (2 : ℕ))) * (p2.ofLp (1 : Fin (2 : ℕ)) - p0.ofLp (1 : Fin (2 : ℕ))) - (p1.ofLp (1 : Fin (2 : ℕ)) - p0.ofLp (1 : Fin (2 : ℕ))) * (p2.ofLp (0 : Fin (2 : ℕ)) - p0.ofLp (0 : Fin (2 : ℕ))) ≠ (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) → color p0 = c → color p1 = c → color p2 = c → color X = c)
  (u_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_u_vec : u_vec = P - O)
  (u0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_u0 : u0 = P.ofLp (0 : Fin (2 : ℕ)) - O.ofLp (0 : Fin (2 : ℕ)))
  (u1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (h_u1 : u1 = P.ofLp (1 : Fin (2 : ℕ)) - O.ofLp (1 : Fin (2 : ℕ)))
  (d2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_d2 : d2 = u0 ^ (2 : ℕ) + u1 ^ (2 : ℕ))
  (hP0 : P.ofLp (0 : Fin (2 : ℕ)) = O.ofLp (0 : Fin (2 : ℕ)) + u0)
  (hP1 : P.ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + u1)
  (dPO : dist P O ^ (2 : ℕ) = d2)
  (dOP : dist O P ^ (2 : ℕ) = d2)
  (hd_pos : (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) < d2)
  (s3 : ℝ)
  (h_s3 : s3 = √(3 : ℝ))
  (hs3 : s3 * s3 = (3 : ℝ))
  (v0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_v0 : v0 = u0 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) - u1 * s3 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (v1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (h_v1 : v1 = u1 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) + u0 * s3 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))))
  (v_fun : Fin (2 : ℕ) → ℝ)
  (h_v_fun : v_fun = fun (i : Fin (2 : ℕ)) => if i = (0 : Fin (2 : ℕ)) then v0 else v1)
  (v_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_v_vec : v_vec = (WithLp.equiv (2 : ENNReal) (Fin (2 : ℕ) → ℝ)).symm v_fun)
  (A1 : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_A1 : A1 = O + v_vec)
  (hA1_0 : A1.ofLp (0 : Fin (2 : ℕ)) = O.ofLp (0 : Fin (2 : ℕ)) + v0)
  (hA1_1 : A1.ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + v1)
  (va0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_va0 : va0 = u0 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) + u1 * s3 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (va1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (h_va1 : va1 = u1 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) - u0 * s3 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))))
  (va_fun : Fin (2 : ℕ) → ℝ)
  (h_va_fun : va_fun = fun (i : Fin (2 : ℕ)) => if i = (0 : Fin (2 : ℕ)) then va0 else va1)
  (va_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_va_vec : va_vec = (WithLp.equiv (2 : ENNReal) (Fin (2 : ℕ) → ℝ)).symm va_fun)
  (A2 : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_A2 : A2 = O + va_vec)
  (hA2_0 : A2.ofLp (0 : Fin (2 : ℕ)) = O.ofLp (0 : Fin (2 : ℕ)) + va0)
  (hA2_1 : A2.ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + va1)
  (hv : v0 ^ (2 : ℕ) + v1 ^ (2 : ℕ) = d2)
  (hva : va0 ^ (2 : ℕ) + va1 ^ (2 : ℕ) = d2)
  (hinner : u0 * v0 + u1 * v1 = d2 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (hinner_a : u0 * va0 + u1 * va1 = d2 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (det1 : (A1.ofLp (0 : Fin (2 : ℕ)) - O.ofLp (0 : Fin (2 : ℕ))) * (A2.ofLp (1 : Fin (2 : ℕ)) - O.ofLp (1 : Fin (2 : ℕ))) - (A1.ofLp (1 : Fin (2 : ℕ)) - O.ofLp (1 : Fin (2 : ℕ))) * (A2.ofLp (0 : Fin (2 : ℕ)) - O.ofLp (0 : Fin (2 : ℕ))) ≠ (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (dPA1 : dist P A1 ^ (2 : ℕ) = d2)
  (dPA2 : dist P A2 ^ (2 : ℕ) = d2)
  (v_star_0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_v_star_0 : v_star_0 = if color A1 = false then v0 else va0)
  (v_star_1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (h_v_star_1 : v_star_1 = if color A1 = false then v1 else va1)
  (v_star_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_v_star_vec : v_star_vec = (WithLp.equiv (2 : ENNReal) (Fin (2 : ℕ) → ℝ)).symm fun (i : Fin (2 : ℕ)) => if i = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1)
  (A : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_A : A = O + v_star_vec)
  (hA_0 : A.ofLp (0 : Fin (2 : ℕ)) = O.ofLp (0 : Fin (2 : ℕ)) + v_star_0)
  (hA_1 : A.ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + v_star_1)
  (cA : color A = false)
  (hd2A : v_star_0 ^ (2 : ℕ) + v_star_1 ^ (2 : ℕ) = d2)
  (hdinner : u0 * v_star_0 + u1 * v_star_1 = d2 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (dAO : dist A O ^ (2 : ℕ) = d2)
  (dOA : dist O A ^ (2 : ℕ) = d2)
  (K : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_K : K = u0 * v_star_1 - u1 * v_star_0)
  (hK_sq : K ^ (2 : ℕ) = (3 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) * d2 ^ (2 : ℕ) / (4 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (hK_nz : K ≠ (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (B : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_B : B = O + u_vec - v_star_vec)
  (hB_0 : B.ofLp (0 : Fin (2 : ℕ)) = O.ofLp (0 : Fin (2 : ℕ)) + u0 - v_star_0)
  (hB_1 : B.ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + u1 - v_star_1)
  (detB : (A.ofLp (0 : Fin (2 : ℕ)) - P.ofLp (0 : Fin (2 : ℕ))) * (B.ofLp (1 : Fin (2 : ℕ)) - P.ofLp (1 : Fin (2 : ℕ))) - (A.ofLp (1 : Fin (2 : ℕ)) - P.ofLp (1 : Fin (2 : ℕ))) * (B.ofLp (0 : Fin (2 : ℕ)) - P.ofLp (0 : Fin (2 : ℕ))) ≠ (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (dOB : dist O B ^ (2 : ℕ) = d2)
  (cB : color B = true)
  (dPB : dist P B ^ (2 : ℕ) = d2)
  (C : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_C : C = O + v_star_vec - u_vec)
  (hC_0 : C.ofLp (0 : Fin (2 : ℕ)) = O.ofLp (0 : Fin (2 : ℕ)) + v_star_0 - u0)
  (hC_1 : C.ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + v_star_1 - u1)
  (detC : (A.ofLp (0 : Fin (2 : ℕ)) - P.ofLp (0 : Fin (2 : ℕ))) * (C.ofLp (1 : Fin (2 : ℕ)) - P.ofLp (1 : Fin (2 : ℕ))) - (A.ofLp (1 : Fin (2 : ℕ)) - P.ofLp (1 : Fin (2 : ℕ))) * (C.ofLp (0 : Fin (2 : ℕ)) - P.ofLp (0 : Fin (2 : ℕ))) ≠ (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (dOC : dist O C ^ (2 : ℕ) = d2)
  (cC : color C = true)
  (G3 : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_G3 : G3 = O + u_vec + v_star_vec)
  (hG3_0 : G3.ofLp (0 : Fin (2 : ℕ)) = O.ofLp (0 : Fin (2 : ℕ)) + u0 + v_star_0)
  (hG3_1 : G3.ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + u1 + v_star_1)
  (detG3 : (B.ofLp (0 : Fin (2 : ℕ)) - O.ofLp (0 : Fin (2 : ℕ))) * (G3.ofLp (1 : Fin (2 : ℕ)) - O.ofLp (1 : Fin (2 : ℕ))) - (B.ofLp (1 : Fin (2 : ℕ)) - O.ofLp (1 : Fin (2 : ℕ))) * (G3.ofLp (0 : Fin (2 : ℕ)) - O.ofLp (0 : Fin (2 : ℕ))) ≠ (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (dPG3 : dist P G3 ^ (2 : ℕ) = d2)
  (cG3 : color G3 = false)
  (F1 : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_F1 : F1 = O + (2 : ℝ) • u_vec - v_star_vec)
  (hF1_0 : F1.ofLp (0 : Fin (2 : ℕ)) = O.ofLp (0 : Fin (2 : ℕ)) + (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) * u0 - v_star_0)
  (hF1_1 : F1.ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) * u1 - v_star_1)
  (detF1 : (B.ofLp (0 : Fin (2 : ℕ)) - O.ofLp (0 : Fin (2 : ℕ))) * (F1.ofLp (1 : Fin (2 : ℕ)) - O.ofLp (1 : Fin (2 : ℕ))) - (B.ofLp (1 : Fin (2 : ℕ)) - O.ofLp (1 : Fin (2 : ℕ))) * (F1.ofLp (0 : Fin (2 : ℕ)) - O.ofLp (0 : Fin (2 : ℕ))) ≠ (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (dPF1 : dist P F1 ^ (2 : ℕ) = d2)
  (cF1 : color F1 = false)
  (G1 : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_G1_def : G1 = O + (2 : ℝ) • v_star_vec - u_vec)
  (hG1_0 : G1.ofLp (0 : Fin (2 : ℕ)) = O.ofLp (0 : Fin (2 : ℕ)) + (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) * v_star_0 - u0)
  (hG1_1 : G1.ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) * v_star_1 - u1)
  (detG1 : (C.ofLp (0 : Fin (2 : ℕ)) - A.ofLp (0 : Fin (2 : ℕ))) * (G1.ofLp (1 : Fin (2 : ℕ)) - A.ofLp (1 : Fin (2 : ℕ))) - (C.ofLp (1 : Fin (2 : ℕ)) - A.ofLp (1 : Fin (2 : ℕ))) * (G1.ofLp (0 : Fin (2 : ℕ)) - A.ofLp (0 : Fin (2 : ℕ))) ≠ (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (dAC : dist A C ^ (2 : ℕ) = d2)
  (dAG1 : dist A G1 ^ (2 : ℕ) = d2)
  (hG1 : color G1 = true) :
  true = false :=
by
  have h_eq1 : G1.ofLp (0 : Fin (2 : ℕ)) - C.ofLp (0 : Fin (2 : ℕ)) = v_star_0 := by
    rw [hG1_0, hC_0]
    ring
  have h_eq2 : G1.ofLp (1 : Fin (2 : ℕ)) - C.ofLp (1 : Fin (2 : ℕ)) = v_star_1 := by
    rw [hG1_1, hC_1]
    ring
  have h_eq3 : O.ofLp (0 : Fin (2 : ℕ)) - C.ofLp (0 : Fin (2 : ℕ)) = u0 - v_star_0 := by
    rw [hC_0]
    ring
  have h_eq4 : O.ofLp (1 : Fin (2 : ℕ)) - C.ofLp (1 : Fin (2 : ℕ)) = u1 - v_star_1 := by
    rw [hC_1]
    ring
  have h_Det : (G1.ofLp (0 : Fin (2 : ℕ)) - C.ofLp (0 : Fin (2 : ℕ))) * (O.ofLp (1 : Fin (2 : ℕ)) - C.ofLp (1 : Fin (2 : ℕ))) - (G1.ofLp (1 : Fin (2 : ℕ)) - C.ofLp (1 : Fin (2 : ℕ))) * (O.ofLp (0 : Fin (2 : ℕ)) - C.ofLp (0 : Fin (2 : ℕ))) = -K := by
    rw [h_eq1, h_eq2, h_eq3, h_eq4, h_K]
    ring
  have h_Det_nz : (G1.ofLp (0 : Fin (2 : ℕ)) - C.ofLp (0 : Fin (2 : ℕ))) * (O.ofLp (1 : Fin (2 : ℕ)) - C.ofLp (1 : Fin (2 : ℕ))) - (G1.ofLp (1 : Fin (2 : ℕ)) - C.ofLp (1 : Fin (2 : ℕ))) * (O.ofLp (0 : Fin (2 : ℕ)) - C.ofLp (0 : Fin (2 : ℕ))) ≠ (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) := by
    rw [h_Det]
    intro h_eq
    apply hK_nz
    have h_K_eq : K = -(-K) := by ring
    rw [h_K_eq, h_eq]
    ring
  have hA : color A = true := apply_triangle A C G1 O true d2 dAC dAG1 dAO h_Det_nz cC hG1 hO
  rw [hA] at cA
  exact cA


lemma putnam_2025_b1_0_0_26
  (O : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (u0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (u1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (d2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (v_star_0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (v_star_1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (h_d2 : d2 = u0 ^ (2 : ℕ) + u1 ^ (2 : ℕ))
  (hd2A : v_star_0 ^ (2 : ℕ) + v_star_1 ^ (2 : ℕ) = d2)
  (hdinner : u0 * v_star_0 + u1 * v_star_1 = d2 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))) :
  (O.ofLp (0 : Fin (2 : ℕ)) -
          (O.ofLp (0 : Fin (2 : ℕ)) + (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) * u0 - v_star_0)) ^
        (2 : ℕ) +
      (O.ofLp (1 : Fin (2 : ℕ)) -
          (O.ofLp (1 : Fin (2 : ℕ)) + (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) * u1 - v_star_1)) ^
        (2 : ℕ) =
    (3 : ℝ) * d2 :=
by
  have hdinner_real : (u0 : ℝ) * (v_star_0 : ℝ) + (u1 : ℝ) * (v_star_1 : ℝ) = (d2 : ℝ) / 2 := hdinner
  have h_d2_real : (d2 : ℝ) = (u0 : ℝ) ^ (2 : ℕ) + (u1 : ℝ) ^ (2 : ℕ) := h_d2
  have hd2A_real : (v_star_0 : ℝ) ^ (2 : ℕ) + (v_star_1 : ℝ) ^ (2 : ℕ) = (d2 : ℝ) := hd2A
  calc
    (O.ofLp (0 : Fin (2 : ℕ)) -
          (O.ofLp (0 : Fin (2 : ℕ)) + (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) * u0 - v_star_0)) ^
        (2 : ℕ) +
      (O.ofLp (1 : Fin (2 : ℕ)) -
          (O.ofLp (1 : Fin (2 : ℕ)) + (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) * u1 - v_star_1)) ^
        (2 : ℕ)
    _ = (v_star_0 : ℝ) ^ (2 : ℕ) + (v_star_1 : ℝ) ^ (2 : ℕ) - (4 : ℝ) * ((u0 : ℝ) * (v_star_0 : ℝ) + (u1 : ℝ) * (v_star_1 : ℝ)) + (4 : ℝ) * ((u0 : ℝ) ^ (2 : ℕ) + (u1 : ℝ) ^ (2 : ℕ)) := by ring
    _ = (d2 : ℝ) - (4 : ℝ) * ((d2 : ℝ) / 2) + (4 : ℝ) * (d2 : ℝ) := by rw [hd2A_real, hdinner_real, ← h_d2_real]
    _ = (3 : ℝ) * d2 := by ring


lemma putnam_2025_b1_0_0_4
  (P O : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (dist_sq_eq :
    ∀ (X Y : EuclideanSpace ℝ (Fin (2 : ℕ))),
      dist X Y ^ (2 : ℕ) =
        (X.ofLp (0 : Fin (2 : ℕ)) - Y.ofLp (0 : Fin (2 : ℕ))) ^ (2 : ℕ) +
          (X.ofLp (1 : Fin (2 : ℕ)) - Y.ofLp (1 : Fin (2 : ℕ))) ^ (2 : ℕ))
  (u0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_u0 : u0 = P.ofLp (0 : Fin (2 : ℕ)) - O.ofLp (0 : Fin (2 : ℕ)))
  (u1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (h_u1 : u1 = P.ofLp (1 : Fin (2 : ℕ)) - O.ofLp (1 : Fin (2 : ℕ)))
  (d2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_d2 : d2 = u0 ^ (2 : ℕ) + u1 ^ (2 : ℕ))
  (hP0 : P.ofLp (0 : Fin (2 : ℕ)) = O.ofLp (0 : Fin (2 : ℕ)) + u0)
  (hP1 : P.ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + u1) :
  dist P O ^ (2 : ℕ) = d2 :=
by
  rw [dist_sq_eq P O]
  rw [← h_u0, ← h_u1]
  exact h_d2.symm


lemma putnam_2025_b1_0_0_5
  (u0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (u1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (d2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_d2 : d2 = u0 ^ (2 : ℕ) + u1 ^ (2 : ℕ))
  (s3 : ℝ)
  (h_s3 : s3 = √(3 : ℝ))
  (hs3 : s3 * s3 = (3 : ℝ))
  (v0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_v0 : v0 = u0 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) - u1 * s3 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (v1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (h_v1 : v1 = u1 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) + u0 * s3 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))) :
  u0 * v0 + u1 * v1 = d2 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) :=
by
  calc
    u0 * v0 + u1 * v1
      = u0 * (u0 / 2 - u1 * s3 / 2) + u1 * (u1 / 2 + u0 * s3 / 2) := by rw [h_v0, h_v1]
    _ = (u0 ^ (2 : ℕ) / 2 - (u0 * u1 * s3) / 2) + (u1 ^ (2 : ℕ) / 2 + (u1 * u0 * s3) / 2) := by ring
    _ = u0 ^ (2 : ℕ) / 2 + u1 ^ (2 : ℕ) / 2 := by ring
    _ = (u0 ^ (2 : ℕ) + u1 ^ (2 : ℕ)) / 2 := by ring
    _ = d2 / 2 := by rw [← h_d2]


lemma putnam_2025_b1_0_0_9
  (O : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (u0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (u1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (va0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (va1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (d2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_d2 : d2 = u0 ^ (2 : ℕ) + u1 ^ (2 : ℕ))
  (hva : va0 ^ (2 : ℕ) + va1 ^ (2 : ℕ) = d2)
  (hinner_a : u0 * va0 + u1 * va1 = d2 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))) :
  (O.ofLp (0 : Fin (2 : ℕ)) + u0 - (O.ofLp (0 : Fin (2 : ℕ)) + va0)) ^ (2 : ℕ) +
      (O.ofLp (1 : Fin (2 : ℕ)) + u1 - (O.ofLp (1 : Fin (2 : ℕ)) + va1)) ^ (2 : ℕ) =
    d2 :=
by
  calc
    (O.ofLp (0 : Fin (2 : ℕ)) + u0 - (O.ofLp (0 : Fin (2 : ℕ)) + va0)) ^ (2 : ℕ) +
        (O.ofLp (1 : Fin (2 : ℕ)) + u1 - (O.ofLp (1 : Fin (2 : ℕ)) + va1)) ^ (2 : ℕ)
      = (u0 ^ (2 : ℕ) + u1 ^ (2 : ℕ)) + (va0 ^ (2 : ℕ) + va1 ^ (2 : ℕ)) - 2 * (u0 * va0 + u1 * va1) := by ring
    _ = d2 + (va0 ^ (2 : ℕ) + va1 ^ (2 : ℕ)) - 2 * (u0 * va0 + u1 * va1) := by rw [← h_d2]
    _ = d2 + d2 - 2 * (u0 * va0 + u1 * va1) := by rw [hva]
    _ = 2 * d2 - 2 * (u0 * va0 + u1 * va1) := by ring
    _ = 2 * d2 - 2 * (d2 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))) := by rw [hinner_a]
    _ = d2 := by ring


lemma putnam_2025_b1_0_0_17
  (P O : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (u_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_u_vec : u_vec = P - O)
  (u0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_u0 : u0 = P.ofLp (0 : Fin (2 : ℕ)) - O.ofLp (0 : Fin (2 : ℕ)))
  (v_star_0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (v_star_1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (v_star_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_v_star_vec : v_star_vec = (WithLp.equiv (2 : ENNReal) (Fin (2 : ℕ) → ℝ)).symm fun (i : Fin (2 : ℕ)) => if i = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1)
  (G3 : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_G3 : G3 = O + u_vec + v_star_vec) :
  G3.ofLp (0 : Fin (2 : ℕ)) = O.ofLp (0 : Fin (2 : ℕ)) + u0 + v_star_0 :=
by
  have hu : u_vec.ofLp (0 : Fin (2 : ℕ)) = u0 := by
    rw [h_u_vec]
    rw [h_u0]
    simp
  have hv : v_star_vec.ofLp (0 : Fin (2 : ℕ)) = v_star_0 := by
    rw [h_v_star_vec]
    simp
  have h_expand : (O + u_vec + v_star_vec).ofLp (0 : Fin (2 : ℕ)) = O.ofLp (0 : Fin (2 : ℕ)) + u_vec.ofLp (0 : Fin (2 : ℕ)) + v_star_vec.ofLp (0 : Fin (2 : ℕ)) := by
    simp
  rw [h_G3]
  rw [h_expand]
  rw [hu, hv]


lemma putnam_2025_b1_0_0_20
  (P O : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (u_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_u_vec : u_vec = P - O)
  (u1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (h_u1 : u1 = P.ofLp (1 : Fin (2 : ℕ)) - O.ofLp (1 : Fin (2 : ℕ)))
  (v_star_0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (v_star_1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (v_star_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_v_star_vec : v_star_vec = (WithLp.equiv (2 : ENNReal) (Fin (2 : ℕ) → ℝ)).symm (fun (i : Fin (2 : ℕ)) => if i = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1))
  (F1 : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_F1 : F1 = O + (2 : ℝ) • u_vec - v_star_vec) :
  F1.ofLp (1 : Fin (2 : ℕ)) =
    O.ofLp (1 : Fin (2 : ℕ)) + (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) * u1 - v_star_1 :=
by
  have h_ne : (1 : Fin (2 : ℕ)) ≠ (0 : Fin (2 : ℕ)) := by decide
  subst_vars
  simp [h_ne]


lemma putnam_2025_b1_0_0_2
  (p0 p1 p2 : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (w : Fin (Nat.succ (2 : ℕ)) → ℝ)
  (hw_sum : ∑ i : Fin (Nat.succ (2 : ℕ)), w i = (0 : ℝ))
  (hw_eq : (Finset.univ.weightedVSub ![p0, p1, p2]) w = (0 : EuclideanSpace ℝ (Fin (2 : ℕ)))) :
  (∑ i : Fin (3 : ℕ), w i • ![p0, p1, p2] i).ofLp (1 : Fin (2 : ℕ)) =
    WithLp.ofLp (0 : EuclideanSpace ℝ (Fin (2 : ℕ))) (1 : Fin (2 : ℕ)) :=
by
  have step5 : (Finset.univ.weightedVSub ![p0, p1, p2]) w = ∑ i : Fin 3, w i • ![p0, p1, p2] i := by
    calc (Finset.univ.weightedVSub ![p0, p1, p2]) w
      _ = Finset.univ.weightedVSubOfPoint ![p0, p1, p2] (0 : EuclideanSpace ℝ (Fin 2)) w := by
        apply Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero
        exact hw_sum
      _ = ∑ i : Fin 3, w i • ![p0, p1, p2] i := by
        simp [Finset.weightedVSubOfPoint, vsub_eq_sub, sub_zero]
  have step6 : ∑ i : Fin 3, w i • ![p0, p1, p2] i = (0 : EuclideanSpace ℝ (Fin 2)) := by
    calc ∑ i : Fin 3, w i • ![p0, p1, p2] i
      _ = (Finset.univ.weightedVSub ![p0, p1, p2]) w := step5.symm
      _ = (0 : EuclideanSpace ℝ (Fin 2)) := hw_eq
  rw [step6]


lemma putnam_2025_b1_0_0_21
  (P O : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (u_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_u_vec : u_vec = P - O)
  (u0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_u0 : u0 = P.ofLp (0 : Fin (2 : ℕ)) - O.ofLp (0 : Fin (2 : ℕ)))
  (v_star_0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (v_star_1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (v_star_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_v_star_vec : v_star_vec = (WithLp.equiv (2 : ENNReal) (Fin (2 : ℕ) → ℝ)).symm fun (i : Fin (2 : ℕ)) => if i = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1)
  (G1 : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_G1 : G1 = O + (2 : ℝ) • v_star_vec - u_vec) :
  G1.ofLp (0 : Fin (2 : ℕ)) =
    O.ofLp (0 : Fin (2 : ℕ)) + (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) * v_star_0 - u0 :=
by
  rw [h_G1, h_v_star_vec, h_u_vec]
  simp [h_u0]


lemma putnam_2025_b1_0_0_18
  (P O : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (u_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_u_vec : u_vec = P - O)
  (u1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (h_u1 : u1 = P.ofLp (1 : Fin (2 : ℕ)) - O.ofLp (1 : Fin (2 : ℕ)))
  (v_star_0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (v_star_1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (v_star_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_v_star_vec : v_star_vec = (WithLp.equiv (2 : ENNReal) (Fin (2 : ℕ) → ℝ)).symm fun (i : Fin (2 : ℕ)) => if i = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1)
  (G3 : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_G3 : G3 = O + u_vec + v_star_vec) :
  G3.ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + u1 + v_star_1 :=
by
  have h2 : G3.ofLp (1 : Fin (2 : ℕ)) = (O + u_vec + v_star_vec).ofLp (1 : Fin (2 : ℕ)) := by rw [h_G3]
  have h3 : (O + u_vec + v_star_vec).ofLp (1 : Fin (2 : ℕ)) = (O + u_vec).ofLp (1 : Fin (2 : ℕ)) + v_star_vec.ofLp (1 : Fin (2 : ℕ)) := rfl
  have h4 : (O + u_vec).ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + u_vec.ofLp (1 : Fin (2 : ℕ)) := rfl
  have h5 : (O + u_vec + v_star_vec).ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + u_vec.ofLp (1 : Fin (2 : ℕ)) + v_star_vec.ofLp (1 : Fin (2 : ℕ)) := by rw [h3, h4]
  have h6 : G3.ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + u_vec.ofLp (1 : Fin (2 : ℕ)) + v_star_vec.ofLp (1 : Fin (2 : ℕ)) := by rw [h2, h5]
  have h8 : u_vec.ofLp (1 : Fin (2 : ℕ)) = (P - O).ofLp (1 : Fin (2 : ℕ)) := by rw [h_u_vec]
  have h9 : (P - O).ofLp (1 : Fin (2 : ℕ)) = P.ofLp (1 : Fin (2 : ℕ)) - O.ofLp (1 : Fin (2 : ℕ)) := rfl
  have h10 : u_vec.ofLp (1 : Fin (2 : ℕ)) = P.ofLp (1 : Fin (2 : ℕ)) - O.ofLp (1 : Fin (2 : ℕ)) := by rw [h8, h9]
  have h12 : P.ofLp (1 : Fin (2 : ℕ)) - O.ofLp (1 : Fin (2 : ℕ)) = u1 := h_u1.symm
  have h13 : u_vec.ofLp (1 : Fin (2 : ℕ)) = u1 := by rw [h10, h12]
  have h14 : G3.ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + u1 + v_star_vec.ofLp (1 : Fin (2 : ℕ)) := by rw [h6, h13]
  have h16 : v_star_vec.ofLp (1 : Fin (2 : ℕ)) = ((WithLp.equiv (2 : ENNReal) (Fin (2 : ℕ) → ℝ)).symm fun (i : Fin (2 : ℕ)) => if i = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1).ofLp (1 : Fin (2 : ℕ)) := by rw [h_v_star_vec]
  have h17 : ((WithLp.equiv (2 : ENNReal) (Fin (2 : ℕ) → ℝ)).symm fun (i : Fin (2 : ℕ)) => if i = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1).ofLp (1 : Fin (2 : ℕ)) = (fun (i : Fin (2 : ℕ)) => if i = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1) (1 : Fin (2 : ℕ)) := rfl
  have h18 : (fun (i : Fin (2 : ℕ)) => if i = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1) (1 : Fin (2 : ℕ)) = if (1 : Fin (2 : ℕ)) = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1 := rfl
  have h19 : (1 : Fin (2 : ℕ)) ≠ (0 : Fin (2 : ℕ)) := by decide
  have h20 : (if (1 : Fin (2 : ℕ)) = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1) = v_star_1 := if_neg h19
  have h21 : v_star_vec.ofLp (1 : Fin (2 : ℕ)) = v_star_1 := by rw [h16, h17, h18, h20]
  have h22 : G3.ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + u1 + v_star_1 := by rw [h14, h21]
  exact h22


lemma putnam_2025_b1_0_0_10
  (color : EuclideanSpace ℝ (Fin (2 : ℕ)) → Bool)
  (h :
    ∀ (s : Simplex ℝ (EuclideanSpace ℝ (Fin (2 : ℕ))) (2 : ℕ)),
      (∀ (i j : Fin (3 : ℕ)), color (s.points i) = color (s.points j)) →
        color s.circumcenter = color (s.points (0 : Fin ((2 : ℕ) + (1 : ℕ)))))
  (h_not_const : ∀ (c : Bool), ∃ (P : EuclideanSpace ℝ (Fin (2 : ℕ))), color P ≠ c)
  (P O : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (hP : color P = false)
  (hO : color O = true)
  (h_diff : color P ≠ color O)
  (dist_sq_eq :
    ∀ (X Y : EuclideanSpace ℝ (Fin (2 : ℕ))),
      dist X Y ^ (2 : ℕ) =
        (X.ofLp (0 : Fin (2 : ℕ)) - Y.ofLp (0 : Fin (2 : ℕ))) ^ (2 : ℕ) +
          (X.ofLp (1 : Fin (2 : ℕ)) - Y.ofLp (1 : Fin (2 : ℕ))) ^ (2 : ℕ))
  (unique_point :
    ∀ (X Y p0 p1 p2 : EuclideanSpace ℝ (Fin (2 : ℕ))),
      dist X p1 ^ (2 : ℕ) = dist X p0 ^ (2 : ℕ) →
        dist X p2 ^ (2 : ℕ) = dist X p0 ^ (2 : ℕ) →
          dist Y p1 ^ (2 : ℕ) = dist Y p0 ^ (2 : ℕ) →
            dist Y p2 ^ (2 : ℕ) = dist Y p0 ^ (2 : ℕ) →
              (p1.ofLp (0 : Fin (2 : ℕ)) - p0.ofLp (0 : Fin (2 : ℕ))) *
                      (p2.ofLp (1 : Fin (2 : ℕ)) - p0.ofLp (1 : Fin (2 : ℕ))) -
                    (p1.ofLp (1 : Fin (2 : ℕ)) - p0.ofLp (1 : Fin (2 : ℕ))) *
                      (p2.ofLp (0 : Fin (2 : ℕ)) - p0.ofLp (0 : Fin (2 : ℕ))) ≠
                  (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) →
                X = Y)
  (indep_of_det :
    ∀ (p0 p1 p2 : EuclideanSpace ℝ (Fin (2 : ℕ))),
      (p1.ofLp (0 : Fin (2 : ℕ)) - p0.ofLp (0 : Fin (2 : ℕ))) * (p2.ofLp (1 : Fin (2 : ℕ)) - p0.ofLp (1 : Fin (2 : ℕ))) -
            (p1.ofLp (1 : Fin (2 : ℕ)) - p0.ofLp (1 : Fin (2 : ℕ))) *
              (p2.ofLp (0 : Fin (2 : ℕ)) - p0.ofLp (0 : Fin (2 : ℕ))) ≠
          (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) →
        AffineIndependent ℝ ![p0, p1, p2])
  (apply_triangle :
    ∀ (X p0 p1 p2 : EuclideanSpace ℝ (Fin (2 : ℕ))) (c : Bool) (R2 : ℝ),
      dist X p0 ^ (2 : ℕ) = R2 →
        dist X p1 ^ (2 : ℕ) = R2 →
          dist X p2 ^ (2 : ℕ) = R2 →
            (p1.ofLp (0 : Fin (2 : ℕ)) - p0.ofLp (0 : Fin (2 : ℕ))) *
                    (p2.ofLp (1 : Fin (2 : ℕ)) - p0.ofLp (1 : Fin (2 : ℕ))) -
                  (p1.ofLp (1 : Fin (2 : ℕ)) - p0.ofLp (1 : Fin (2 : ℕ))) *
                    (p2.ofLp (0 : Fin (2 : ℕ)) - p0.ofLp (0 : Fin (2 : ℕ))) ≠
                (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) →
              color p0 = c → color p1 = c → color p2 = c → color X = c)
  (u_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (hu_vec : u_vec = P - O)
  (u0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (hu0 : u0 = P.ofLp (0 : Fin (2 : ℕ)) - O.ofLp (0 : Fin (2 : ℕ)))
  (u1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (hu1 : u1 = P.ofLp (1 : Fin (2 : ℕ)) - O.ofLp (1 : Fin (2 : ℕ)))
  (d2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (hd2 : d2 = u0 ^ (2 : ℕ) + u1 ^ (2 : ℕ))
  (hP0 : P.ofLp (0 : Fin (2 : ℕ)) = O.ofLp (0 : Fin (2 : ℕ)) + u0)
  (hP1 : P.ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + u1)
  (dPO : dist P O ^ (2 : ℕ) = d2)
  (dOP : dist O P ^ (2 : ℕ) = d2)
  (hd_pos : (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) < d2)
  (s3 : ℝ)
  (h_s3 : s3 = √(3 : ℝ))
  (hs3 : s3 * s3 = (3 : ℝ))
  (v0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (hv0 : v0 = u0 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) -
    u1 * s3 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (v1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (hv1 : v1 = u1 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) +
    u0 * s3 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))))
  (v_fun : Fin (2 : ℕ) → ℝ)
  (hv_fun : v_fun = fun (i : Fin (2 : ℕ)) => if i = (0 : Fin (2 : ℕ)) then v0 else v1)
  (v_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (hv_vec : v_vec = (WithLp.equiv (2 : ENNReal) (Fin (2 : ℕ) → ℝ)).symm v_fun)
  (A1 : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_A1 : A1 = O + v_vec)
  (hA1_0 : A1.ofLp (0 : Fin (2 : ℕ)) = O.ofLp (0 : Fin (2 : ℕ)) + v0)
  (hA1_1 : A1.ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + v1)
  (va0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_va0 : va0 = u0 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) +
    u1 * s3 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (va1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (h_va1 : va1 = u1 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) -
    u0 * s3 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))))
  (va_fun : Fin (2 : ℕ) → ℝ)
  (h_va_fun : va_fun = fun (i : Fin (2 : ℕ)) => if i = (0 : Fin (2 : ℕ)) then va0 else va1)
  (va_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_va_vec : va_vec = (WithLp.equiv (2 : ENNReal) (Fin (2 : ℕ) → ℝ)).symm va_fun)
  (A2 : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_A2 : A2 = O + va_vec)
  (hA2_0 : A2.ofLp (0 : Fin (2 : ℕ)) = O.ofLp (0 : Fin (2 : ℕ)) + va0)
  (hA2_1 : A2.ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + va1)
  (hv : v0 ^ (2 : ℕ) + v1 ^ (2 : ℕ) = d2)
  (hva : va0 ^ (2 : ℕ) + va1 ^ (2 : ℕ) = d2)
  (hinner : u0 * v0 + u1 * v1 = d2 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (hinner_a : u0 * va0 + u1 * va1 = d2 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (det1 :
    (A1.ofLp (0 : Fin (2 : ℕ)) - O.ofLp (0 : Fin (2 : ℕ))) * (A2.ofLp (1 : Fin (2 : ℕ)) - O.ofLp (1 : Fin (2 : ℕ))) -
        (A1.ofLp (1 : Fin (2 : ℕ)) - O.ofLp (1 : Fin (2 : ℕ))) * (A2.ofLp (0 : Fin (2 : ℕ)) - O.ofLp (0 : Fin (2 : ℕ))) ≠
      (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (dPA1 : dist P A1 ^ (2 : ℕ) = d2)
  (dPA2 : dist P A2 ^ (2 : ℕ) = d2)
  (v_star_0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (hv_star_0 : v_star_0 = if color A1 = false then v0 else va0)
  (v_star_1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (hv_star_1 : v_star_1 = if color A1 = false then v1 else va1)
  (v_star_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (hv_star_vec : v_star_vec = (WithLp.equiv (2 : ENNReal) (Fin (2 : ℕ) → ℝ)).symm fun (i : Fin (2 : ℕ)) =>
    if i = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1)
  (A : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_A : A = O + v_star_vec)
  (hA_0 : A.ofLp (0 : Fin (2 : ℕ)) = O.ofLp (0 : Fin (2 : ℕ)) + v_star_0)
  (hA_1 : A.ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + v_star_1) :
  color A = false :=
by
  cases hA1 : color A1 with
  | false =>
    have hv0_eq : v_star_0 = v0 := by
      rw [hv_star_0, hA1]
      simp
    have hv1_eq : v_star_1 = v1 := by
      rw [hv_star_1, hA1]
      simp
    have h_fun_eq : (fun (i : Fin (2 : ℕ)) => if i = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1) = v_fun := by
      rw [hv_fun]
      ext ⟨val, isLt⟩
      have h_cases : val = 0 ∨ val = 1 := by omega
      rcases h_cases with rfl | rfl
      .
        simp [hv0_eq]
      .
        simp [hv1_eq]
    have h_vec_eq : v_star_vec = v_vec := by
      rw [hv_star_vec, h_fun_eq, ← hv_vec]
    have h_A_eq : A = A1 := by
      rw [h_A, h_vec_eq, ← h_A1]
    rw [h_A_eq]
    exact hA1
  | true =>
    have h_va0_eq : v_star_0 = va0 := by
      rw [hv_star_0, hA1]
      simp
    have h_va1_eq : v_star_1 = va1 := by
      rw [hv_star_1, hA1]
      simp
    have h_va_fun_eq : (fun (i : Fin (2 : ℕ)) => if i = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1) = va_fun := by
      rw [h_va_fun]
      ext ⟨val, isLt⟩
      have h_cases : val = 0 ∨ val = 1 := by omega
      rcases h_cases with rfl | rfl
      .
        simp [h_va0_eq]
      .
        simp [h_va1_eq]
    have h_va_vec_eq : v_star_vec = va_vec := by
      rw [hv_star_vec, h_va_fun_eq, ← h_va_vec]
    have h_A_eq2 : A = A2 := by
      rw [h_A, h_va_vec_eq, ← h_A2]
    rw [h_A_eq2]
    cases hA2 : color A2 with
    | false => rfl
    | true =>
      have hP_true := apply_triangle P O A1 A2 true d2 dPO dPA1 dPA2 det1 hO hA1 hA2
      rw [hP] at hP_true
      contradiction


lemma putnam_2025_b1_0_0_12
  (P O : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (u_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (hu_vec : u_vec = P - O)
  (u1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (hu1 : u1 = P.ofLp (1 : Fin (2 : ℕ)) - O.ofLp (1 : Fin (2 : ℕ)))
  (v_star_0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (v_star_1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (v_star_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (hv_star_vec :
    v_star_vec =
      (WithLp.equiv (2 : ENNReal) (Fin (2 : ℕ) → ℝ)).symm fun (i : Fin (2 : ℕ)) =>
        if i = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1)
  (B : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (hB : B = O + u_vec - v_star_vec) :
  B.ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + u1 - v_star_1 :=
by
  have step2 : B.ofLp (1 : Fin (2 : ℕ)) = (O + u_vec - v_star_vec).ofLp (1 : Fin (2 : ℕ)) := by
    rw [hB]
  have step3 : (O + u_vec - v_star_vec).ofLp (1 : Fin (2 : ℕ)) =
    O.ofLp (1 : Fin (2 : ℕ)) + u_vec.ofLp (1 : Fin (2 : ℕ)) - v_star_vec.ofLp (1 : Fin (2 : ℕ)) := by
    rfl
  have step4 : u_vec.ofLp (1 : Fin (2 : ℕ)) = (P - O).ofLp (1 : Fin (2 : ℕ)) := by
    rw [hu_vec]
  have step5 : (P - O).ofLp (1 : Fin (2 : ℕ)) = P.ofLp (1 : Fin (2 : ℕ)) - O.ofLp (1 : Fin (2 : ℕ)) := by
    rfl
  have step6 : u_vec.ofLp (1 : Fin (2 : ℕ)) = u1 := by
    rw [step4, step5, ← hu1]
  have step7 : v_star_vec.ofLp (1 : Fin (2 : ℕ)) =
    if (1 : Fin (2 : ℕ)) = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1 := by
    rw [hv_star_vec]
    rfl
  have step9 : v_star_vec.ofLp (1 : Fin (2 : ℕ)) = v_star_1 := by
    rw [step7]
    rfl
  rw [step2, step3, step6, step9]


lemma putnam_2025_b1_0_0_16
  (O : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (u0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (u1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (v_star_0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (v_star_1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (K : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (hK : K = u0 * v_star_1 - u1 * v_star_0) :
  (O.ofLp (0 : Fin (2 : ℕ)) + v_star_0 - (O.ofLp (0 : Fin (2 : ℕ)) + u0)) *
        (O.ofLp (1 : Fin (2 : ℕ)) + v_star_1 - u1 - (O.ofLp (1 : Fin (2 : ℕ)) + u1)) -
      (O.ofLp (1 : Fin (2 : ℕ)) + v_star_1 - (O.ofLp (1 : Fin (2 : ℕ)) + u1)) *
        (O.ofLp (0 : Fin (2 : ℕ)) + v_star_0 - u0 - (O.ofLp (0 : Fin (2 : ℕ)) + u0)) =
    K :=
by
  rw [hK]
  ring


lemma putnam_2025_b1_0_0_24
  (O : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (u0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (u1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (d2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_d2 : d2 = u0 ^ (2 : ℕ) + u1 ^ (2 : ℕ))
  (v_star_0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (v_star_1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (hd2A : v_star_0 ^ (2 : ℕ) + v_star_1 ^ (2 : ℕ) = d2)
  (hdinner : u0 * v_star_0 + u1 * v_star_1 = d2 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))) :
  (O.ofLp (0 : Fin (2 : ℕ)) -
          (O.ofLp (0 : Fin (2 : ℕ)) + (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) * v_star_0 - u0)) ^
        (2 : ℕ) +
      (O.ofLp (1 : Fin (2 : ℕ)) -
          (O.ofLp (1 : Fin (2 : ℕ)) + (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) * v_star_1 - u1)) ^
        (2 : ℕ) =
    (3 : ℝ) * d2 :=
by
  calc
    (O.ofLp (0 : Fin (2 : ℕ)) -
          (O.ofLp (0 : Fin (2 : ℕ)) + (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) * v_star_0 - u0)) ^
        (2 : ℕ) +
      (O.ofLp (1 : Fin (2 : ℕ)) -
          (O.ofLp (1 : Fin (2 : ℕ)) + (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) * v_star_1 - u1)) ^
        (2 : ℕ)
      = (u0 ^ (2 : ℕ) + u1 ^ (2 : ℕ)) - 4 * (u0 * v_star_0 + u1 * v_star_1) + 4 * (v_star_0 ^ (2 : ℕ) + v_star_1 ^ (2 : ℕ)) := by ring
    _ = d2 - 4 * (u0 * v_star_0 + u1 * v_star_1) + 4 * (v_star_0 ^ (2 : ℕ) + v_star_1 ^ (2 : ℕ)) := by rw [← h_d2]
    _ = d2 - 4 * (d2 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))) + 4 * (v_star_0 ^ (2 : ℕ) + v_star_1 ^ (2 : ℕ)) := by rw [hdinner]
    _ = d2 - 4 * (d2 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))) + 4 * d2 := by rw [hd2A]
    _ = (3 : ℝ) * d2 := by ring


lemma putnam_2025_b1_0_0_25
  (O : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (u0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (u1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (d2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (v_star_0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (v_star_1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (h_d2 : d2 = u0 ^ (2 : ℕ) + u1 ^ (2 : ℕ))
  (hd2A : v_star_0 ^ (2 : ℕ) + v_star_1 ^ (2 : ℕ) = d2)
  (hdinner : u0 * v_star_0 + u1 * v_star_1 = d2 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))) :
  (O.ofLp (0 : Fin (2 : ℕ)) - (O.ofLp (0 : Fin (2 : ℕ)) + u0 + v_star_0)) ^ (2 : ℕ) +
      (O.ofLp (1 : Fin (2 : ℕ)) - (O.ofLp (1 : Fin (2 : ℕ)) + u1 + v_star_1)) ^ (2 : ℕ) =
    (3 : ℝ) * d2 :=
by
  have h1 : (O.ofLp (0 : Fin (2 : ℕ)) - (O.ofLp (0 : Fin (2 : ℕ)) + u0 + v_star_0)) ^ (2 : ℕ) +
        (O.ofLp (1 : Fin (2 : ℕ)) - (O.ofLp (1 : Fin (2 : ℕ)) + u1 + v_star_1)) ^ (2 : ℕ) =
      (u0 ^ (2 : ℕ) + u1 ^ (2 : ℕ)) + (v_star_0 ^ (2 : ℕ) + v_star_1 ^ (2 : ℕ)) +
      2 * (u0 * v_star_0 + u1 * v_star_1) := by ring
  rw [h1]
  rw [← h_d2]
  rw [hd2A]
  rw [hdinner]
  ring


lemma putnam_2025_b1_0_0_13
  (O : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (v_star_0 u0 K : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (u1 v_star_1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (hK : K = u0 * v_star_1 - u1 * v_star_0) :
  (O.ofLp (0 : Fin (2 : ℕ)) + v_star_0 - (O.ofLp (0 : Fin (2 : ℕ)) + u0)) *
        (O.ofLp (1 : Fin (2 : ℕ)) + u1 - v_star_1 - (O.ofLp (1 : Fin (2 : ℕ)) + u1)) -
      (O.ofLp (1 : Fin (2 : ℕ)) + v_star_1 - (O.ofLp (1 : Fin (2 : ℕ)) + u1)) *
        (O.ofLp (0 : Fin (2 : ℕ)) + u0 - v_star_0 - (O.ofLp (0 : Fin (2 : ℕ)) + u0)) =
    K :=
by
  have h1 : O.ofLp (0 : Fin (2 : ℕ)) + v_star_0 - (O.ofLp (0 : Fin (2 : ℕ)) + u0) = v_star_0 - u0 := by ring
  have h2 : O.ofLp (1 : Fin (2 : ℕ)) + u1 - v_star_1 - (O.ofLp (1 : Fin (2 : ℕ)) + u1) = -v_star_1 := by ring
  have h3 : O.ofLp (1 : Fin (2 : ℕ)) + v_star_1 - (O.ofLp (1 : Fin (2 : ℕ)) + u1) = v_star_1 - u1 := by ring
  have h4 : O.ofLp (0 : Fin (2 : ℕ)) + u0 - v_star_0 - (O.ofLp (0 : Fin (2 : ℕ)) + u0) = -v_star_0 := by ring
  rw [h1, h2, h3, h4]
  have h5 : (v_star_0 - u0) * (-v_star_1) - (v_star_1 - u1) * (-v_star_0) = u0 * v_star_1 - u1 * v_star_0 := by ring
  rw [h5, ← hK]


lemma putnam_2025_b1_0_0_15
  (P O : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (u_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (hu_vec : u_vec = P - O)
  (u1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (hu1 : u1 = P.ofLp (1 : Fin (2 : ℕ)) - O.ofLp (1 : Fin (2 : ℕ)))
  (v_star_0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (v_star_1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (v_star_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (hv_star_vec : v_star_vec = (WithLp.equiv (2 : ENNReal) (Fin (2 : ℕ) → ℝ)).symm fun (i : Fin (2 : ℕ)) =>
    if i = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1)
  (C : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (hC : C = O + v_star_vec - u_vec) :
  C.ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + v_star_1 - u1 :=
by
  have step2 : C.ofLp (1 : Fin (2 : ℕ)) = (O + v_star_vec - u_vec).ofLp (1 : Fin (2 : ℕ)) := by
    rw [hC]
  have step3 : (O + v_star_vec - u_vec).ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + v_star_vec.ofLp (1 : Fin (2 : ℕ)) - u_vec.ofLp (1 : Fin (2 : ℕ)) := by
    rfl
  have step4 : v_star_vec.ofLp (1 : Fin (2 : ℕ)) = if (1 : Fin (2 : ℕ)) = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1 := by
    rw [hv_star_vec]
    rfl
  have step5 : (if (1 : Fin (2 : ℕ)) = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1) = v_star_1 := by
    have h_neq : (1 : Fin (2 : ℕ)) ≠ (0 : Fin (2 : ℕ)) := by decide
    rw [if_neg h_neq]
  have step6 : u_vec.ofLp (1 : Fin (2 : ℕ)) = P.ofLp (1 : Fin (2 : ℕ)) - O.ofLp (1 : Fin (2 : ℕ)) := by
    rw [hu_vec]
    rfl
  have step7 : P.ofLp (1 : Fin (2 : ℕ)) - O.ofLp (1 : Fin (2 : ℕ)) = u1 := hu1.symm
  rw [step2, step3, step4, step5, step6, step7]


lemma putnam_2025_b1_0_0_19
  (P O : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (u_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_u_vec : u_vec = P - O)
  (u0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_u0 : u0 = P.ofLp (0 : Fin (2 : ℕ)) - O.ofLp (0 : Fin (2 : ℕ)))
  (v_star_0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (v_star_1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (v_star_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_v_star_vec : v_star_vec = (WithLp.equiv (2 : ENNReal) (Fin (2 : ℕ) → ℝ)).symm (fun (i : Fin (2 : ℕ)) => if i = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1))
  (F1 : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_F1 : F1 = O + (2 : ℝ) • u_vec - v_star_vec) :
  F1.ofLp (0 : Fin (2 : ℕ)) =
    O.ofLp (0 : Fin (2 : ℕ)) + (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) * u0 - v_star_0 :=
by
  rw [h_F1, h_u_vec, h_v_star_vec, h_u0]
  simp [Equiv.apply_symm_apply, smul_eq_mul] <;> try ring


lemma putnam_2025_b1_0_0_22
  (P O : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (u_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_u_vec : u_vec = P - O)
  (u1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (h_u1 : u1 = P.ofLp (1 : Fin (2 : ℕ)) - O.ofLp (1 : Fin (2 : ℕ)))
  (v_star_0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (v_star_1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (v_star_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_v_star_vec : v_star_vec = (WithLp.equiv (2 : ENNReal) (Fin (2 : ℕ) → ℝ)).symm fun (i : Fin (2 : ℕ)) => if i = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1)
  (G1 : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_G1 : G1 = O + (2 : ℝ) • v_star_vec - u_vec) :
  G1.ofLp (1 : Fin (2 : ℕ)) =
    O.ofLp (1 : Fin (2 : ℕ)) + (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) * v_star_1 - u1 :=
by
  have h_u : u_vec.ofLp (1 : Fin (2 : ℕ)) = u1 := by
    rw [h_u1, h_u_vec]
    rfl
  have h_v : v_star_vec.ofLp (1 : Fin (2 : ℕ)) = v_star_1 := by
    rw [h_v_star_vec]
    rfl
  rw [h_G1]
  have h_G1_eval : (O + (2 : ℝ) • v_star_vec - u_vec).ofLp (1 : Fin (2 : ℕ)) =
      O.ofLp (1 : Fin (2 : ℕ)) + (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) * v_star_vec.ofLp (1 : Fin (2 : ℕ)) - u_vec.ofLp (1 : Fin (2 : ℕ)) := by
    rfl
  rw [h_G1_eval, h_u, h_v]


lemma putnam_2025_b1_0_0_0
  (p0 p1 p2 : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (hdet :
    (p1.ofLp (0 : Fin (2 : ℕ)) - p0.ofLp (0 : Fin (2 : ℕ))) *
            (p2.ofLp (1 : Fin (2 : ℕ)) - p0.ofLp (1 : Fin (2 : ℕ))) -
          (p1.ofLp (1 : Fin (2 : ℕ)) - p0.ofLp (1 : Fin (2 : ℕ))) *
            (p2.ofLp (0 : Fin (2 : ℕ)) - p0.ofLp (0 : Fin (2 : ℕ))) ≠
      (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (w : Fin (Nat.succ (2 : ℕ)) → ℝ)
  (hw_sum : ∑ i : Fin (Nat.succ (2 : ℕ)), w i = (0 : ℝ))
  (hw_eq : (Finset.univ.weightedVSub ![p0, p1, p2]) w = (0 : EuclideanSpace ℝ (Fin (2 : ℕ)))) :
  (∑ i : Fin (3 : ℕ), w i • ![p0, p1, p2] i).ofLp (0 : Fin (2 : ℕ)) =
    WithLp.ofLp (0 : EuclideanSpace ℝ (Fin (2 : ℕ))) (0 : Fin (2 : ℕ)) :=
by
  have step9 : ∑ i : Fin (3 : ℕ), w i • ![p0, p1, p2] i = (0 : EuclideanSpace ℝ (Fin (2 : ℕ))) := by
    have hVP : (Finset.univ.weightedVSub ![p0, p1, p2]) w = (Finset.univ.weightedVSubOfPoint ![p0, p1, p2] (0 : EuclideanSpace ℝ (Fin (2 : ℕ)))) w := by
      unfold Finset.weightedVSub
      exact Finset.weightedVSubOfPoint_eq_of_sum_eq_zero Finset.univ w ![p0, p1, p2] hw_sum _ 0
    rw [hVP] at hw_eq
    simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero] at hw_eq
    exact hw_eq
  rw [step9]


lemma putnam_2025_b1_0_0_8
  (O : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (u0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (v0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (u1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (v1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (d2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_d2 : d2 = u0 ^ (2 : ℕ) + u1 ^ (2 : ℕ))
  (hv : v0 ^ (2 : ℕ) + v1 ^ (2 : ℕ) = d2)
  (hinner : u0 * v0 + u1 * v1 = d2 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))) :
  (O.ofLp (0 : Fin (2 : ℕ)) + u0 - (O.ofLp (0 : Fin (2 : ℕ)) + v0)) ^ (2 : ℕ) +
      (O.ofLp (1 : Fin (2 : ℕ)) + u1 - (O.ofLp (1 : Fin (2 : ℕ)) + v1)) ^ (2 : ℕ) =
    d2 :=
by
  have h1 : O.ofLp (0 : Fin (2 : ℕ)) + u0 - (O.ofLp (0 : Fin (2 : ℕ)) + v0) = u0 - v0 := by ring
  have h2 : O.ofLp (1 : Fin (2 : ℕ)) + u1 - (O.ofLp (1 : Fin (2 : ℕ)) + v1) = u1 - v1 := by ring
  rw [h1, h2]
  have h3 : (u0 - v0) ^ (2 : ℕ) + (u1 - v1) ^ (2 : ℕ) =
    (u0 ^ (2 : ℕ) + u1 ^ (2 : ℕ)) + (v0 ^ (2 : ℕ) + v1 ^ (2 : ℕ)) - 2 * (u0 * v0 + u1 * v1) := by ring
  rw [h3]
  have hd2_symm : u0 ^ (2 : ℕ) + u1 ^ (2 : ℕ) = d2 := h_d2.symm
  rw [hd2_symm]
  rw [hv]
  rw [hinner]
  ring


lemma putnam_2025_b1_0_0_11
  (P O : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (u_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_u_vec : u_vec = P - O)
  (u0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_u0 : u0 = P.ofLp (0 : Fin (2 : ℕ)) - O.ofLp (0 : Fin (2 : ℕ)))
  (v_star_0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (v_star_1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (v_star_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_v_star_vec : v_star_vec = (WithLp.equiv (2 : ENNReal) (Fin (2 : ℕ) → ℝ)).symm fun (i : Fin (2 : ℕ)) => if i = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1)
  (B : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_B : B = O + u_vec - v_star_vec) :
  B.ofLp (0 : Fin (2 : ℕ)) = O.ofLp (0 : Fin (2 : ℕ)) + u0 - v_star_0 :=
by
  have h3 : B.ofLp (0 : Fin (2 : ℕ)) = O.ofLp (0 : Fin (2 : ℕ)) + u_vec.ofLp (0 : Fin (2 : ℕ)) - v_star_vec.ofLp (0 : Fin (2 : ℕ)) := by
    rw [h_B]
    rfl
  have h1 : u_vec.ofLp (0 : Fin (2 : ℕ)) = u0 := by
    rw [h_u_vec]
    change P.ofLp (0 : Fin (2 : ℕ)) - O.ofLp (0 : Fin (2 : ℕ)) = u0
    exact h_u0.symm
  have h2 : v_star_vec.ofLp (0 : Fin (2 : ℕ)) = v_star_0 := by
    rw [h_v_star_vec]
    change (if (0 : Fin (2 : ℕ)) = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1) = v_star_0
    exact if_pos rfl
  rw [h3, h1, h2]


lemma putnam_2025_b1_0_0_14
  (P O : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (u_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_u_vec : u_vec = P - O)
  (u0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_u0 : u0 = P.ofLp (0 : Fin (2 : ℕ)) - O.ofLp (0 : Fin (2 : ℕ)))
  (v_star_0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (v_star_1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (v_star_vec : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_v_star_vec :
    v_star_vec =
      (WithLp.equiv (2 : ENNReal) (Fin (2 : ℕ) → ℝ)).symm fun (i : Fin (2 : ℕ)) =>
        if i = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1)
  (C : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (h_C : C = O + v_star_vec - u_vec) :
  C.ofLp (0 : Fin (2 : ℕ)) = O.ofLp (0 : Fin (2 : ℕ)) + v_star_0 - u0 :=
by
  have h2 : C.ofLp (0 : Fin (2 : ℕ)) = (O + v_star_vec - u_vec).ofLp (0 : Fin (2 : ℕ)) := by
    rw [h_C]
  have h4 : C.ofLp (0 : Fin (2 : ℕ)) = O.ofLp (0 : Fin (2 : ℕ)) + v_star_vec.ofLp (0 : Fin (2 : ℕ)) - u_vec.ofLp (0 : Fin (2 : ℕ)) := by
    calc C.ofLp (0 : Fin (2 : ℕ))
      _ = (O + v_star_vec - u_vec).ofLp (0 : Fin (2 : ℕ)) := h2
      _ = O.ofLp (0 : Fin (2 : ℕ)) + v_star_vec.ofLp (0 : Fin (2 : ℕ)) - u_vec.ofLp (0 : Fin (2 : ℕ)) := by rfl
  have h7 : u_vec.ofLp (0 : Fin (2 : ℕ)) = P.ofLp (0 : Fin (2 : ℕ)) - O.ofLp (0 : Fin (2 : ℕ)) := by
    rw [h_u_vec]
    rfl
  have h8 : P.ofLp (0 : Fin (2 : ℕ)) - O.ofLp (0 : Fin (2 : ℕ)) = u0 := h_u0.symm
  have h9 : u_vec.ofLp (0 : Fin (2 : ℕ)) = u0 := by
    calc u_vec.ofLp (0 : Fin (2 : ℕ))
      _ = P.ofLp (0 : Fin (2 : ℕ)) - O.ofLp (0 : Fin (2 : ℕ)) := h7
      _ = u0 := h8
  have h12 : v_star_vec.ofLp (0 : Fin (2 : ℕ)) = if (0 : Fin (2 : ℕ)) = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1 := by
    rw [h_v_star_vec]
    rfl
  have h15 : v_star_vec.ofLp (0 : Fin (2 : ℕ)) = v_star_0 := by
    calc v_star_vec.ofLp (0 : Fin (2 : ℕ))
      _ = if (0 : Fin (2 : ℕ)) = (0 : Fin (2 : ℕ)) then v_star_0 else v_star_1 := h12
      _ = v_star_0 := if_pos rfl
  have h17 : C.ofLp (0 : Fin (2 : ℕ)) = O.ofLp (0 : Fin (2 : ℕ)) + v_star_0 - u_vec.ofLp (0 : Fin (2 : ℕ)) := by
    rw [h4, h15]
  have h18 : C.ofLp (0 : Fin (2 : ℕ)) = O.ofLp (0 : Fin (2 : ℕ)) + v_star_0 - u0 := by
    rw [h17, h9]
  exact h18


lemma putnam_2025_b1_0_0_7
  (P O : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (u0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_u0 : u0 = P.ofLp (0 : Fin (2 : ℕ)) - O.ofLp (0 : Fin (2 : ℕ)))
  (u1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (h_u1 : u1 = P.ofLp (1 : Fin (2 : ℕ)) - O.ofLp (1 : Fin (2 : ℕ)))
  (d2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_d2 : d2 = u0 ^ (2 : ℕ) + u1 ^ (2 : ℕ))
  (hP0 : P.ofLp (0 : Fin (2 : ℕ)) = O.ofLp (0 : Fin (2 : ℕ)) + u0)
  (hP1 : P.ofLp (1 : Fin (2 : ℕ)) = O.ofLp (1 : Fin (2 : ℕ)) + u1)
  (dPO : dist P O ^ (2 : ℕ) = d2)
  (dOP : dist O P ^ (2 : ℕ) = d2)
  (hd_pos : (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) < d2)
  (s3 : ℝ)
  (h_s3 : s3 = √(3 : ℝ))
  (hs3 : s3 * s3 = (3 : ℝ))
  (v0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_v0 : v0 = u0 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) - u1 * s3 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (v1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (h_v1 : v1 = u1 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) + u0 * s3 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))))
  (va0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))
  (h_va0 : va0 = u0 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) + u1 * s3 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (va1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))
  (h_va1 : va1 = u1 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) - u0 * s3 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))))
  (hv : v0 ^ (2 : ℕ) + v1 ^ (2 : ℕ) = d2)
  (hva : va0 ^ (2 : ℕ) + va1 ^ (2 : ℕ) = d2)
  (hinner : u0 * v0 + u1 * v1 = d2 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))))
  (hinner_a : u0 * va0 + u1 * va1 = d2 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))) :
  (O.ofLp (0 : Fin (2 : ℕ)) + v0 - O.ofLp (0 : Fin (2 : ℕ))) *
        (O.ofLp (1 : Fin (2 : ℕ)) + va1 - O.ofLp (1 : Fin (2 : ℕ))) -
      (O.ofLp (1 : Fin (2 : ℕ)) + v1 - O.ofLp (1 : Fin (2 : ℕ))) *
        (O.ofLp (0 : Fin (2 : ℕ)) + va0 - O.ofLp (0 : Fin (2 : ℕ))) =
    -(d2 * s3 / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ)))) :=
by
  dsimp only at *
  have step2 : O.ofLp (0 : Fin (2 : ℕ)) + v0 - O.ofLp (0 : Fin (2 : ℕ)) = v0 := by ring
  have step3 : O.ofLp (1 : Fin (2 : ℕ)) + va1 - O.ofLp (1 : Fin (2 : ℕ)) = va1 := by ring
  have step4 : O.ofLp (1 : Fin (2 : ℕ)) + v1 - O.ofLp (1 : Fin (2 : ℕ)) = v1 := by ring
  have step5 : O.ofLp (0 : Fin (2 : ℕ)) + va0 - O.ofLp (0 : Fin (2 : ℕ)) = va0 := by ring
  rw [step2, step3, step4, step5]
  have step7_to_9 : v0 * va1 = u0 * u1 / 4 - u0 ^ (2 : ℕ) * s3 / 4 - u1 ^ (2 : ℕ) * s3 / 4 + u0 * u1 * s3 ^ (2 : ℕ) / 4 := by
    rw [h_v0, h_va1]
    ring
  rw [step7_to_9]
  have step10_to_12 : v1 * va0 = u0 * u1 / 4 + u1 ^ (2 : ℕ) * s3 / 4 + u0 ^ (2 : ℕ) * s3 / 4 + u0 * u1 * s3 ^ (2 : ℕ) / 4 := by
    rw [h_v1, h_va0]
    ring
  rw [step10_to_12]
  have step13_to_19 : (u0 * u1 / 4 - u0 ^ (2 : ℕ) * s3 / 4 - u1 ^ (2 : ℕ) * s3 / 4 + u0 * u1 * s3 ^ (2 : ℕ) / 4) -
      (u0 * u1 / 4 + u1 ^ (2 : ℕ) * s3 / 4 + u0 ^ (2 : ℕ) * s3 / 4 + u0 * u1 * s3 ^ (2 : ℕ) / 4) =
      - (u0 ^ (2 : ℕ) * s3) / 2 - (u1 ^ (2 : ℕ) * s3) / 2 := by ring
  rw [step13_to_19]
  have step20 : - (u0 ^ (2 : ℕ) * s3) / 2 - (u1 ^ (2 : ℕ) * s3) / 2 = - ((u0 ^ (2 : ℕ) + u1 ^ (2 : ℕ)) * s3 / 2) := by ring
  rw [step20]
  rw [← h_d2]


lemma putnam_2025_b1_0_0
  (color : EuclideanSpace ℝ (Fin (2 : ℕ)) → Bool)
  (h :
    ∀ (s : Simplex ℝ (EuclideanSpace ℝ (Fin (2 : ℕ))) (2 : ℕ)),
      (∀ (i j : Fin (3 : ℕ)), color (s.points i) = color (s.points j)) →
        color s.circumcenter = color (s.points (0 : Fin ((2 : ℕ) + (1 : ℕ)))))
  (h_not_const : ∀ (c : Bool), ∃ (P : EuclideanSpace ℝ (Fin (2 : ℕ))), color P ≠ c)
  (P O : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (hP : color P = false)
  (hO : color O = true)
  (h_diff : color P ≠ color O) :
  false = true :=
by
  have dist_sq_eq : ∀ (X Y : EuclideanSpace ℝ (Fin 2)),
      dist X Y ^ 2 = (X 0 - Y 0)^2 + (X 1 - Y 1)^2 := by
    intro X Y
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq]
    change (∑ i : Fin 2, ((X - Y) i) * ((X - Y) i)) = (X 0 - Y 0)^2 + (X 1 - Y 1)^2
    have hs : (∑ i : Fin 2, ((X - Y) i) * ((X - Y) i)) = ((X - Y) 0) * ((X - Y) 0) + ((X - Y) 1) * ((X - Y) 1) := by
      calc (∑ i : Fin 2, ((X - Y) i) * ((X - Y) i)) = ((X - Y) 0) * ((X - Y) 0) + ((X - Y) 1) * ((X - Y) 1) + 0 := by simp [Fin.sum_univ_succ]
        _ = ((X - Y) 0) * ((X - Y) 0) + ((X - Y) 1) * ((X - Y) 1) := by ring
    rw [hs]
    have h0 : (X - Y) 0 = X 0 - Y 0 := rfl
    have h1 : (X - Y) 1 = X 1 - Y 1 := rfl
    rw [h0, h1]
    ring
  have unique_point : ∀ (X Y p0 p1 p2 : EuclideanSpace ℝ (Fin 2)),
      dist X p1 ^ 2 = dist X p0 ^ 2 → dist X p2 ^ 2 = dist X p0 ^ 2 →
      dist Y p1 ^ 2 = dist Y p0 ^ 2 → dist Y p2 ^ 2 = dist Y p0 ^ 2 →
      (p1 0 - p0 0) * (p2 1 - p0 1) - (p1 1 - p0 1) * (p2 0 - p0 0) ≠ 0 →
      X = Y := by
    intro X Y p0 p1 p2 hX1 hX2 hY1 hY2 hdet
    have eq1 : (X 0 - Y 0) * (p1 0 - p0 0) + (X 1 - Y 1) * (p1 1 - p0 1) = 0 := by
      have h_diff : (dist X p1 ^ 2 - dist X p0 ^ 2) - (dist Y p1 ^ 2 - dist Y p0 ^ 2) = 0 := by linarith
      rw [dist_sq_eq X p1, dist_sq_eq X p0, dist_sq_eq Y p1, dist_sq_eq Y p0] at h_diff
      calc (X 0 - Y 0) * (p1 0 - p0 0) + (X 1 - Y 1) * (p1 1 - p0 1)
        _ = - ( ((X 0 - p1 0)^2 + (X 1 - p1 1)^2 - ((X 0 - p0 0)^2 + (X 1 - p0 1)^2)) -
                ((Y 0 - p1 0)^2 + (Y 1 - p1 1)^2 - ((Y 0 - p0 0)^2 + (Y 1 - p0 1)^2)) ) / 2 := by ring
        _ = - ( 0 ) / 2 := by rw [h_diff]
        _ = 0 := by ring
    have eq2 : (X 0 - Y 0) * (p2 0 - p0 0) + (X 1 - Y 1) * (p2 1 - p0 1) = 0 := by
      have h_diff : (dist X p2 ^ 2 - dist X p0 ^ 2) - (dist Y p2 ^ 2 - dist Y p0 ^ 2) = 0 := by linarith
      rw [dist_sq_eq X p2, dist_sq_eq X p0, dist_sq_eq Y p2, dist_sq_eq Y p0] at h_diff
      calc (X 0 - Y 0) * (p2 0 - p0 0) + (X 1 - Y 1) * (p2 1 - p0 1)
        _ = - ( ((X 0 - p2 0)^2 + (X 1 - p2 1)^2 - ((X 0 - p0 0)^2 + (X 1 - p0 1)^2)) -
                ((Y 0 - p2 0)^2 + (Y 1 - p2 1)^2 - ((Y 0 - p0 0)^2 + (Y 1 - p0 1)^2)) ) / 2 := by ring
        _ = - ( 0 ) / 2 := by rw [h_diff]
        _ = 0 := by ring
    have hY_eq : X 1 - Y 1 = 0 := by
      have h5 : (X 1 - Y 1) * ((p1 0 - p0 0) * (p2 1 - p0 1) - (p1 1 - p0 1) * (p2 0 - p0 0)) = 0 := by
        calc (X 1 - Y 1) * ((p1 0 - p0 0) * (p2 1 - p0 1) - (p1 1 - p0 1) * (p2 0 - p0 0))
          _ = ((X 0 - Y 0) * (p2 0 - p0 0) + (X 1 - Y 1) * (p2 1 - p0 1)) * (p1 0 - p0 0)
              - ((X 0 - Y 0) * (p1 0 - p0 0) + (X 1 - Y 1) * (p1 1 - p0 1)) * (p2 0 - p0 0) := by ring
          _ = 0 * (p1 0 - p0 0) - 0 * (p2 0 - p0 0) := by rw [eq2, eq1]
          _ = 0 := by ring
      cases mul_eq_zero.mp h5 with
      | inl hl => exact hl
      | inr hr => exact False.elim (hdet hr)
    have hX_eq : X 0 - Y 0 = 0 := by
      have h5 : (X 0 - Y 0) * ((p1 0 - p0 0) * (p2 1 - p0 1) - (p1 1 - p0 1) * (p2 0 - p0 0)) = 0 := by
        calc (X 0 - Y 0) * ((p1 0 - p0 0) * (p2 1 - p0 1) - (p1 1 - p0 1) * (p2 0 - p0 0))
          _ = ((X 0 - Y 0) * (p1 0 - p0 0) + (X 1 - Y 1) * (p1 1 - p0 1)) * (p2 1 - p0 1)
              - ((X 0 - Y 0) * (p2 0 - p0 0) + (X 1 - Y 1) * (p2 1 - p0 1)) * (p1 1 - p0 1) := by ring
          _ = 0 * (p2 1 - p0 1) - 0 * (p1 1 - p0 1) := by rw [eq1, eq2]
          _ = 0 := by ring
      cases mul_eq_zero.mp h5 with
      | inl hl => exact hl
      | inr hr => exact False.elim (hdet hr)
    ext i
    fin_cases i
    .
      exact eq_of_sub_eq_zero hX_eq
    .
      exact eq_of_sub_eq_zero hY_eq
  have indep_of_det : ∀ (p0 p1 p2 : EuclideanSpace ℝ (Fin 2)),
      (p1 0 - p0 0) * (p2 1 - p0 1) - (p1 1 - p0 1) * (p2 0 - p0 0) ≠ 0 →
      AffineIndependent ℝ (![p0, p1, p2] : Fin 3 → EuclideanSpace ℝ (Fin 2)) := by
    intro p0 p1 p2 hdet
    rw [affineIndependent_iff_of_fintype]
    intro w hw_sum hw_eq
    have h_0 : w 0 * p0 0 + w 1 * p1 0 + w 2 * p2 0 = 0 := by
      have h0 : (∑ i : Fin 3, w i • ![p0, p1, p2] i) 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := by

        apply putnam_2025_b1_0_0_0 p0 p1 p2 hdet w hw_sum hw_eq
      have hs : (∑ i : Fin 3, w i • ![p0, p1, p2] i) 0 = w 0 * p0 0 + w 1 * p1 0 + w 2 * p2 0 := by
        apply putnam_2025_b1_0_0_1 p0 p1 p2 w
      rw [hs] at h0
      exact h0
    have h_1 : w 0 * p0 1 + w 1 * p1 1 + w 2 * p2 1 = 0 := by
      have h1 : (∑ i : Fin 3, w i • ![p0, p1, p2] i) 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        apply putnam_2025_b1_0_0_2 p0 p1 p2 w hw_sum hw_eq
      have hs : (∑ i : Fin 3, w i • ![p0, p1, p2] i) 1 = w 0 * p0 1 + w 1 * p1 1 + w 2 * p2 1 := by
        apply putnam_2025_b1_0_0_3 p0 p1 p2 w
      rw [hs] at h1
      exact h1
    have hw_s : w 0 + w 1 + w 2 = 0 := by
      have hs : ∑ i : Fin 3, w i = w 0 + w 1 + w 2 := by simp [Fin.sum_univ_succ, add_assoc]
      rw [← hs, hw_sum]
    have hw1 : w 1 * ((p1 0 - p0 0) * (p2 1 - p0 1) - (p1 1 - p0 1) * (p2 0 - p0 0)) = 0 := by
      calc w 1 * ((p1 0 - p0 0) * (p2 1 - p0 1) - (p1 1 - p0 1) * (p2 0 - p0 0))
        _ = (w 0 * p0 0 + w 1 * p1 0 + w 2 * p2 0) * (p2 1 - p0 1)
          - (w 0 * p0 1 + w 1 * p1 1 + w 2 * p2 1) * (p2 0 - p0 0)
          + (w 0 + w 1 + w 2) * (p0 1 * p2 0 - p0 0 * p2 1) := by ring
        _ = 0 * (p2 1 - p0 1) - 0 * (p2 0 - p0 0) + 0 * (p0 1 * p2 0 - p0 0 * p2 1) := by rw [h_0, h_1, hw_s]
        _ = 0 := by ring
    have hw1_z : w 1 = 0 := by cases mul_eq_zero.mp hw1 with | inl a => exact a | inr b => exact False.elim (hdet b)
    have hw2 : w 2 * ((p1 0 - p0 0) * (p2 1 - p0 1) - (p1 1 - p0 1) * (p2 0 - p0 0)) = 0 := by
      calc w 2 * ((p1 0 - p0 0) * (p2 1 - p0 1) - (p1 1 - p0 1) * (p2 0 - p0 0))
        _ = (w 0 * p0 1 + w 1 * p1 1 + w 2 * p2 1) * (p1 0 - p0 0)
          - (w 0 * p0 0 + w 1 * p1 0 + w 2 * p2 0) * (p1 1 - p0 1)
          + (w 0 + w 1 + w 2) * (p0 0 * p1 1 - p0 1 * p1 0) := by ring
        _ = 0 * (p1 0 - p0 0) - 0 * (p1 1 - p0 1) + 0 * (p0 0 * p1 1 - p0 1 * p1 0) := by rw [h_1, h_0, hw_s]
        _ = 0 := by ring
    have hw2_z : w 2 = 0 := by cases mul_eq_zero.mp hw2 with | inl a => exact a | inr b => exact False.elim (hdet b)
    have hw0_z : w 0 = 0 := by linarith [hw_s, hw1_z, hw2_z]
    intro i
    fin_cases i
    .
      exact hw0_z
    .
      exact hw1_z
    .
      exact hw2_z
  have apply_triangle : ∀ (X p0 p1 p2 : EuclideanSpace ℝ (Fin 2)) (c : Bool) (R2 : ℝ),
      dist X p0 ^ 2 = R2 → dist X p1 ^ 2 = R2 → dist X p2 ^ 2 = R2 →
      (p1 0 - p0 0) * (p2 1 - p0 1) - (p1 1 - p0 1) * (p2 0 - p0 0) ≠ 0 →
      color p0 = c → color p1 = c → color p2 = c → color X = c := by
    intro X p0 p1 p2 c R2 hX0 hX1 hX2 hdet hc0 hc1 hc2
    let s : Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨![p0, p1, p2], indep_of_det p0 p1 p2 hdet⟩
    have hdC0 : dist s.circumcenter p0 = s.circumradius := by rw [dist_comm]; exact s.dist_circumcenter_eq_circumradius 0
    have hdC1 : dist s.circumcenter p1 = s.circumradius := by rw [dist_comm]; exact s.dist_circumcenter_eq_circumradius 1
    have hdC2 : dist s.circumcenter p2 = s.circumradius := by rw [dist_comm]; exact s.dist_circumcenter_eq_circumradius 2
    have hC1 : dist s.circumcenter p1 ^ 2 = dist s.circumcenter p0 ^ 2 := by rw [hdC1, hdC0]
    have hC2 : dist s.circumcenter p2 ^ 2 = dist s.circumcenter p0 ^ 2 := by rw [hdC2, hdC0]
    have hXr1 : dist X p1 ^ 2 = dist X p0 ^ 2 := by rw [hX1, hX0]
    have hXr2 : dist X p2 ^ 2 = dist X p0 ^ 2 := by rw [hX2, hX0]
    have h_eq : X = s.circumcenter := unique_point X s.circumcenter p0 p1 p2 hXr1 hXr2 hC1 hC2 hdet
    have h_color_all : ∀ i j : Fin 3, color (s.points i) = color (s.points j) := by
      intro i j
      have hi : color (s.points i) = c := by fin_cases i <;> assumption
      have hj : color (s.points j) = c := by fin_cases j <;> assumption
      rw [hi, hj]
    have h_cc := h s h_color_all
    have hs0 : color (s.points (0 : Fin 3)) = c := hc0
    rw [← h_eq] at h_cc
    rw [hs0] at h_cc
    exact h_cc
  let u_vec := P - O
  let u0 := P 0 - O 0
  let u1 := P 1 - O 1
  let d2 := u0^2 + u1^2
  have hP0 : P 0 = O 0 + u0 := by change P 0 = O 0 + (P 0 - O 0); ring
  have hP1 : P 1 = O 1 + u1 := by change P 1 = O 1 + (P 1 - O 1); ring
  have dPO : dist P O ^ 2 = d2 := by
    apply putnam_2025_b1_0_0_4 P O dist_sq_eq u0 (by rfl) u1 (by rfl) d2 (by rfl) hP0 hP1
  have dOP : dist O P ^ 2 = d2 := by rw [dist_comm]; exact dPO
  have hd_pos : 0 < d2 := by
    have h_ne : P ≠ O := by intro contra; rw [contra] at hP; rw [hP] at hO; contradiction
    have h_dist_pos : 0 < dist P O := dist_pos.mpr h_ne
    have h_sq_pos : 0 < dist P O ^ 2 := pow_pos h_dist_pos 2
    rw [dPO] at h_sq_pos
    exact h_sq_pos
  let s3 := Real.sqrt 3
  have hs3 : s3 * s3 = 3 := Real.mul_self_sqrt (by norm_num)
  let v0 := u0 / 2 - u1 * s3 / 2
  let v1 := u1 / 2 + u0 * s3 / 2
  let v_fun : Fin 2 → ℝ := fun i => if i = 0 then v0 else v1
  let v_vec : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm v_fun
  let A1 : EuclideanSpace ℝ (Fin 2) := O + v_vec
  have hA1_0 : A1 0 = O 0 + v0 := by change O 0 + (if (0:Fin 2) = 0 then v0 else v1) = _; simp
  have hA1_1 : A1 1 = O 1 + v1 := by change O 1 + (if (1:Fin 2) = 0 then v0 else v1) = _; simp
  let va0 := u0 / 2 + u1 * s3 / 2
  let va1 := u1 / 2 - u0 * s3 / 2
  let va_fun : Fin 2 → ℝ := fun i => if i = 0 then va0 else va1
  let va_vec : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm va_fun
  let A2 : EuclideanSpace ℝ (Fin 2) := O + va_vec
  have hA2_0 : A2 0 = O 0 + va0 := by change O 0 + (if (0:Fin 2) = 0 then va0 else va1) = _; simp
  have hA2_1 : A2 1 = O 1 + va1 := by change O 1 + (if (1:Fin 2) = 0 then va0 else va1) = _; simp
  have hv : v0^2 + v1^2 = d2 := by
    calc v0^2 + v1^2 = (u0 / 2 - u1 * s3 / 2)^2 + (u1 / 2 + u0 * s3 / 2)^2 := rfl
      _ = (u0^2 + u1^2)/4 + (u0^2 + u1^2) * (s3 * s3) / 4 := by ring
      _ = (u0^2 + u1^2)/4 + (u0^2 + u1^2) * 3 / 4 := by rw [hs3]
      _ = u0^2 + u1^2 := by ring
      _ = d2 := rfl
  have hva : va0^2 + va1^2 = d2 := by
    calc va0^2 + va1^2 = (u0 / 2 + u1 * s3 / 2)^2 + (u1 / 2 - u0 * s3 / 2)^2 := rfl
      _ = (u0^2 + u1^2)/4 + (u0^2 + u1^2) * (s3 * s3) / 4 := by ring
      _ = (u0^2 + u1^2)/4 + (u0^2 + u1^2) * 3 / 4 := by rw [hs3]
      _ = u0^2 + u1^2 := by ring
      _ = d2 := rfl
  have hinner : u0 * v0 + u1 * v1 = d2 / 2 := by
    apply putnam_2025_b1_0_0_5 u0 u1 d2 (by rfl) s3 (by rfl) hs3 v0 (by rfl) v1 (by rfl)
  have hinner_a : u0 * va0 + u1 * va1 = d2 / 2 := by
    apply putnam_2025_b1_0_0_6 u0 u1 d2 (by rfl) s3 (by rfl) hs3 va0 (by rfl) va1 (by rfl)
  have det1 : (A1 0 - O 0) * (A2 1 - O 1) - (A1 1 - O 1) * (A2 0 - O 0) ≠ 0 := by
    rw [hA1_0, hA1_1, hA2_0, hA2_1]
    have h_id : (O 0 + v0 - O 0) * (O 1 + va1 - O 1) - (O 1 + v1 - O 1) * (O 0 + va0 - O 0) = - (d2 * s3 / 2) := by
      apply putnam_2025_b1_0_0_7 P O u0 (by rfl) u1 (by rfl) d2 (by rfl) hP0 hP1 dPO dOP hd_pos s3 (by rfl) hs3
        v0 (by rfl) v1 (by rfl) va0 (by rfl) va1 (by rfl) hv hva hinner hinner_a
    rw [h_id]
    have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith [hd_pos, hs3_pos]
  have dPA1 : dist P A1 ^ 2 = d2 := by
    rw [dist_sq_eq]
    rw [hP0, hP1, hA1_0, hA1_1]
    apply putnam_2025_b1_0_0_8 O u0 v0 u1 v1 d2 (by rfl) hv hinner
  have dPA2 : dist P A2 ^ 2 = d2 := by
    rw [dist_sq_eq]
    rw [hP0, hP1, hA2_0, hA2_1]
    apply putnam_2025_b1_0_0_9 O u0 u1 va0 va1 d2 (by rfl) hva hinner_a
  let v_star_0 := if color A1 = false then v0 else va0
  let v_star_1 := if color A1 = false then v1 else va1
  let v_star_vec : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i => if i = 0 then v_star_0 else v_star_1)
  let A : EuclideanSpace ℝ (Fin 2) := O + v_star_vec
  have hA_0 : A 0 = O 0 + v_star_0 := by change O 0 + (if (0:Fin 2) = 0 then v_star_0 else v_star_1) = _; simp
  have hA_1 : A 1 = O 1 + v_star_1 := by change O 1 + (if (1:Fin 2) = 0 then v_star_0 else v_star_1) = _; simp
  have cA : color A = false := by
    exact putnam_2025_b1_0_0_10 color h h_not_const P O hP hO h_diff dist_sq_eq unique_point indep_of_det apply_triangle u_vec rfl u0 rfl u1 rfl d2 rfl hP0 hP1 dPO dOP hd_pos s3 rfl hs3 v0 rfl v1 rfl v_fun rfl v_vec rfl A1 rfl hA1_0 hA1_1 va0 rfl va1 rfl va_fun rfl va_vec rfl A2 rfl hA2_0 hA2_1 hv hva hinner hinner_a det1 dPA1 dPA2 v_star_0 rfl v_star_1 rfl v_star_vec rfl A rfl hA_0 hA_1
  have hd2A : v_star_0^2 + v_star_1^2 = d2 := by
    by_cases h : color A1 = false
    .
      simp_rw [v_star_0, v_star_1]; simp [h]; exact hv
    .
      simp_rw [v_star_0, v_star_1]; simp [h]; exact hva
  have hdinner : u0 * v_star_0 + u1 * v_star_1 = d2 / 2 := by
    by_cases h : color A1 = false
    .
      simp_rw [v_star_0, v_star_1]; simp [h]; exact hinner
    .
      simp_rw [v_star_0, v_star_1]; simp [h]; exact hinner_a
  have dAO : dist A O ^ 2 = d2 := by
    rw [dist_sq_eq, hA_0, hA_1]
    calc (O 0 + v_star_0 - O 0)^2 + (O 1 + v_star_1 - O 1)^2 = v_star_0^2 + v_star_1^2 := by ring
      _ = d2 := hd2A
  have dOA : dist O A ^ 2 = d2 := by rw [dist_comm]; exact dAO
  let K := u0 * v_star_1 - u1 * v_star_0
  have hK_sq : K^2 = 3 * d2^2 / 4 := by
    calc K^2 = (u0 * v_star_1 - u1 * v_star_0)^2 := rfl
      _ = (u0^2 + u1^2) * (v_star_0^2 + v_star_1^2) - (u0 * v_star_0 + u1 * v_star_1)^2 := by ring
      _ = d2 * d2 - (d2 / 2)^2 := by
        have hd2_eq : u0^2 + u1^2 = d2 := rfl
        rw [hd2_eq, hd2A, hdinner]
      _ = 3 * d2^2 / 4 := by ring
  have hK_nz : K ≠ 0 := by
    intro hK
    have contra : K^2 = 0 := by rw [hK]; ring
    rw [contra] at hK_sq
    have h_pos : 0 < 3 * d2^2 / 4 := by positivity
    linarith [hK_sq, h_pos]
  let B : EuclideanSpace ℝ (Fin 2) := O + u_vec - v_star_vec
  have hB_0 : B 0 = O 0 + u0 - v_star_0 := by
    exact putnam_2025_b1_0_0_11 P O u_vec rfl u0 rfl v_star_0 v_star_1 v_star_vec rfl B rfl
  have hB_1 : B 1 = O 1 + u1 - v_star_1 := by
    exact putnam_2025_b1_0_0_12 P O u_vec rfl u1 rfl v_star_0 v_star_1 v_star_vec rfl B rfl
  have detB : (A 0 - P 0) * (B 1 - P 1) - (A 1 - P 1) * (B 0 - P 0) ≠ 0 := by
    rw [hA_0, hA_1, hB_0, hB_1, hP0, hP1]
    have hd : (O 0 + v_star_0 - (O 0 + u0)) * (O 1 + u1 - v_star_1 - (O 1 + u1)) - (O 1 + v_star_1 - (O 1 + u1)) * (O 0 + u0 - v_star_0 - (O 0 + u0)) = K := by
      exact putnam_2025_b1_0_0_13 O v_star_0 u0 K u1 v_star_1 rfl
    rw [hd]
    exact hK_nz
  have dOB : dist O B ^ 2 = d2 := by
    rw [dist_sq_eq, hB_0, hB_1]
    calc (O 0 - (O 0 + u0 - v_star_0))^2 + (O 1 - (O 1 + u1 - v_star_1))^2
      _ = u0^2 + u1^2 - 2*(u0*v_star_0 + u1*v_star_1) + (v_star_0^2 + v_star_1^2) := by ring
      _ = d2 - 2*(d2/2) + d2 := by
        have hd2_eq : u0^2 + u1^2 = d2 := rfl; rw [hd2_eq, hdinner, hd2A]
      _ = d2 := by ring
  have cB : color B = true := by
    cases hB : color B
    .
      have hcO := apply_triangle O P A B false d2 dOP dOA dOB detB hP cA hB
      rw [hcO] at hO; contradiction
    .
      rfl
  have dPB : dist P B ^ 2 = d2 := by
    rw [dist_sq_eq, hP0, hP1, hB_0, hB_1]
    calc (O 0 + u0 - (O 0 + u0 - v_star_0))^2 + (O 1 + u1 - (O 1 + u1 - v_star_1))^2
      _ = v_star_0^2 + v_star_1^2 := by ring
      _ = d2 := hd2A
  let C : EuclideanSpace ℝ (Fin 2) := O + v_star_vec - u_vec
  have hC_0 : C 0 = O 0 + v_star_0 - u0 := by
    apply putnam_2025_b1_0_0_14 P O u_vec rfl u0 rfl v_star_0 v_star_1 v_star_vec rfl C rfl
  have hC_1 : C 1 = O 1 + v_star_1 - u1 := by
    apply putnam_2025_b1_0_0_15 P O u_vec rfl u1 rfl v_star_0 v_star_1 v_star_vec rfl C rfl
  have detC : (A 0 - P 0) * (C 1 - P 1) - (A 1 - P 1) * (C 0 - P 0) ≠ 0 := by
    rw [hA_0, hA_1, hC_0, hC_1, hP0, hP1]
    have hd : (O 0 + v_star_0 - (O 0 + u0)) * (O 1 + v_star_1 - u1 - (O 1 + u1)) - (O 1 + v_star_1 - (O 1 + u1)) * (O 0 + v_star_0 - u0 - (O 0 + u0)) = K := by
      apply putnam_2025_b1_0_0_16 O u0 u1 v_star_0 v_star_1 K rfl
    rw [hd]
    exact hK_nz
  have dOC : dist O C ^ 2 = d2 := by
    rw [dist_sq_eq, hC_0, hC_1]
    calc (O 0 - (O 0 + v_star_0 - u0))^2 + (O 1 - (O 1 + v_star_1 - u1))^2
      _ = u0^2 + u1^2 - 2*(u0*v_star_0 + u1*v_star_1) + (v_star_0^2 + v_star_1^2) := by ring
      _ = d2 - 2*(d2/2) + d2 := by
        have hd2_eq : u0^2 + u1^2 = d2 := rfl; rw [hd2_eq, hdinner, hd2A]
      _ = d2 := by ring
  have cC : color C = true := by
    cases hC : color C
    .
      have hcO := apply_triangle O P A C false d2 dOP dOA dOC detC hP cA hC
      rw [hcO] at hO; contradiction
    .
      rfl
  let G3 : EuclideanSpace ℝ (Fin 2) := O + u_vec + v_star_vec
  have hG3_0 : G3 0 = O 0 + u0 + v_star_0 := by
    exact putnam_2025_b1_0_0_17 P O u_vec rfl u0 rfl v_star_0 v_star_1 v_star_vec rfl G3 rfl
  have hG3_1 : G3 1 = O 1 + u1 + v_star_1 := by
    exact putnam_2025_b1_0_0_18 P O u_vec rfl u1 rfl v_star_0 v_star_1 v_star_vec rfl G3 rfl
  have detG3 : (B 0 - O 0) * (G3 1 - O 1) - (B 1 - O 1) * (G3 0 - O 0) ≠ 0 := by
    rw [hB_0, hB_1, hG3_0, hG3_1]
    have hd : (O 0 + u0 - v_star_0 - O 0) * (O 1 + u1 + v_star_1 - O 1) - (O 1 + u1 - v_star_1 - O 1) * (O 0 + u0 + v_star_0 - O 0) = 2 * K := by ring
    rw [hd]
    intro hh
    have : K = 0 := by linarith [hh]
    exact hK_nz this
  have dPG3 : dist P G3 ^ 2 = d2 := by
    rw [dist_sq_eq, hP0, hP1, hG3_0, hG3_1]
    calc (O 0 + u0 - (O 0 + u0 + v_star_0))^2 + (O 1 + u1 - (O 1 + u1 + v_star_1))^2
      _ = v_star_0^2 + v_star_1^2 := by ring
      _ = d2 := hd2A
  have cG3 : color G3 = false := by
    cases hG3 : color G3
    .
      rfl
    .
      have hcP := apply_triangle P O B G3 true d2 dPO dPB dPG3 detG3 hO cB hG3
      rw [hcP] at hP; contradiction
  let F1 : EuclideanSpace ℝ (Fin 2) := O + (2:ℝ) • u_vec - v_star_vec
  have hF1_0 : F1 0 = O 0 + 2*u0 - v_star_0 := by
    exact putnam_2025_b1_0_0_19 P O u_vec rfl u0 rfl v_star_0 v_star_1 v_star_vec rfl F1 rfl
  have hF1_1 : F1 1 = O 1 + 2*u1 - v_star_1 := by
    exact putnam_2025_b1_0_0_20 P O u_vec rfl u1 rfl v_star_0 v_star_1 v_star_vec rfl F1 rfl
  have detF1 : (B 0 - O 0) * (F1 1 - O 1) - (B 1 - O 1) * (F1 0 - O 0) ≠ 0 := by
    rw [hB_0, hB_1, hF1_0, hF1_1]
    have hd : (O 0 + u0 - v_star_0 - O 0) * (O 1 + 2*u1 - v_star_1 - O 1) - (O 1 + u1 - v_star_1 - O 1) * (O 0 + 2*u0 - v_star_0 - O 0) = K := by ring
    rw [hd]
    exact hK_nz
  have dPF1 : dist P F1 ^ 2 = d2 := by
    rw [dist_sq_eq, hP0, hP1, hF1_0, hF1_1]
    calc (O 0 + u0 - (O 0 + 2*u0 - v_star_0))^2 + (O 1 + u1 - (O 1 + 2*u1 - v_star_1))^2
      _ = u0^2 + u1^2 - 2*(u0*v_star_0 + u1*v_star_1) + (v_star_0^2 + v_star_1^2) := by ring
      _ = d2 - 2*(d2/2) + d2 := by
        have hd2_eq : u0^2 + u1^2 = d2 := rfl; rw [hd2_eq, hdinner, hd2A]
      _ = d2 := by ring
  have cF1 : color F1 = false := by
    cases hF1 : color F1
    .
      rfl
    .
      have hcP := apply_triangle P O B F1 true d2 dPO dPB dPF1 detF1 hO cB hF1
      rw [hcP] at hP; contradiction
  let G1 : EuclideanSpace ℝ (Fin 2) := O + (2:ℝ) • v_star_vec - u_vec
  have hG1_0 : G1 0 = O 0 + 2*v_star_0 - u0 := by exact putnam_2025_b1_0_0_21 P O u_vec rfl u0 rfl v_star_0 v_star_1 v_star_vec rfl G1 rfl
  have hG1_1 : G1 1 = O 1 + 2*v_star_1 - u1 := by exact putnam_2025_b1_0_0_22 P O u_vec rfl u1 rfl v_star_0 v_star_1 v_star_vec rfl G1 rfl
  have detG1 : (C 0 - A 0) * (G1 1 - A 1) - (C 1 - A 1) * (G1 0 - A 0) ≠ 0 := by
    rw [hC_0, hC_1, hA_0, hA_1, hG1_0, hG1_1]
    have hd : (O 0 + v_star_0 - u0 - (O 0 + v_star_0)) * (O 1 + 2*v_star_1 - u1 - (O 1 + v_star_1)) - (O 1 + v_star_1 - u1 - (O 1 + v_star_1)) * (O 0 + 2*v_star_0 - u0 - (O 0 + v_star_0)) = - K := by ring
    rw [hd]
    intro hh
    have : K = 0 := by linarith [hh]
    exact hK_nz this
  have dAC : dist A C ^ 2 = d2 := by
    rw [dist_sq_eq, hA_0, hA_1, hC_0, hC_1]
    calc (O 0 + v_star_0 - (O 0 + v_star_0 - u0))^2 + (O 1 + v_star_1 - (O 1 + v_star_1 - u1))^2
      _ = u0^2 + u1^2 := by ring
      _ = d2 := rfl
  have dAG1 : dist A G1 ^ 2 = d2 := by
    rw [dist_sq_eq, hA_0, hA_1, hG1_0, hG1_1]
    calc (O 0 + v_star_0 - (O 0 + 2*v_star_0 - u0))^2 + (O 1 + v_star_1 - (O 1 + 2*v_star_1 - u1))^2
      _ = u0^2 + u1^2 - 2*(u0*v_star_0 + u1*v_star_1) + (v_star_0^2 + v_star_1^2) := by ring
      _ = d2 - 2*(d2/2) + d2 := by
        have hd2_eq : u0^2 + u1^2 = d2 := rfl; rw [hd2_eq, hdinner, hd2A]
      _ = d2 := by ring
  have cG1 : color G1 = false := by
    cases hG1 : color G1
    .
      rfl
    .
      exact putnam_2025_b1_0_0_23 color h h_not_const P O hP hO h_diff dist_sq_eq unique_point indep_of_det apply_triangle u_vec rfl u0 rfl u1 rfl d2 rfl hP0 hP1 dPO dOP hd_pos s3 rfl hs3 v0 rfl v1 rfl v_fun rfl v_vec rfl A1 rfl hA1_0 hA1_1 va0 rfl va1 rfl va_fun rfl va_vec rfl A2 rfl hA2_0 hA2_1 hv hva hinner hinner_a det1 dPA1 dPA2 v_star_0 rfl v_star_1 rfl v_star_vec rfl A rfl hA_0 hA_1 cA hd2A hdinner dAO dOA K rfl hK_sq hK_nz B rfl hB_0 hB_1 detB dOB cB dPB C rfl hC_0 hC_1 detC dOC cC G3 rfl hG3_0 hG3_1 detG3 dPG3 cG3 F1 rfl hF1_0 hF1_1 detF1 dPF1 cF1 G1 rfl hG1_0 hG1_1 detG1 dAC dAG1 hG1
  have det_final : (G3 0 - G1 0) * (F1 1 - G1 1) - (G3 1 - G1 1) * (F1 0 - G1 0) ≠ 0 := by
    rw [hG3_0, hG3_1, hG1_0, hG1_1, hF1_0, hF1_1]
    have hd : (O 0 + u0 + v_star_0 - (O 0 + 2*v_star_0 - u0)) * (O 1 + 2*u1 - v_star_1 - (O 1 + 2*v_star_1 - u1)) - (O 1 + u1 + v_star_1 - (O 1 + 2*v_star_1 - u1)) * (O 0 + 2*u0 - v_star_0 - (O 0 + 2*v_star_0 - u0)) = -3 * K := by ring
    rw [hd]
    intro hh
    have : K = 0 := by linarith [hh]
    exact hK_nz this
  have dOG1 : dist O G1 ^ 2 = 3 * d2 := by
    rw [dist_sq_eq, hG1_0, hG1_1]
    exact putnam_2025_b1_0_0_24 O u0 u1 d2 rfl v_star_0 v_star_1 hd2A hdinner
  have dOG3 : dist O G3 ^ 2 = 3 * d2 := by
    rw [dist_sq_eq, hG3_0, hG3_1]
    exact putnam_2025_b1_0_0_25 O u0 u1 d2 v_star_0 v_star_1 rfl hd2A hdinner
  have dOF1 : dist O F1 ^ 2 = 3 * d2 := by
    rw [dist_sq_eq, hF1_0, hF1_1]
    exact putnam_2025_b1_0_0_26 O u0 u1 d2 v_star_0 v_star_1 rfl hd2A hdinner
  have cO_false := apply_triangle O G1 G3 F1 false (3 * d2) dOG1 dOG3 dOF1 det_final cG1 cG3 cF1
  rw [cO_false] at hO
  contradiction


lemma putnam_2025_b1_0
  (color : EuclideanSpace ℝ (Fin (2 : ℕ)) → Bool)
  (h :
    ∀ (s : Simplex ℝ (EuclideanSpace ℝ (Fin (2 : ℕ))) (2 : ℕ)),
      (∀ (i j : Fin (3 : ℕ)), color (s.points i) = color (s.points j)) →
        color s.circumcenter = color (s.points (0 : Fin ((2 : ℕ) + (1 : ℕ)))))
  (h_not_const : ∀ (c : Bool), ∃ (P : EuclideanSpace ℝ (Fin (2 : ℕ))), color P ≠ c)
  (P O : EuclideanSpace ℝ (Fin (2 : ℕ)))
  (hP : color P = false)
  (hO : color O = true) :
  color P = color O :=
by
  exfalso
  have h_diff : color P ≠ color O := by
    rw [hP, hO]
    exact Bool.false_ne_true
  have h_geometric_impossibility : False := by
    have h_eval_collapse : false = true := by
      exact putnam_2025_b1_0_0 color h h_not_const P O hP hO h_diff
    exact Bool.false_ne_true h_eval_collapse
  exact False.elim h_geometric_impossibility


theorem putnam_2025_b1
    (color : EuclideanSpace ℝ (Fin 2) → Bool)
    (h : ∀ (s : Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2),
      (∀ i j : Fin 3, color (s.points i) = color (s.points j)) →
      color s.circumcenter = color (s.points 0)) :
    ∃ c : Bool, ∀ P : EuclideanSpace ℝ (Fin 2), color P = c := by
  by_contra h_not_const
  push_neg at h_not_const
  obtain ⟨P, hP⟩ := h_not_const true
  obtain ⟨O, hO⟩ := h_not_const false
  simp only [Bool.not_eq_true] at hP
  simp only [Bool.not_eq_false] at hO
  have h_eq : color P = color O := by exact putnam_2025_b1_0 color h h_not_const P O hP hO
  rw [hP] at h_eq
  rw [hO] at h_eq
  contradiction

#print axioms putnam_2025_b1
