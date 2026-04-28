import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 0
open Classical Set Real

lemma putnam_2025_a2_1 (a' : ℝ)
  (ha' : a' ∈ ({a : ℝ | ∀ x ∈ Icc (0 : ℝ) Real.pi, a * x * (Real.pi - x) ≤ sin x} : Set ℝ))
  (h_contra : (1 : ℝ) / Real.pi < a')
  (ha_pos : (0 : ℝ) < a') :
  (1 : ℝ) < a' * Real.pi := by
  have h_pi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have h_mult : (1 : ℝ) / Real.pi * Real.pi < a' * Real.pi := mul_lt_mul_of_pos_right h_contra h_pi_pos
  have h_pi_ne_zero : Real.pi ≠ 0 := ne_of_gt h_pi_pos
  have h_ident : (1 : ℝ) / Real.pi * Real.pi = 1 := div_mul_cancel₀ (1 : ℝ) h_pi_ne_zero
  rw [h_ident] at h_mult
  exact h_mult

lemma putnam_2025_a2_3 (a' : ℝ) (ha_pos : (0 : ℝ) < a') (x : ℝ)
  (h_x : x = min (Real.pi / (2 : ℝ)) ((a' * Real.pi - (1 : ℝ)) / ((2 : ℝ) * a')))
  (hx_le_right : x ≤ (a' * Real.pi - (1 : ℝ)) / ((2 : ℝ) * a')) :
  a' * x ≤ a' * ((a' * Real.pi - (1 : ℝ)) / ((2 : ℝ) * a')) := by
  exact mul_le_mul_of_nonneg_left hx_le_right (le_of_lt ha_pos)

lemma putnam_2025_a2_2 (a' : ℝ)
  (h_contra : (1 : ℝ) / Real.pi < a')
  (ha_pos : (0 : ℝ) < a')
  (h_diff : (1 : ℝ) < a' * Real.pi)
  (x : ℝ)
  (hx : x = min (Real.pi / (2 : ℝ)) ((a' * Real.pi - (1 : ℝ)) / ((2 : ℝ) * a')))
  (hx_pos : (0 : ℝ) < x)
  (hx_le_pi : x ≤ Real.pi)
  (hx_cond : x ∈ (Icc (0 : ℝ) Real.pi : Set ℝ))
  (h_eval : a' * x * (Real.pi - x) ≤ sin x)
  (h_sin_le : sin x ≤ x)
  (h_bound : a' * x * (Real.pi - x) ≤ x) :
  a' * (Real.pi - x) ≤ (1 : ℝ) :=
by
  have h1 : (a' * (Real.pi - x) - (1 : ℝ)) * x ≤ 0 := by
    calc
      (a' * (Real.pi - x) - (1 : ℝ)) * x = a' * x * (Real.pi - x) - x := by ring
      _ ≤ 0 := by linarith [h_bound]
  nlinarith [h1, hx_pos]

lemma putnam_2025_a2_4 (a' : ℝ) (ha_pos : (0 : ℝ) < a') :
  a' * (a' * Real.pi - (1 : ℝ)) / ((2 : ℝ) * a') = a' * (a' * Real.pi - (1 : ℝ)) / (a' * (2 : ℝ)) := by
  rw [mul_comm (2 : ℝ) a']

lemma putnam_2025_a2_0_0_2_0 (y : ℝ) (hy : y ∈ (Icc (0 : ℝ) (Real.pi / (2 : ℝ)) : Set ℝ))
  (f : ℝ → ℝ) (h_f : f = fun (x : ℝ) => sin x - x + (1 : ℝ) / Real.pi * (x * x))
  (f' : ℝ → ℝ) (h_f' : f' = fun (x : ℝ) => cos x - (1 : ℝ) + (1 : ℝ) / Real.pi * (x + x))
  (h_f0 : f (0 : ℝ) = (0 : ℝ))
  (hy0 : (0 : ℝ) ≤ y)
  (hypi : y ≤ Real.pi / (2 : ℝ))
  (hy_pos : (0 : ℝ) < y)
  (h_cont : ContinuousOn f ((Icc (0 : ℝ) y) : Set ℝ))
  (h_diff : ∀ x ∈ ((Ioo (0 : ℝ) y) : Set ℝ), HasDerivAt f (f' x) x)
  (c : ℝ)
  (hc : c ∈ ((Ioo (0 : ℝ) y) : Set ℝ))
  (hc_eq : f' c = (f y - f (0 : ℝ)) / y)
  (hc_pos : (0 : ℝ) < c)
  (hc_lt_y : c < y)
  (hc_lt_pi : c < Real.pi / (2 : ℝ))
  (hc_nonneg : (0 : ℝ) ≤ c)
  (hc_le_pi : c ≤ Real.pi / (2 : ℝ))
  (hc_mem : c ∈ ((Icc (0 : ℝ) (Real.pi / (2 : ℝ))) : Set ℝ))
  (h_fpc : (0 : ℝ) ≤ f' c)
  (sub_zero_y : y - (0 : ℝ) = y)
  (h_prod : (0 : ℝ) ≤ f' c * y) :
  (0 : ℝ) ≤ f y - f (0 : ℝ) :=
by
  have h_y_ne_zero : y ≠ (0 : ℝ) := ne_of_gt hy_pos
  have h1 : f y - f (0 : ℝ) = f' c * y := by
    rw [← div_mul_cancel₀ (f y - f (0 : ℝ)) h_y_ne_zero]
    rw [← hc_eq]
  rw [h1]
  exact h_prod

lemma putnam_2025_a2_0_0_2 (y : ℝ)
  (hy : y ∈ Icc (0 : ℝ) (Real.pi / (2 : ℝ)))
  (cont_f : Continuous fun (x : ℝ) => sin x - x + (1 : ℝ) / Real.pi * (x * x))
  (f_deriv : ∀ (x : ℝ), HasDerivAt (fun (t : ℝ) => sin t - t + (1 : ℝ) / Real.pi * (t * t)) (cos x - (1 : ℝ) + (1 : ℝ) / Real.pi * (x + x)) x)
  (f_zero : sin (0 : ℝ) - (0 : ℝ) + (1 : ℝ) / Real.pi * ((0 : ℝ) * (0 : ℝ)) = (0 : ℝ))
  (h_fp_nonneg : ∀ t ∈ Icc (0 : ℝ) (Real.pi / (2 : ℝ)), (0 : ℝ) ≤ cos t - (1 : ℝ) + (1 : ℝ) / Real.pi * (t + t)) :
  (0 : ℝ) ≤ sin y - y + (1 : ℝ) / Real.pi * (y * y) :=
by
  let f : ℝ → ℝ := fun x => sin x - x + (1 : ℝ) / Real.pi * (x * x)
  let f' : ℝ → ℝ := fun x => cos x - (1 : ℝ) + (1 : ℝ) / Real.pi * (x + x)
  change (0 : ℝ) ≤ f y
  have h_f0 : f (0 : ℝ) = (0 : ℝ) := f_zero
  have hy0 : (0 : ℝ) ≤ y := hy.1
  have hypi : y ≤ Real.pi / (2 : ℝ) := hy.2
  rcases eq_or_lt_of_le hy0 with hy_eq | hy_pos
  ·
    have h_y0 : y = (0 : ℝ) := hy_eq.symm
    rw [h_y0]
    exact h_f0.symm.le
  ·
    have h_cont : ContinuousOn f (Icc (0 : ℝ) y) := cont_f.continuousOn
    have h_diff : ∀ x ∈ Ioo (0 : ℝ) y, HasDerivAt f (f' x) x := fun x _ => f_deriv x
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hy_pos h_cont h_diff
    have hc_pos : (0 : ℝ) < c := hc.1
    have hc_lt_y : c < y := hc.2
    have hc_lt_pi : c < Real.pi / (2 : ℝ) := lt_of_lt_of_le hc_lt_y hypi
    have hc_nonneg : (0 : ℝ) ≤ c := le_of_lt hc_pos
    have hc_le_pi : c ≤ Real.pi / (2 : ℝ) := le_of_lt hc_lt_pi
    have hc_mem : c ∈ Icc (0 : ℝ) (Real.pi / (2 : ℝ)) := ⟨hc_nonneg, hc_le_pi⟩
    have h_fpc : (0 : ℝ) ≤ f' c := h_fp_nonneg c hc_mem
    have sub_zero_y : y - (0 : ℝ) = y := sub_zero y
    rw [sub_zero_y] at hc_eq
    have h_prod : (0 : ℝ) ≤ f' c * y := mul_nonneg h_fpc hy0
    have h_fy_sub : (0 : ℝ) ≤ f y - f (0 : ℝ) := by
      exact putnam_2025_a2_0_0_2_0 y hy f rfl f' rfl h_f0 hy0 hypi hy_pos h_cont h_diff c hc hc_eq hc_pos hc_lt_y hc_lt_pi hc_nonneg hc_le_pi hc_mem h_fpc sub_zero_y h_prod
    calc
      (0 : ℝ) ≤ f y - f (0 : ℝ) := h_fy_sub
      _ = f y - (0 : ℝ) := by rw [h_f0]
      _ = f y := sub_zero (f y)

lemma putnam_2025_a2_0_0_1 :
  ∀ t ∈ Icc (0 : ℝ) (Real.pi / (2 : ℝ)), (0 : ℝ) ≤ cos t - (1 : ℝ) + (1 : ℝ) / Real.pi * (t + t) :=
by
  intro t ht
  have ht1 : (0 : ℝ) ≤ t := ht.1
  have ht2 : t ≤ Real.pi / (2 : ℝ) := ht.2
  have h1 := Real.one_sub_mul_le_cos ht1 ht2
  have h2 : cos t - (1 : ℝ) + (1 : ℝ) / Real.pi * (t + t) = cos t - (1 : ℝ) + (2 : ℝ) / Real.pi * t := by ring
  rw [h2]
  linarith [h1]

lemma putnam_2025_a2_0_0_0 :
  ∀ (x : ℝ),
    HasDerivAt (fun (t : ℝ) => cos t - (1 : ℝ) + (1 : ℝ) / Real.pi * (t + t))
      (-sin x - (0 : ℝ) + (1 : ℝ) / Real.pi * ((1 : ℝ) + (1 : ℝ))) x :=
by
  intro x
  have h1 : HasDerivAt cos (-sin x) x := Real.hasDerivAt_cos x
  have h2 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (0 : ℝ) x := by
    apply hasDerivAt_const
  have h3 : HasDerivAt (fun t : ℝ => cos t - (1 : ℝ)) (-sin x - (0 : ℝ)) x := by
    apply HasDerivAt.sub
    exact h1
    exact h2
  have h4 : HasDerivAt (fun t : ℝ => t) (1 : ℝ) x := by
    apply hasDerivAt_id
  have h5 : HasDerivAt (fun t : ℝ => t + t) ((1 : ℝ) + (1 : ℝ)) x := by
    apply HasDerivAt.add
    exact h4
    exact h4
  have h6 : HasDerivAt (fun t : ℝ => (1 : ℝ) / Real.pi * (t + t)) ((1 : ℝ) / Real.pi * ((1 : ℝ) + (1 : ℝ))) x := by
    apply HasDerivAt.const_mul
    exact h5
  apply HasDerivAt.add
  exact h3
  exact h6

lemma putnam_2025_a2_0_0 :
  ∀ y ∈ Icc (0 : ℝ) (Real.pi / (2 : ℝ)), (1 : ℝ) / Real.pi * y * (Real.pi - y) ≤ sin y :=
by
  intro y hy
  have h_pi_pos : 0 < π := Real.pi_pos
  have cont_f : Continuous (fun x => sin x - x + 1 / π * (x * x)) := by continuity
  have cont_fp : Continuous (fun x => cos x - 1 + 1 / π * (x + x)) := by continuity
  have f_deriv : ∀ x, HasDerivAt (fun t => sin t - t + 1 / π * (t * t)) (cos x - 1 + 1 / π * (x + x)) x := by
    intro x
    have hd := HasDerivAt.add (HasDerivAt.sub (Real.hasDerivAt_sin x) (hasDerivAt_id x)) (HasDerivAt.const_mul (1 / π) (HasDerivAt.mul (hasDerivAt_id x) (hasDerivAt_id x)))
    apply HasDerivAt.congr_deriv hd
    simp only [id]
    ring
  have fp_deriv : ∀ x, HasDerivAt (fun t => cos t - 1 + 1 / π * (t + t)) (-sin x - 0 + 1 / π * (1 + 1)) x := by exact putnam_2025_a2_0_0_0
  have h2pi_icc_1 : (-1 : ℝ) ≤ 2 / π := by
    have h1 : (-1 : ℝ) ≤ 0 := by norm_num
    have h2 : (0 : ℝ) ≤ 2 / π := div_nonneg (by norm_num) (le_of_lt h_pi_pos)
    linarith
  have h2pi_icc_2 : 2 / π ≤ 1 := by
    rw [div_le_iff₀ h_pi_pos]
    have h1 : 1 * π = π := by ring
    linarith [Real.two_le_pi, h1]
  have h2p_mem : 2 / π ∈ Icc (-1 : ℝ) 1 := ⟨h2pi_icc_1, h2pi_icc_2⟩
  have hy_mem : π / 2 ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [h_pi_pos], le_rfl⟩
  have hc_le_pi2 : arcsin (2 / π) ≤ π / 2 := by
    rw [Real.arcsin_le_iff_le_sin h2p_mem hy_mem]
    rw [Real.sin_pi_div_two]
    exact h2pi_icc_2
  have hc_ge_neg_pi2 : -(π / 2) ≤ arcsin (2 / π) := by
    have h_neg_pi2_mem : -(π / 2) ∈ Icc (-(π / 2)) (π / 2) := ⟨le_rfl, by linarith [h_pi_pos]⟩
    have h_rev := Real.le_arcsin_iff_sin_le h_neg_pi2_mem h2p_mem
    rw [h_rev]
    rw [Real.sin_neg, Real.sin_pi_div_two]
    linarith [h2pi_icc_1]
  have fp_zero : cos 0 - 1 + 1 / π * (0 + 0) = 0 := by simp only [Real.cos_zero]; ring
  have fp_pi2 : cos (π / 2) - 1 + 1 / π * (π / 2 + π / 2) = 0 := by
    simp only [Real.cos_pi_div_two]
    have h1 : π / 2 + π / 2 = π := by ring
    rw [h1]
    have h2 : 1 / π * π = 1 := div_mul_cancel₀ 1 (ne_of_gt h_pi_pos)
    rw [h2]
    ring
  have f_zero : sin 0 - 0 + 1 / π * (0 * 0) = 0 := by simp only [Real.sin_zero]; ring
  have h_fp_nonneg : ∀ t ∈ Icc (0 : ℝ) (π / 2), 0 ≤ cos t - 1 + 1 / π * (t + t) := by exact putnam_2025_a2_0_0_1
  have h_bound : 0 ≤ sin y - y + 1 / π * (y * y) := by exact putnam_2025_a2_0_0_2 y hy cont_f f_deriv f_zero h_fp_nonneg
  have h_algebra : 1 / π * y * (π - y) = y - 1 / π * (y * y) := by
    calc 1 / π * y * (π - y)
      _ = (1 / π * π) * y - 1 / π * (y * y) := by ring
      _ = 1 * y - 1 / π * (y * y) := by rw [div_mul_cancel₀ 1 (ne_of_gt h_pi_pos)]
      _ = y - 1 / π * (y * y) := by ring
  rw [h_algebra]
  linarith [h_bound]

lemma putnam_2025_a2_0 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) Real.pi) (h1 : sin x ^ (2 : ℕ) ≤ x ^ (2 : ℕ)) :
  (1 : ℝ) / Real.pi * x * (Real.pi - x) ≤ sin x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_upper : Real.pi < 4 := by linarith [Real.pi_lt_four]
  have h_base : ∀ y ∈ Icc (0 : ℝ) (Real.pi / 2), (1 : ℝ) / Real.pi * y * (Real.pi - y) ≤ sin y := by exact putnam_2025_a2_0_0
  rcases le_or_gt x (Real.pi / 2) with h_half | h_half
  ·
    exact h_base x ⟨hx.1, h_half⟩
  ·
    have h_symm : sin (Real.pi - x) = sin x := Real.sin_pi_sub x
    have h_pi_sub : Real.pi - x ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨by linarith [hx.2], by linarith [h_half]⟩
    calc (1 : ℝ) / Real.pi * x * (Real.pi - x)
      _ = (1 : ℝ) / Real.pi * (Real.pi - x) * (Real.pi - (Real.pi - x)) := by ring
      _ ≤ sin (Real.pi - x) := h_base (Real.pi - x) h_pi_sub
      _ = sin x := h_symm

lemma putnam_2025_a2_6 (b' : ℝ)
  (hb' : b' ∈ ({b : ℝ | ∀ x ∈ (Icc (0 : ℝ) Real.pi : Set ℝ), b * x * (Real.pi - x) ≥ sin x} : Set ℝ))
  (h_mid : b' * (Real.pi / (2 : ℝ)) * (Real.pi - Real.pi / (2 : ℝ)) ≥ (1 : ℝ))
  (h_pi_sq : Real.pi / (2 : ℝ) * (Real.pi - Real.pi / (2 : ℝ)) = Real.pi ^ (2 : ℕ) / (4 : ℝ)) :
  (4 : ℝ) / Real.pi ^ (2 : ℕ) ≤ b' := by
  have ht1 : b' * (Real.pi / (2 : ℝ)) * (Real.pi - Real.pi / (2 : ℝ)) = b' * (Real.pi / (2 : ℝ) * (Real.pi - Real.pi / (2 : ℝ))) := by ring
  have h1 : (1 : ℝ) ≤ b' * (Real.pi ^ (2 : ℕ) / (4 : ℝ)) := by
    have h_mid_copy := h_mid
    rw [ht1] at h_mid_copy
    rw [h_pi_sq] at h_mid_copy
    exact h_mid_copy
  have h2 : (4 : ℝ) ≤ b' * Real.pi ^ (2 : ℕ) := by
    calc (4 : ℝ) = (1 : ℝ) * (4 : ℝ) := by ring
      _ ≤ (b' * (Real.pi ^ (2 : ℕ) / (4 : ℝ))) * (4 : ℝ) := mul_le_mul_of_nonneg_right h1 (by norm_num)
      _ = b' * Real.pi ^ (2 : ℕ) := by ring
  have h_pi_pos : (0 : ℝ) < Real.pi ^ (2 : ℕ) := by positivity
  have h_pi_nz : Real.pi ^ (2 : ℕ) ≠ 0 := ne_of_gt h_pi_pos
  have inv_pos : (0 : ℝ) ≤ (Real.pi ^ (2 : ℕ))⁻¹ := by positivity
  have h3 : (4 : ℝ) * (Real.pi ^ (2 : ℕ))⁻¹ ≤ (b' * Real.pi ^ (2 : ℕ)) * (Real.pi ^ (2 : ℕ))⁻¹ :=
    mul_le_mul_of_nonneg_right h2 inv_pos
  have h4 : (b' * Real.pi ^ (2 : ℕ)) * (Real.pi ^ (2 : ℕ))⁻¹ = b' := by
    calc (b' * Real.pi ^ (2 : ℕ)) * (Real.pi ^ (2 : ℕ))⁻¹
      _ = b' * (Real.pi ^ (2 : ℕ) * (Real.pi ^ (2 : ℕ))⁻¹) := by ring
      _ = b' * 1 := by rw [mul_inv_cancel₀ h_pi_nz]
      _ = b' := by ring
  rw [h4] at h3
  exact h3

lemma putnam_2025_a2_5_1_0_2
  (g : ℝ → ℝ)
  (h_g : g = fun (x : ℝ) => cos x + (4 : ℝ) / Real.pi ^ (2 : ℕ) * (x * x) - (1 : ℝ))
  (g' : ℝ → ℝ)
  (h_g' : g' = fun (x : ℝ) => -sin x + (8 : ℝ) / Real.pi ^ (2 : ℕ) * x)
  (step1_has : ∀ (x : ℝ), HasDerivAt g (g' x) x)
  (h_bound_0 : g (0 : ℝ) = (0 : ℝ))
  (h_bound_pi : g (Real.pi / (2 : ℝ)) = (0 : ℝ))
  (h_Icc_compact : IsCompact (Icc (0 : ℝ) (Real.pi / (2 : ℝ))))
  (h_Icc_nonempty : (Icc (0 : ℝ) (Real.pi / (2 : ℝ))).Nonempty)
  (h_g_cont : ContinuousOn g (Icc (0 : ℝ) (Real.pi / (2 : ℝ))))
  (xm : ℝ)
  (hxm_mem : xm ∈ Icc (0 : ℝ) (Real.pi / (2 : ℝ)))
  (hxm_max : IsMaxOn g (Icc (0 : ℝ) (Real.pi / (2 : ℝ))) xm)
  (hxm0 : ¬xm = (0 : ℝ))
  (hxmp : ¬xm = Real.pi / (2 : ℝ))
  (hxm_ioo : xm ∈ Ioo (0 : ℝ) (Real.pi / (2 : ℝ)))
  (hm : IsLocalMax g xm)
  (hg'_zero : g' xm = (0 : ℝ))
  (k : ℝ → ℝ)
  (h_k : k = fun (x : ℝ) => (2 : ℝ) * cos x + x * sin x - (2 : ℝ))
  (k' : ℝ → ℝ)
  (h_k' : k' = fun (x : ℝ) => x * cos x - sin x)
  (hk_has : ∀ (x : ℝ), HasDerivAt k (k' x) x)
  (hk'_has : ∀ (x : ℝ), HasDerivAt k' (-x * sin x) x)
  (hgxm : (2 : ℝ) * g xm = k xm) :
  k xm ≤ (0 : ℝ) :=
by
  have step1 : k (0 : ℝ) = (2 : ℝ) * Real.cos (0 : ℝ) + (0 : ℝ) * Real.sin (0 : ℝ) - (2 : ℝ) := by
    calc
      k (0 : ℝ) = (fun (x : ℝ) => (2 : ℝ) * Real.cos x + x * Real.sin x - (2 : ℝ)) (0 : ℝ) := congrFun h_k (0 : ℝ)
      _ = (2 : ℝ) * Real.cos (0 : ℝ) + (0 : ℝ) * Real.sin (0 : ℝ) - (2 : ℝ) := rfl
  have step2 : k (0 : ℝ) = (2 : ℝ) * 1 + (0 : ℝ) * Real.sin (0 : ℝ) - (2 : ℝ) := by
    rw [step1, Real.cos_zero]
  have step3 : k (0 : ℝ) = (0 : ℝ) := by
    rw [step2, Real.sin_zero]
    ring
  have step4 : k' (0 : ℝ) = (0 : ℝ) * Real.cos (0 : ℝ) - Real.sin (0 : ℝ) := by
    calc
      k' (0 : ℝ) = (fun (x : ℝ) => x * Real.cos x - Real.sin x) (0 : ℝ) := congrFun h_k' (0 : ℝ)
      _ = (0 : ℝ) * Real.cos (0 : ℝ) - Real.sin (0 : ℝ) := rfl
  have step5 : k' (0 : ℝ) = (0 : ℝ) * Real.cos (0 : ℝ) - 0 := by
    rw [step4, Real.sin_zero]
  have step6 : k' (0 : ℝ) = (0 : ℝ) := by
    rw [step5]
    ring
  have step7 : (0 : ℝ) < xm := hxm_ioo.1
  have step8 : xm < Real.pi / (2 : ℝ) := hxm_ioo.2
  have step9_cont : ContinuousOn k (Icc (0 : ℝ) xm) := fun x _ => (hk_has x).continuousAt.continuousWithinAt
  have step10 : ∃ d ∈ Ioo (0 : ℝ) xm, k' d = (k xm - k (0 : ℝ)) / (xm - (0 : ℝ)) :=
    exists_hasDerivAt_eq_slope k k' step7 step9_cont (fun x _ => hk_has x)
  rcases step10 with ⟨d, hd, hd_eq⟩
  have step11 : k xm = k' d * xm := by
    calc
      k xm = k xm - (0 : ℝ) := by ring
      _ = k xm - k (0 : ℝ) := by rw [step3]
      _ = ((k xm - k (0 : ℝ)) / (xm - (0 : ℝ))) * (xm - (0 : ℝ)) := by
        have h_ne : xm - (0 : ℝ) ≠ 0 := by linarith [step7]
        exact (div_mul_cancel₀ (k xm - k (0 : ℝ)) h_ne).symm
      _ = k' d * (xm - (0 : ℝ)) := by rw [hd_eq]
      _ = k' d * xm := by ring
  have step12 : (0 : ℝ) < d := hd.1
  have step13 : d < Real.pi / (2 : ℝ) := lt_trans hd.2 step8
  have step14_cont : ContinuousOn k' (Icc (0 : ℝ) d) := fun x _ => (hk'_has x).continuousAt.continuousWithinAt
  have step15 : ∃ c ∈ Ioo (0 : ℝ) d, -c * Real.sin c = (k' d - k' (0 : ℝ)) / (d - (0 : ℝ)) :=
    exists_hasDerivAt_eq_slope k' (fun x => -x * Real.sin x) step12 step14_cont (fun x _ => hk'_has x)
  rcases step15 with ⟨c, hc, hc_eq⟩
  have step16 : k' d = -c * Real.sin c * d := by
    calc
      k' d = k' d - (0 : ℝ) := by ring
      _ = k' d - k' (0 : ℝ) := by rw [step6]
      _ = ((k' d - k' (0 : ℝ)) / (d - (0 : ℝ))) * (d - (0 : ℝ)) := by
        have h_ne : d - (0 : ℝ) ≠ 0 := by linarith [step12]
        exact (div_mul_cancel₀ (k' d - k' (0 : ℝ)) h_ne).symm
      _ = (-c * Real.sin c) * (d - (0 : ℝ)) := by rw [hc_eq]
      _ = -c * Real.sin c * d := by ring
  have step17 : (0 : ℝ) < c := hc.1
  have step18 : c < Real.pi / (2 : ℝ) := lt_trans hc.2 step13
  have step19_pi : c < Real.pi := by linarith [step18, Real.pi_pos]
  have step19 : (0 : ℝ) < Real.sin c := Real.sin_pos_of_mem_Ioo ⟨step17, step19_pi⟩
  have step20 : (0 : ℝ) < c * Real.sin c := mul_pos step17 step19
  have step21 : -c * Real.sin c < (0 : ℝ) := by linarith [step20]
  have step22 : -c * Real.sin c * d < (0 : ℝ) := by nlinarith [step21, step12]
  have step23 : k' d < (0 : ℝ) := by
    rw [step16]
    exact step22
  have step24 : k' d * xm < (0 : ℝ) := by nlinarith [step23, step7]
  have step25 : k xm < (0 : ℝ) := by
    rw [step11]
    exact step24
  exact step25.le

lemma putnam_2025_a2_5_1_0_1 (g : ℝ → ℝ) (hg : g = fun (x : ℝ) => cos x + (4 : ℝ) / Real.pi ^ (2 : ℕ) * (x * x) - (1 : ℝ))
  (h_g_cont : ContinuousOn g (Icc (0 : ℝ) (Real.pi / (2 : ℝ))))
  (xm : ℝ)
  (hxm_mem : xm ∈ Icc (0 : ℝ) (Real.pi / (2 : ℝ)))
  (hxm_max : IsMaxOn g (Icc (0 : ℝ) (Real.pi / (2 : ℝ))) xm)
  (hxm0 : ¬xm = (0 : ℝ))
  (hxmp : ¬xm = Real.pi / (2 : ℝ))
  (hxm_ioo : xm ∈ Ioo (0 : ℝ) (Real.pi / (2 : ℝ))) :
  IsLocalMax g xm :=
by
  have h_open : IsOpen (Ioo (0 : ℝ) (Real.pi / (2 : ℝ))) := isOpen_Ioo
  have h_nhds : Ioo (0 : ℝ) (Real.pi / (2 : ℝ)) ∈ nhds xm := IsOpen.mem_nhds h_open hxm_ioo
  apply Filter.mem_of_superset h_nhds
  intro y hy
  apply hxm_max
  exact Ioo_subset_Icc_self hy

lemma putnam_2025_a2_5_1_0_0 :
  (Icc (0 : ℝ) (Real.pi / (2 : ℝ))).Nonempty :=
by
  exact Set.nonempty_Icc.mpr (by positivity)

lemma putnam_2025_a2_5_1_0 :
  ∀ u ∈ Icc (0 : ℝ) (Real.pi / (2 : ℝ)), cos u ≤ (1 : ℝ) - (4 : ℝ) / Real.pi ^ (2 : ℕ) * u ^ (2 : ℕ) :=
by
  intro u hu
  let g : ℝ → ℝ := fun x ↦ Real.cos x + 4 / Real.pi ^ (2 : ℕ) * (x * x) - 1
  let g' : ℝ → ℝ := fun x ↦ - Real.sin x + (8 : ℝ) / Real.pi ^ (2 : ℕ) * x
  have step1_has : ∀ x, HasDerivAt g (g' x) x := fun x ↦ by
    have h2 := HasDerivAt.mul (hasDerivAt_id x) (hasDerivAt_id x)
    have h3 := HasDerivAt.const_mul (4 / Real.pi ^ (2 : ℕ)) h2
    have h4 := HasDerivAt.add (Real.hasDerivAt_cos x) h3
    convert h4.sub_const 1 using 1
    dsimp [g, g', id]
    ring
  have h_bound_0 : g 0 = 0 := by
    dsimp [g]
    rw [Real.cos_zero]
    ring
  have h_bound_pi : g (Real.pi / 2) = 0 := by
    dsimp [g]
    rw [Real.cos_pi_div_two]
    have h1 : (Real.pi / 2) * (Real.pi / 2) = Real.pi ^ (2 : ℕ) / 4 := by ring
    rw [h1]
    calc
      0 + 4 / Real.pi ^ (2 : ℕ) * (Real.pi ^ (2 : ℕ) / 4) - 1
        = (4 / 4) * (Real.pi ^ (2 : ℕ) / Real.pi ^ (2 : ℕ)) - 1 := by ring
      _ = 1 * 1 - 1 := by
        have hr1 : (4 : ℝ) / 4 = 1 := by norm_num
        have hr2 : Real.pi ^ (2 : ℕ) / Real.pi ^ (2 : ℕ) = 1 := div_self (by positivity)
        rw [hr1, hr2]
      _ = 0 := by ring
  have h_Icc_compact : IsCompact (Icc (0 : ℝ) (Real.pi / 2)) := isCompact_Icc
  have h_Icc_nonempty : (Icc (0 : ℝ) (Real.pi / 2)).Nonempty := by exact putnam_2025_a2_5_1_0_0
  have h_g_cont : ContinuousOn g (Icc 0 (Real.pi / 2)) := fun x _ ↦ (step1_has x).continuousAt.continuousWithinAt
  obtain ⟨xm, hxm_mem, hxm_max⟩ := IsCompact.exists_isMaxOn h_Icc_compact h_Icc_nonempty h_g_cont
  have hgxm_le_zero : g xm ≤ 0 := by
    by_cases hxm0 : xm = 0
    .
      rw [hxm0]
      exact le_of_eq h_bound_0
    by_cases hxmp : xm = Real.pi / 2
    .
      rw [hxmp]
      exact le_of_eq h_bound_pi
    have hxm_ioo : xm ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨lt_of_le_of_ne hxm_mem.1 (Ne.symm hxm0), lt_of_le_of_ne hxm_mem.2 hxmp⟩
    have hm : IsLocalMax g xm := by
      exact putnam_2025_a2_5_1_0_1 g rfl h_g_cont xm hxm_mem hxm_max hxm0 hxmp hxm_ioo
    have hg'_zero : g' xm = 0 := hm.hasDerivAt_eq_zero (step1_has xm)
    let k : ℝ → ℝ := fun x ↦ 2 * Real.cos x + x * Real.sin x - 2
    let k' : ℝ → ℝ := fun x ↦ x * Real.cos x - Real.sin x
    have hk_has : ∀ x, HasDerivAt k (k' x) x := fun x ↦ by
      have h1 := HasDerivAt.const_mul 2 (Real.hasDerivAt_cos x)
      have h2 := HasDerivAt.mul (hasDerivAt_id x) (Real.hasDerivAt_sin x)
      have h3 := HasDerivAt.add h1 h2
      convert h3.sub_const 2 using 1
      dsimp [k, k', id]
      ring
    have hk'_has : ∀ x, HasDerivAt k' (- x * Real.sin x) x := fun x ↦ by
      have h1 := HasDerivAt.mul (hasDerivAt_id x) (Real.hasDerivAt_cos x)
      have h2 := Real.hasDerivAt_sin x
      have h3 := h1.sub h2
      convert h3 using 1
      dsimp [k', id]
      ring
    have hgxm : 2 * g xm = k xm := by
      have hg_eq : - Real.sin xm + (8 : ℝ) / Real.pi ^ (2 : ℕ) * xm = 0 := hg'_zero
      dsimp [g, k]
      calc
        2 * (Real.cos xm + 4 / Real.pi ^ (2 : ℕ) * (xm * xm) - 1)
          = 2 * Real.cos xm + 8 / Real.pi ^ (2 : ℕ) * (xm * xm) - 2 := by ring
        _ = 2 * Real.cos xm + (8 / Real.pi ^ (2 : ℕ) * xm) * xm - 2 := by ring
        _ = 2 * Real.cos xm + Real.sin xm * xm - 2 := by
          have h_subst : 8 / Real.pi ^ (2 : ℕ) * xm = Real.sin xm := by linarith
          rw [h_subst]
        _ = 2 * Real.cos xm + xm * Real.sin xm - 2 := by ring
    have hk_le_zero : k xm ≤ 0 := by
      let h_k : k = fun (x : ℝ) ↦ (2 : ℝ) * cos x + x * sin x - (2 : ℝ) := by exact rfl
      let h_k' : k' = fun (x : ℝ) ↦ x * cos x - sin x := by exact rfl
      exact putnam_2025_a2_5_1_0_2 g rfl g' rfl step1_has h_bound_0 h_bound_pi h_Icc_compact h_Icc_nonempty h_g_cont xm hxm_mem hxm_max hxm0 hxmp hxm_ioo hm hg'_zero k h_k k' h_k' hk_has hk'_has hgxm
    linarith [hk_le_zero, hgxm]
  have hgu : g u ≤ 0 := by
    have hu_le : g u ≤ g xm := hxm_max hu
    linarith [hu_le, hgxm_le_zero]
  dsimp [g] at hgu
  have h_sq : u ^ (2 : ℕ) = u * u := by ring
  rw [h_sq]
  linarith

lemma putnam_2025_a2_5_1 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) Real.pi) (h1 : sin x ^ (2 : ℕ) ≤ x ^ (2 : ℕ))
  (h_half : ¬x ≤ Real.pi / (2 : ℝ))
  (h_bound : (0 : ℝ) ≤ Real.pi - x ∧ Real.pi - x ≤ Real.pi / (2 : ℝ))
  (h_sin_symm : sin x = sin (Real.pi - x))
  (h_poly_symm : (4 : ℝ) / Real.pi ^ (2 : ℕ) * x * (Real.pi - x) = (4 : ℝ) / Real.pi ^ (2 : ℕ) * (Real.pi - x) * (Real.pi - (Real.pi - x))) :
  sin (Real.pi - x) ≤ (4 : ℝ) / Real.pi ^ (2 : ℕ) * (Real.pi - x) * (Real.pi - (Real.pi - x)) := by
  have step12 : ∀ u ∈ Icc (0 : ℝ) (Real.pi / 2), Real.cos u ≤ 1 - 4 / Real.pi^2 * u^2 := by
    intro u hu
    exact putnam_2025_a2_5_1_0 u hu
  have step13_1 : (Real.pi / 2 : ℝ) < x := not_le.mp h_half
  have step13_2 : x ≤ Real.pi := hx.2
  let u := x - Real.pi / 2
  have step14_1 : 0 ≤ u := by
    change 0 ≤ x - Real.pi / 2
    linarith [step13_1]
  have step14_2 : u ≤ Real.pi / 2 := by
    change x - Real.pi / 2 ≤ Real.pi / 2
    linarith [step13_2]
  have step14 : u ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨step14_1, step14_2⟩
  have step15 : Real.cos (x - Real.pi / 2) ≤ 1 - 4 / Real.pi^2 * (x - Real.pi / 2)^2 := step12 u step14
  have step16 : Real.cos (x - Real.pi / 2) = Real.sin x := Real.cos_sub_pi_div_two x
  have step21_alg : 1 - 4 / Real.pi^2 * (x - Real.pi / 2)^2 = 4 / Real.pi^2 * x * (Real.pi - x) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have step21 : Real.sin x ≤ 4 / Real.pi^2 * x * (Real.pi - x) := by
    calc Real.sin x
      _ = Real.cos (x - Real.pi / 2) := step16.symm
      _ ≤ 1 - 4 / Real.pi^2 * (x - Real.pi / 2)^2 := step15
      _ = 4 / Real.pi^2 * x * (Real.pi - x) := step21_alg
  have step24 : Real.sin (Real.pi - x) ≤ 4 / Real.pi^2 * (Real.pi - x) * (Real.pi - (Real.pi - x)) := by
    rw [← h_sin_symm]
    rw [← h_poly_symm]
    exact step21
  exact step24

lemma putnam_2025_a2_5_0_0 (f : ℝ → ℝ)
  (h_f : f = fun (y : ℝ) => (4 : ℝ) / Real.pi * y - (4 : ℝ) / Real.pi ^ (2 : ℕ) * (y * y) - sin y)
  (f' : ℝ → ℝ)
  (h_f' : f' = fun (y : ℝ) => (4 : ℝ) / Real.pi - (8 : ℝ) / Real.pi ^ (2 : ℕ) * y - cos y)
  (f'' : ℝ → ℝ)
  (h_f'' : f'' = fun (y : ℝ) => (-8 : ℝ) / Real.pi ^ (2 : ℕ) + sin y)
  (f''' : ℝ → ℝ)
  (h_f''' : f''' = fun (y : ℝ) => cos y)
  (hd1 : ∀ (y : ℝ), HasDerivAt f (f' y) y)
  (hd2 : ∀ (y : ℝ), HasDerivAt f' (f'' y) y)
  (hd3 : ∀ (y : ℝ), HasDerivAt f'' (f''' y) y)
  (hdiff : Differentiable ℝ f)
  (hcf : Continuous f)
  (hdiff' : Differentiable ℝ f')
  (hcf' : Continuous f')
  (hdiff'' : Differentiable ℝ f'')
  (hcf'' : Continuous f'')
  (f0 : f (0 : ℝ) = (0 : ℝ))
  (fpi2 : f (Real.pi / (2 : ℝ)) = (0 : ℝ))
  (dfpi2 : f' (Real.pi / (2 : ℝ)) = (0 : ℝ)) :
  ∀ x0 ∈ Icc (0 : ℝ) (Real.pi / (2 : ℝ)), (0 : ℝ) ≤ f x0 := by
  intro x0 hx0
  by_contra! hcontra
  have hderiv1 : ∀ y, deriv f y = f' y := fun y => (hd1 y).deriv
  have hderiv2 : ∀ y, deriv f' y = f'' y := fun y => (hd2 y).deriv
  have hderiv3 : ∀ y, deriv f'' y = f''' y := fun y => (hd3 y).deriv
  have hx0_neq_0 : x0 ≠ 0 := by
    rintro rfl
    linarith [f0, hcontra]
  have hx0_pos : 0 < x0 := lt_of_le_of_ne hx0.1 hx0_neq_0.symm
  have hx0_neq_pi2 : x0 ≠ Real.pi / (2 : ℝ) := by
    rintro rfl
    linarith [fpi2, hcontra]
  have hx0_lt_pi2 : x0 < Real.pi / (2 : ℝ) := lt_of_le_of_ne hx0.2 hx0_neq_pi2
  have mvt1 : ∃ c1 ∈ Ioo (0 : ℝ) x0, deriv f c1 = (f x0 - f (0 : ℝ)) / (x0 - (0 : ℝ)) := by
    apply exists_deriv_eq_slope
    .
      exact hx0_pos
    .
      apply Continuous.continuousOn; exact hcf
    .
      apply Differentiable.differentiableOn; exact hdiff
  rcases mvt1 with ⟨c1, hc1, hc1_eq⟩
  have f'_c1 : f' c1 < 0 := by
    rw [← hderiv1 c1]
    rw [hc1_eq]
    rw [f0, sub_zero, sub_zero]
    by_contra! h_ge
    have h_cancel : (f x0 / x0) * x0 = f x0 := by
      apply div_mul_cancel₀
      exact hx0_neq_0
    nlinarith
  have mvt2 : ∃ c2 ∈ Ioo x0 (Real.pi / (2 : ℝ)), deriv f c2 = (f (Real.pi / (2 : ℝ)) - f x0) / (Real.pi / (2 : ℝ) - x0) := by
    apply exists_deriv_eq_slope
    .
      exact hx0_lt_pi2
    .
      apply Continuous.continuousOn; exact hcf
    .
      apply Differentiable.differentiableOn; exact hdiff
  rcases mvt2 with ⟨c2, hc2, hc2_eq⟩
  have f'_c2 : f' c2 > 0 := by
    rw [← hderiv1 c2]
    rw [hc2_eq]
    rw [fpi2, zero_sub]
    by_contra! h_le
    have h_den_neq : Real.pi / (2 : ℝ) - x0 ≠ 0 := by linarith
    have h_cancel : (-f x0 / (Real.pi / (2 : ℝ) - x0)) * (Real.pi / (2 : ℝ) - x0) = -f x0 := by
      apply div_mul_cancel₀
      exact h_den_neq
    nlinarith
  have hc1_lt_c2 : c1 < c2 := by linarith [hc1.2, hc2.1]
  have mvt3 : ∃ d1 ∈ Ioo c1 c2, deriv f' d1 = (f' c2 - f' c1) / (c2 - c1) := by
    apply exists_deriv_eq_slope
    .
      exact hc1_lt_c2
    .
      apply Continuous.continuousOn; exact hcf'
    .
      apply Differentiable.differentiableOn; exact hdiff'
  rcases mvt3 with ⟨d1, hd1_mem, hd1_eq⟩
  have f''_d1 : f'' d1 > 0 := by
    rw [← hderiv2 d1]
    rw [hd1_eq]
    by_contra! h_le
    have h_den_neq : c2 - c1 ≠ 0 := by linarith
    have h_cancel : ((f' c2 - f' c1) / (c2 - c1)) * (c2 - c1) = f' c2 - f' c1 := by
      apply div_mul_cancel₀
      exact h_den_neq
    nlinarith
  have hc2_lt_pi2 : c2 < Real.pi / (2 : ℝ) := hc2.2
  have mvt4 : ∃ d2 ∈ Ioo c2 (Real.pi / (2 : ℝ)), deriv f' d2 = (f' (Real.pi / (2 : ℝ)) - f' c2) / (Real.pi / (2 : ℝ) - c2) := by
    apply exists_deriv_eq_slope
    .
      exact hc2_lt_pi2
    .
      apply Continuous.continuousOn; exact hcf'
    .
      apply Differentiable.differentiableOn; exact hdiff'
  rcases mvt4 with ⟨d2, hd2_mem, hd2_eq⟩
  have f''_d2 : f'' d2 < 0 := by
    rw [← hderiv2 d2]
    rw [hd2_eq]
    rw [dfpi2, zero_sub]
    by_contra! h_ge
    have h_den_neq : Real.pi / (2 : ℝ) - c2 ≠ 0 := by linarith
    have h_cancel : (-f' c2 / (Real.pi / (2 : ℝ) - c2)) * (Real.pi / (2 : ℝ) - c2) = -f' c2 := by
      apply div_mul_cancel₀
      exact h_den_neq
    nlinarith
  have hd1_lt_d2 : d1 < d2 := by linarith [hd1_mem.2, hd2_mem.1]
  have mvt5 : ∃ e ∈ Ioo d1 d2, deriv f'' e = (f'' d2 - f'' d1) / (d2 - d1) := by
    apply exists_deriv_eq_slope
    .
      exact hd1_lt_d2
    .
      apply Continuous.continuousOn; exact hcf''
    .
      apply Differentiable.differentiableOn; exact hdiff''
  rcases mvt5 with ⟨e, he_mem, he_eq⟩
  have f'''_e_lt_0 : f''' e < 0 := by
    rw [← hderiv3 e]
    rw [he_eq]
    by_contra! h_ge
    have h_den_neq : d2 - d1 ≠ 0 := by linarith
    have h_cancel : ((f'' d2 - f'' d1) / (d2 - d1)) * (d2 - d1) = f'' d2 - f'' d1 := by
      apply div_mul_cancel₀
      exact h_den_neq
    nlinarith
  have he_pos : 0 < e := by linarith [hc1.1, hd1_mem.1, he_mem.1]
  have he_lt_pi2 : e < Real.pi / (2 : ℝ) := by linarith [hd2_mem.2, hc2.2, he_mem.2]
  have he_neg_pi2 : -(Real.pi / (2 : ℝ)) < e := by linarith [Real.pi_pos]
  have h_Ioo : e ∈ Ioo (-(Real.pi / (2 : ℝ))) (Real.pi / (2 : ℝ)) := ⟨he_neg_pi2, he_lt_pi2⟩
  have hcos_pos : 0 < Real.cos e := Real.cos_pos_of_mem_Ioo h_Ioo
  have hcos_eq : f''' e = Real.cos e := congr_fun h_f''' e
  linarith

lemma putnam_2025_a2_5_0 (x : ℝ) (hx : x ∈ (Icc (0 : ℝ) Real.pi : Set ℝ)) (h1 : sin x ^ (2 : ℕ) ≤ x ^ (2 : ℕ)) (h_half : x ≤ Real.pi / (2 : ℝ)) (hx_left : (0 : ℝ) ≤ x) :
  sin x ≤ (4 : ℝ) / Real.pi ^ (2 : ℕ) * x * (Real.pi - x) := by
  let f := fun (y : ℝ) => (4 : ℝ) / π * y - (4 : ℝ) / π ^ (2 : ℕ) * (y * y) - sin y
  let f' := fun (y : ℝ) => (4 : ℝ) / π - (8 : ℝ) / π ^ (2 : ℕ) * y - cos y
  let f'' := fun (y : ℝ) => -(8 : ℝ) / π ^ (2 : ℕ) + sin y
  let f''' := fun (y : ℝ) => cos y
  have hd1 : ∀ y, HasDerivAt f (f' y) y := by
    intro y
    have eq_d : f' y = (4 : ℝ) / π * 1 - (4 : ℝ) / π ^ (2 : ℕ) * (1 * y + y * 1) - cos y := by dsimp [f']; ring
    rw [eq_d]
    exact HasDerivAt.sub (HasDerivAt.sub (HasDerivAt.const_mul ((4 : ℝ) / π) (hasDerivAt_id y)) (HasDerivAt.const_mul ((4 : ℝ) / π ^ (2 : ℕ)) (HasDerivAt.mul (hasDerivAt_id y) (hasDerivAt_id y)))) (hasDerivAt_sin y)
  have hd2 : ∀ y, HasDerivAt f' (f'' y) y := by
    intro y
    have eq_d : f'' y = 0 - (8 : ℝ) / π ^ (2 : ℕ) * 1 - (-sin y) := by dsimp [f'']; ring
    rw [eq_d]
    exact HasDerivAt.sub (HasDerivAt.sub (hasDerivAt_const y ((4 : ℝ) / π)) (HasDerivAt.const_mul ((8 : ℝ) / π ^ (2 : ℕ)) (hasDerivAt_id y))) (hasDerivAt_cos y)
  have hd3 : ∀ y, HasDerivAt f'' (f''' y) y := by
    intro y
    have eq_d : f''' y = 0 + cos y := by dsimp [f''']; ring
    rw [eq_d]
    exact HasDerivAt.add (hasDerivAt_const y (-(8 : ℝ) / π ^ (2 : ℕ))) (hasDerivAt_sin y)
  have hdiff : Differentiable ℝ f := fun y => (hd1 y).differentiableAt
  have hcf : Continuous f := hdiff.continuous
  have hdiff' : Differentiable ℝ f' := fun y => (hd2 y).differentiableAt
  have hcf' : Continuous f' := hdiff'.continuous
  have hdiff'' : Differentiable ℝ f'' := fun y => (hd3 y).differentiableAt
  have hcf'' : Continuous f'' := hdiff''.continuous
  have f0 : f 0 = 0 := by
    dsimp [f]
    rw [sin_zero]
    ring
  have fpi2 : f (π / 2) = 0 := by
    dsimp [f]
    rw [sin_pi_div_two]
    have h1 : (4 : ℝ) / π * (π / 2) = 2 := by
      calc (4 : ℝ) / π * (π / 2)
        _ = 2 * (π / π) := by ring
        _ = 2 * 1 := by rw [div_self (by positivity)]
        _ = 2 := by ring
    have h2 : (4 : ℝ) / π ^ (2 : ℕ) * (π / 2 * (π / 2)) = 1 := by
      calc (4 : ℝ) / π ^ (2 : ℕ) * (π / 2 * (π / 2))
        _ = (π * π) / π ^ (2 : ℕ) := by ring
        _ = π ^ (2 : ℕ) / π ^ (2 : ℕ) := by
          have hsq : π * π = π ^ (2 : ℕ) := by ring
          rw [hsq]
        _ = 1 := div_self (by positivity)
    rw [h1, h2]
    ring
  have dfpi2 : f' (π / 2) = 0 := by
    dsimp [f']
    rw [cos_pi_div_two]
    have h1 : (8 : ℝ) / π ^ (2 : ℕ) * (π / 2) = (4 : ℝ) / π := by
      calc (8 : ℝ) / π ^ (2 : ℕ) * (π / 2)
        _ = 4 * π / π ^ (2 : ℕ) := by ring
        _ = 4 * π / (π * π) := by
          have hsq : π * π = π ^ (2 : ℕ) := by ring
          rw [hsq]
        _ = (4 : ℝ) / π := by
          rw [div_mul_eq_div_div, mul_div_cancel_right₀ (4 : ℝ) (by positivity)]
    rw [h1]
    ring
  have h_f_ge_0 : ∀ x0, x0 ∈ Icc (0 : ℝ) (π / 2) → 0 ≤ f x0 := by
    intro x0 hx0
    exact putnam_2025_a2_5_0_0 f rfl f' rfl f'' rfl f''' rfl hd1 hd2 hd3 hdiff hcf hdiff' hcf' hdiff'' hcf'' f0 fpi2 dfpi2 x0 hx0
  have h_fx_ge_0 : 0 ≤ f x := h_f_ge_0 x ⟨hx_left, h_half⟩
  dsimp [f] at h_fx_ge_0
  have eq_fin : (4 : ℝ) / π ^ (2 : ℕ) * x * (π - x) = (4 : ℝ) / π * x - (4 : ℝ) / π ^ (2 : ℕ) * (x * x) := by
    have h1 : (4 : ℝ) / π ^ (2 : ℕ) * x * (π - x) = 4 * x * π / π ^ (2 : ℕ) - (4 : ℝ) / π ^ (2 : ℕ) * (x * x) := by ring
    have h2 : 4 * x * π / π ^ (2 : ℕ) = (4 : ℝ) / π * x := by
      calc 4 * x * π / π ^ (2 : ℕ)
        _ = 4 * x * π / (π * π) := by
          have hsq : π * π = π ^ (2 : ℕ) := by ring
          rw [← hsq]
        _ = 4 * x / π := by
          rw [div_mul_eq_div_div, mul_div_cancel_right₀ (4 * x) (by positivity)]
        _ = (4 : ℝ) / π * x := by ring
    rw [h1, h2]
  rw [← eq_fin] at h_fx_ge_0
  linarith [h_fx_ge_0]

lemma putnam_2025_a2_5 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) Real.pi) (h1 : sin x ^ (2 : ℕ) ≤ x ^ (2 : ℕ)) :
  (4 : ℝ) / Real.pi ^ (2 : ℕ) * x * (Real.pi - x) ≥ sin x := by
  by_cases h_half : x ≤ π / 2
  ·
    have hx_left : 0 ≤ x := hx.left
    have h_quadrant_bound : sin x ≤ (4 : ℝ) / π ^ 2 * x * (π - x) := by exact putnam_2025_a2_5_0 x hx h1 h_half hx_left
    exact h_quadrant_bound
  ·
    have h_bound : 0 ≤ π - x ∧ π - x ≤ π / 2 := by
      constructor
      .
        exact sub_nonneg.mpr hx.right
      .
        exact sub_le_iff_le_add.mpr (by linarith [not_le.mp h_half])
    have h_sin_symm : sin x = sin (π - x) := by rw [sin_pi_sub]
    have h_poly_symm : (4 : ℝ) / π ^ 2 * x * (π - x) = (4 : ℝ) / π ^ 2 * (π - x) * (π - (π - x)) := by ring
    rw [h_sin_symm, h_poly_symm]
    have h_quadrant_bound : sin (π - x) ≤ (4 : ℝ) / π ^ 2 * (π - x) * (π - (π - x)) := by exact putnam_2025_a2_5_1 x hx h1 h_half h_bound h_sin_symm h_poly_symm
    exact h_quadrant_bound

theorem putnam_2025_a2 :
  IsGreatest {a : ℝ | ∀ x ∈ Icc 0 π, a * x * (π - x) ≤ sin x} (1 / π) ∧
    IsLeast {b : ℝ | ∀ x ∈ Icc 0 π, b * x * (π - x) ≥ sin x} (4 / π ^ 2) := by
  constructor
  ·
    constructor
    ·
      intro x hx
      have h1 := @Real.sin_sq_le_sq x
      exact putnam_2025_a2_0 x hx h1
    ·
      intro a' ha'
      by_contra h_contra
      push_neg at h_contra
      have ha_pos : 0 < a' := by
        have : 0 < 1 / π := by positivity
        linarith
      have h_diff : 1 < a' * π := by exact putnam_2025_a2_1 a' ha' h_contra ha_pos
      let x := min (π / 2) ((a' * π - 1) / (2 * a'))
      have hx_pos : 0 < x := by
        rw [lt_min_iff]
        refine ⟨by positivity, ?_⟩
        have h1 : 0 < a' * π - 1 := by linarith
        have h2 : 0 < 2 * a' := by positivity
        exact div_pos h1 h2
      have hx_le_pi : x ≤ π := by
        have h1 : x ≤ π / 2 := min_le_left _ _
        have h2 : π / 2 ≤ π := by linarith [Real.pi_pos]
        linarith
      have hx_cond : x ∈ Icc 0 π := ⟨le_of_lt hx_pos, hx_le_pi⟩
      have h_eval := ha' x hx_cond
      have h_sin_le : sin x ≤ x := by
        have h_sq : sin x ^ 2 ≤ x ^ 2 := @Real.sin_sq_le_sq x
        have h_abs_sin : |sin x| = Real.sqrt (sin x ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        have h_abs_x : |x| = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        have h_sqrt_le : Real.sqrt (sin x ^ 2) ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt h_sq
        have h_abs_le : |sin x| ≤ |x| := by
          rw [h_abs_sin, h_abs_x]
          exact h_sqrt_le
        have hx_nonneg : 0 ≤ x := le_of_lt hx_pos
        have h_x_eq : |x| = x := abs_of_nonneg hx_nonneg
        rw [h_x_eq] at h_abs_le
        exact le_trans (le_abs_self _) h_abs_le
      have h_bound : a' * x * (π - x) ≤ x := by linarith [h_sin_le, h_eval]
      have h_bound2 : a' * (π - x) ≤ 1 := by exact putnam_2025_a2_2 a' h_contra ha_pos h_diff x rfl hx_pos hx_le_pi hx_cond h_eval h_sin_le h_bound
      have hx_le_right : x ≤ (a' * π - 1) / (2 * a') := min_le_right _ _
      have ha_x_le : a' * x ≤ (a' * π - 1) / 2 := by
        have h1 : a' * x ≤ a' * ((a' * π - 1) / (2 * a')) := by exact putnam_2025_a2_3 a' ha_pos x rfl hx_le_right
        have h_cancel : a' * ((a' * π - 1) / (2 * a')) = (a' * π - 1) / 2 := by
          have h2 : a' * ((a' * π - 1) / (2 * a')) = a' * (a' * π - 1) / (2 * a') := by rw [mul_div_assoc]
          have h3 : a' * (a' * π - 1) / (2 * a') = a' * (a' * π - 1) / (a' * 2) := by exact putnam_2025_a2_4 a' ha_pos
          rw [h2, h3, mul_div_mul_left (a' * π - 1) 2 (ne_of_gt ha_pos)]
        linarith
      have h_final : a' * (π - x) > 1 := by
        calc a' * (π - x) = a' * π - a' * x := by ring
        _ ≥ a' * π - (a' * π - 1) / 2 := by linarith
        _ = (a' * π + 1) / 2 := by ring
        _ > 1 := by linarith [h_diff]
      linarith [h_bound2, h_final]
  ·
    constructor
    ·
      intro x hx
      have h1 := @Real.sin_sq_le_sq x
      exact putnam_2025_a2_5 x hx h1
    ·
      intro b' hb'
      have h_mid_cond : π / 2 ∈ Icc 0 π := ⟨by positivity, by linarith [Real.pi_pos]⟩
      have h_mid := hb' (π / 2) h_mid_cond
      rw [Real.sin_pi_div_two] at h_mid
      have h_pi_sq : (π / 2) * (π - π / 2) = π ^ 2 / 4 := by ring
      exact putnam_2025_a2_6 b' hb' h_mid h_pi_sq

#print axioms putnam_2025_a2
