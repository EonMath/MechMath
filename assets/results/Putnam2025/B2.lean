import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 0
open Set Real MeasureTheory Interval

lemma putnam_2025_b2_0 (g : ℝ → ℝ) (x0 : ℝ) (ε : ℝ)
  (hε_sub : Metric.ball x0 ε ⊆ g ⁻¹' Ioi (0 : ℝ) ∩ Ioc (0 : ℝ) (1 : ℝ))
  (V : Set ℝ) (h_V : V = Metric.ball x0 ε) :
  V ∩ Ioc (0 : ℝ) (1 : ℝ) = V :=
by
  have h2 : ∀ (A B : Set ℝ), A ∩ B ⊆ B := by
    intro A B x hx
    exact hx.2
  have h3 : (g ⁻¹' Ioi (0 : ℝ)) ∩ Ioc (0 : ℝ) (1 : ℝ) ⊆ Ioc (0 : ℝ) (1 : ℝ) :=
    h2 (g ⁻¹' Ioi (0 : ℝ)) (Ioc (0 : ℝ) (1 : ℝ))
  have h4 : ∀ (X Y Z : Set ℝ), X ⊆ Y → Y ⊆ Z → X ⊆ Z := by
    intro X Y Z hXY hYZ x hx
    exact hYZ (hXY hx)
  have h5 : Metric.ball x0 ε ⊆ (g ⁻¹' Ioi (0 : ℝ)) ∩ Ioc (0 : ℝ) (1 : ℝ) →
            (g ⁻¹' Ioi (0 : ℝ)) ∩ Ioc (0 : ℝ) (1 : ℝ) ⊆ Ioc (0 : ℝ) (1 : ℝ) →
            Metric.ball x0 ε ⊆ Ioc (0 : ℝ) (1 : ℝ) :=
    h4 (Metric.ball x0 ε) ((g ⁻¹' Ioi (0 : ℝ)) ∩ Ioc (0 : ℝ) (1 : ℝ)) (Ioc (0 : ℝ) (1 : ℝ))
  have h6 : Metric.ball x0 ε ⊆ Ioc (0 : ℝ) (1 : ℝ) :=
    h5 hε_sub h3
  have h7 : Metric.ball x0 ε = V :=
    h_V.symm
  have h8 : V ⊆ Ioc (0 : ℝ) (1 : ℝ) := by
    rw [h7] at h6
    exact h6
  have h9 : ∀ (C D : Set ℝ), C ⊆ D → C ∩ D = C := by
    intro C D hCD
    ext x
    constructor
    .
      intro hx
      exact hx.1
    .
      intro hx
      exact ⟨hx, hCD hx⟩
  have h10 : V ⊆ Ioc (0 : ℝ) (1 : ℝ) → V ∩ Ioc (0 : ℝ) (1 : ℝ) = V :=
    h9 V (Ioc (0 : ℝ) (1 : ℝ))
  have h11 : V ∩ Ioc (0 : ℝ) (1 : ℝ) = V :=
    h10 h8
  exact h11

theorem putnam_2025_b2
    (f : ℝ → ℝ)
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_mono : StrictMonoOn f (Icc 0 1))
    (hf_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) :
    (∫ x in (0:ℝ)..1, x * f x) / (∫ x in (0:ℝ)..1, f x) <
    (∫ x in (0:ℝ)..1, x * (f x) ^ 2) / (∫ x in (0:ℝ)..1, (f x) ^ 2) := by
  let A := ∫ x in Ioc (0:ℝ) 1, f x
  let B := ∫ x in Ioc (0:ℝ) 1, x * f x
  let C := ∫ x in Ioc (0:ℝ) 1, (f x) ^ 2
  let D := ∫ x in Ioc (0:ℝ) 1, x * (f x) ^ 2
  have hA_eq : (∫ x in (0:ℝ)..1, f x) = A := intervalIntegral.integral_of_le zero_le_one
  have hB_eq : (∫ x in (0:ℝ)..1, x * f x) = B := intervalIntegral.integral_of_le zero_le_one
  have hC_eq : (∫ x in (0:ℝ)..1, (f x) ^ 2) = C := intervalIntegral.integral_of_le zero_le_one
  have hD_eq : (∫ x in (0:ℝ)..1, x * (f x) ^ 2) = D := intervalIntegral.integral_of_le zero_le_one
  have hf_pos : ∀ x ∈ Ioc (0:ℝ) 1, 0 < f x := by
    intro x hx
    have h0_icc : (0:ℝ) ∈ Icc 0 1 := ⟨le_refl 0, zero_le_one⟩
    have hx_icc : x ∈ Icc 0 1 := ⟨hx.1.le, hx.2⟩
    have h_strict : f 0 < f x := hf_mono h0_icc hx_icc hx.1
    have h0_nonneg : 0 ≤ f 0 := hf_nonneg 0 h0_icc
    exact lt_of_le_of_lt h0_nonneg h_strict
  have h_half_Ioo : (1/2:ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hf_half_pos : 0 < f (1/2) := hf_pos (1/2) ⟨h_half_Ioo.1, h_half_Ioo.2.le⟩
  have int_thm : ∀ (g : ℝ → ℝ), ContinuousOn g (Icc 0 1) → (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ g x) →
      ∀ x0 ∈ Ioo (0:ℝ) 1, 0 < g x0 → 0 < ∫ x in Ioc (0:ℝ) 1, g x := by
    intro g hg_cont hg_nonneg x0 hx0 hg_pos
    have hint_Ioc : IntegrableOn g (Ioc 0 1) := hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hnonneg_ae : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] g := by
      change ∀ᵐ x ∂(volume.restrict (Ioc (0:ℝ) 1)), 0 ≤ g x
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all volume (fun x hx => hg_nonneg x (Ioc_subset_Icc_self hx))
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hnonneg_ae hint_Ioc]
    have h_Icc_nhds : Icc (0:ℝ) 1 ∈ nhds x0 := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx0) Ioo_subset_Icc_self
    have h_cont_at : ContinuousAt g x0 := hg_cont.continuousAt h_Icc_nhds
    have h_nhds_g_x0 : Ioi (0:ℝ) ∈ nhds (g x0) := isOpen_Ioi.mem_nhds hg_pos
    have h_pos_nhds : g ⁻¹' Ioi (0:ℝ) ∈ nhds x0 := h_cont_at h_nhds_g_x0
    have h_Ioc_nhds : Ioc (0:ℝ) 1 ∈ nhds x0 := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx0) Ioo_subset_Ioc_self
    have h_inter_nhds : (g ⁻¹' Ioi (0:ℝ)) ∩ Ioc (0:ℝ) 1 ∈ nhds x0 := Filter.inter_mem h_pos_nhds h_Ioc_nhds
    rcases Metric.mem_nhds_iff.mp h_inter_nhds with ⟨ε, hε_pos, hε_sub⟩
    let V := Metric.ball x0 ε
    have hV_open : IsOpen V := Metric.isOpen_ball
    have x0_in_V : x0 ∈ V := Metric.mem_ball_self hε_pos
    have meas_V_pos : (0 : ENNReal) < (volume.restrict (Ioc (0:ℝ) 1)) V := by
      rw [MeasureTheory.Measure.restrict_apply hV_open.measurableSet]
      have inter_eq : V ∩ Ioc (0:ℝ) 1 = V := by exact putnam_2025_b2_0 g x0 ε hε_sub V rfl
      rw [inter_eq]
      exact hV_open.measure_pos volume ⟨x0, x0_in_V⟩
    apply lt_of_lt_of_le meas_V_pos
    apply MeasureTheory.measure_mono
    intro x hx
    exact ne_of_gt (hε_sub hx).1
  have A_pos : 0 < A := int_thm (fun x => f x) hf_cont hf_nonneg (1/2) h_half_Ioo hf_half_pos
  have B_pos : 0 < B := int_thm (fun x => x * f x) (continuousOn_id.mul hf_cont)
                        (fun x hx => mul_nonneg hx.1 (hf_nonneg x hx)) (1/2) h_half_Ioo (mul_pos h_half_Ioo.1 hf_half_pos)
  have C_pos : 0 < C := int_thm (fun x => (f x) ^ 2) (hf_cont.pow 2)
                        (fun x _ => sq_nonneg (f x)) (1/2) h_half_Ioo (pow_pos hf_half_pos 2)
  have h_half_sub : (0:ℝ) < 1 - 1/2 := by norm_num
  have h4_pos: 0 < ∫ x in Ioc (0:ℝ) 1, (1 - x) * f x :=
    int_thm (fun x => (1 - x) * f x)
      ((continuousOn_const.sub continuousOn_id).mul hf_cont)
      (fun x hx => mul_nonneg (sub_nonneg.mpr hx.2) (hf_nonneg x hx))
      (1/2) h_half_Ioo (mul_pos h_half_sub hf_half_pos)
  have h4_int_eq : ∫ x in Ioc (0:ℝ) 1, (1 - x) * f x = A - B := by
    calc ∫ x in Ioc (0:ℝ) 1, (1 - x) * f x
      _ = ∫ x in Ioc (0:ℝ) 1, (f x - x * f x) := by
        congr 1; funext x
        ring
      _ = (∫ x in Ioc (0:ℝ) 1, f x) - (∫ x in Ioc (0:ℝ) 1, x * f x) := by
        apply integral_sub
        .
          exact hf_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        .
          exact (continuousOn_id.mul hf_cont).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      _ = A - B := rfl
  have A_minus_B_pos : 0 < A - B := by
    rw [← h4_int_eq]
    exact h4_pos
  have B_lt_A : B < A := sub_pos.mp A_minus_B_pos
  let μ := B / A
  let c := f μ
  have hμ_pos : 0 < μ := div_pos B_pos A_pos
  have hμ_lt_1 : μ < 1 := (div_lt_one A_pos).mpr B_lt_A
  have hμ_Icc : μ ∈ Icc 0 1 := ⟨hμ_pos.le, hμ_lt_1.le⟩
  let g : ℝ → ℝ := fun x => (x - μ) * f x * (f x - c)
  have hD_int : IntegrableOn (fun x => x * (f x) ^ 2) (Ioc 0 1) :=
    (continuousOn_id.mul (hf_cont.pow 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hcB_int : IntegrableOn (fun x => c * (x * f x)) (Ioc 0 1) :=
    (continuousOn_const.mul (continuousOn_id.mul hf_cont)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hμC_int : IntegrableOn (fun x => μ * (f x) ^ 2) (Ioc 0 1) :=
    (continuousOn_const.mul (hf_cont.pow 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hμcA_int : IntegrableOn (fun x => (μ * c) * f x) (Ioc 0 1) :=
    (continuousOn_const.mul hf_cont).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have int_add1 : ∫ x in Ioc 0 1, (x * (f x)^2 - c * (x * f x) - μ * (f x)^2 + (μ * c) * f x) =
                  (∫ x in Ioc 0 1, (x * (f x)^2 - c * (x * f x) - μ * (f x)^2)) + ∫ x in Ioc 0 1, (μ * c) * f x :=
    integral_add ((hD_int.sub hcB_int).sub hμC_int) hμcA_int
  have int_sub1 : ∫ x in Ioc 0 1, (x * (f x)^2 - c * (x * f x) - μ * (f x)^2) =
                  (∫ x in Ioc 0 1, x * (f x)^2 - c * (x * f x)) - ∫ x in Ioc 0 1, μ * (f x)^2 :=
    integral_sub (hD_int.sub hcB_int) hμC_int
  have int_sub2 : ∫ x in Ioc 0 1, (x * (f x)^2 - c * (x * f x)) =
                  (∫ x in Ioc 0 1, x * (f x)^2) - ∫ x in Ioc 0 1, c * (x * f x) :=
    integral_sub hD_int hcB_int
  have hg_eq : g = fun x => x * (f x)^2 - c * (x * f x) - μ * (f x)^2 + (μ * c) * f x := by
    funext x
    dsimp [g]
    ring
  have hg_int_eq : ∫ x in Ioc 0 1, g x = D - c * B - μ * C + μ * c * A := by
    calc ∫ x in Ioc 0 1, g x
      _ = ∫ x in Ioc 0 1, (x * (f x)^2 - c * (x * f x) - μ * (f x)^2 + (μ * c) * f x) := by rw [hg_eq]
      _ = (∫ x in Ioc 0 1, x * (f x)^2) - (∫ x in Ioc 0 1, c * (x * f x)) - (∫ x in Ioc 0 1, μ * (f x)^2) + ∫ x in Ioc 0 1, (μ * c) * f x := by
        rw [int_add1, int_sub1, int_sub2]
      _ = D - c * B - μ * C + μ * c * A := by
        have hc_eq : (∫ x in Ioc 0 1, c * (x * f x)) = c * B := by rw [integral_const_mul]
        have hμ_eq : (∫ x in Ioc 0 1, μ * (f x)^2) = μ * C := by rw [integral_const_mul]
        have hμc_eq : (∫ x in Ioc 0 1, (μ * c) * f x) = (μ * c) * A := by rw [integral_const_mul]
        rw [hc_eq, hμ_eq, hμc_eq]
  have hB_eq_μA : B = μ * A := (div_mul_cancel₀ B (ne_of_gt A_pos)).symm
  have hg_int_eq2 : ∫ x in Ioc 0 1, g x = D - μ * C := by
    calc ∫ x in Ioc 0 1, g x
      _ = D - c * B - μ * C + μ * c * A := hg_int_eq
      _ = D - c * (μ * A) - μ * C + μ * c * A := by rw [hB_eq_μA]
      _ = D - μ * C := by ring
  have hg_pos_of_gt : ∀ x ∈ Ioc μ 1, 0 < g x := by
    intro x hx
    have hx_sub : 0 < x - μ := sub_pos.mpr hx.1
    have hx_icc : x ∈ Icc 0 1 := ⟨hμ_pos.trans hx.1 |>.le, hx.2⟩
    have hf_mono_eval : c < f x := hf_mono hμ_Icc hx_icc hx.1
    have hf_sub : 0 < f x - c := sub_pos.mpr hf_mono_eval
    have hfx_pos : 0 < f x := hf_pos x ⟨hμ_pos.trans hx.1, hx.2⟩
    exact mul_pos (mul_pos hx_sub hfx_pos) hf_sub
  have hg_nonneg_of_lt : ∀ x ∈ Ico 0 μ, 0 ≤ g x := by
    intro x hx
    have hx_sub : x - μ ≤ 0 := sub_nonpos.mpr hx.2.le
    have hx_icc : x ∈ Icc 0 1 := ⟨hx.1, hx.2.le.trans hμ_lt_1.le⟩
    have hf_mono_eval : f x < c := hf_mono hx_icc hμ_Icc hx.2
    have hf_sub : f x - c ≤ 0 := sub_nonpos.mpr hf_mono_eval.le
    have hfx_nonneg : 0 ≤ f x := hf_nonneg x hx_icc
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx_sub hfx_nonneg) hf_sub
  have hg_eq_0 : g μ = 0 := by
    calc g μ = (μ - μ) * f μ * (f μ - c) := rfl
      _ = 0 := by ring
  have hg_nonneg_all : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ g x := by
    intro x hx
    rcases lt_trichotomy x μ with h1 | h2 | h3
    .
      exact hg_nonneg_of_lt x ⟨hx.1, h1⟩
    .
      rw [h2]
      exact hg_eq_0.symm.le
    .
      exact (hg_pos_of_gt x ⟨h3, hx.2⟩).le
  have hx0_gt : μ < (μ + 1) / 2 := by linarith [hμ_lt_1, hμ_pos]
  have hx0_lt : (μ + 1) / 2 < 1 := by linarith [hμ_lt_1, hμ_pos]
  have hx0_pos : 0 < (μ + 1) / 2 := by linarith [hμ_lt_1, hμ_pos]
  have hx0_Ioo : (μ + 1) / 2 ∈ Ioo (0:ℝ) 1 := ⟨hx0_pos, hx0_lt⟩
  have hx0_Ioc : (μ + 1) / 2 ∈ Ioc μ 1 := ⟨hx0_gt, hx0_lt.le⟩
  have hg_x0_pos : 0 < g ((μ + 1) / 2) := hg_pos_of_gt ((μ + 1) / 2) hx0_Ioc
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    apply ContinuousOn.mul
    .
      apply ContinuousOn.mul
      .
        exact continuousOn_id.sub continuousOn_const
      .
        exact hf_cont
    .
      exact hf_cont.sub continuousOn_const
  have hg_int_pos : 0 < ∫ x in Ioc 0 1, g x :=
    int_thm g hg_cont hg_nonneg_all ((μ + 1) / 2) hx0_Ioo hg_x0_pos
  have hD_sub_μC_pos : 0 < D - μ * C := by
    calc 0 < ∫ x in Ioc 0 1, g x := hg_int_pos
      _ = D - μ * C := hg_int_eq2
  have hμC_lt_D : μ * C < D := sub_pos.mp hD_sub_μC_pos
  have hC_pos_strict : 0 < C := C_pos
  have h_μ_lt_div : μ < D / C := (lt_div_iff₀ hC_pos_strict).mpr hμC_lt_D
  have h_final : B / A < D / C := h_μ_lt_div
  rw [hA_eq, hB_eq, hC_eq, hD_eq]
  exact h_final

#print axioms putnam_2025_b2
