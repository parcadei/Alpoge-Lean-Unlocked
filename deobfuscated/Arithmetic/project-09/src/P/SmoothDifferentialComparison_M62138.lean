import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.AnalyticOnConjugate_M72681
import P.ContinuousComplexCoordinateFunction_M85013
import P.WeightedIntegralCompactEstimate_M76303

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace w_arith.Hyperbolic_1.DifferentiableFunction

open DifferentiableCurve

variable {n : ℕ}

theorem smooth_differential_comparison (hW : analytic_map_differential_condition) {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω)
    {φ₀ φ ψ : Space_1 n → ℝ} (h_arg_12487 : ContDiffOn ℝ ∞ φ₀ Ω) (hφ₀ : ∀ y ∈ Ω, ∀ v, 0 ≤ mem_weight_subgroup_of_block_diagonal φ₀ y v)
    (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (h_loc_1296 : ∀ y ∈ Ω, ∀ v, mem_weight_subgroup_of_block_diagonal φ₀ y v + 2 * exists_bounded_radical_certificate (fun j => exists_real_invertible_intertwiner (fun z => (ψ z : ℂ)) y (drop_nonpos_of_zero_direction j)) * exists_bounded_radical_certificate v ≤
      mem_weight_subgroup_of_block_diagonal φ y v)
    (η : ℕ → Space_1 n → ℝ) (b : ℝ) (hη : ∀ k, analytic_on_domain_1 Ω fun z => (η k z : ℂ))
    (h_arg_5993 : ∀ k z, η k z ∈ Icc (0 : ℝ) 1)
    (h_loc_6048 : ∀ y ∈ Ω, (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (ψ y)) ∧
      ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1)
    (α : Space_1 n → Space_1 n) (t : Space_1 n → ℂ)
    (hα : AEStronglyMeasurable α (volume.restrict Ω)) (ht : AEStronglyMeasurable t (volume.restrict Ω))
    (h_loc_3810 : paired_integrals_eq_diagonal Ω (fun y => exists_bounded_radical_certificate (α y)) (φ - ψ) < ⊤) (h_le_2284 : paired_integrals_eq_diagonal Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ) < ⊤)
    (hT : ∀ θ, analytic_on_domain_1 Ω θ → ∫ y in Ω, (∑ j, α y j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
      ∫ y in Ω, t y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ))
    (hS : ∀ θ, analytic_on_domain_1 Ω θ → ∀ j k, ∫ y in Ω, (α y k * directional_derivative θ y (drop_nonpos_of_zero_direction j) - α y j * directional_derivative θ y (drop_nonpos_of_zero_direction k)) = 0) :
    ∫⁻ y in Ω, ENNReal.ofReal (mem_weight_subgroup_of_block_diagonal φ₀ y (α y) * Real.exp (-φ y)) ≤
      2 * paired_integrals_eq_diagonal Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ)  := by
  classical
  have h_measurable_35 : MeasurableSet Ω := h_mem_2487.measurableSet
  have h_loc_22427 : ∀ k, ContDiff ℝ ∞ (η k) := fun k => by
    have h2 : (η k) = fun z => ((η k z : ℂ)).re := by ext; simp
    rw [h2]; exact reCLM.contDiff.comp (hη k).1
  have h_diff_3 : ∀ k y, DifferentiableAt ℝ (η k) y := fun k y => (h_loc_22427 k).differentiable (by simp) y
  set integral_instance : ℕ → Space_1 n → Fin n → ℂ := fun k y j => exists_real_invertible_intertwiner (fun z => (η k z : ℂ)) y (drop_nonpos_of_zero_direction j) with h_loc_23140
  set h_loc_4862 : ℕ → Space_1 n → Fin n → ℂ := fun k y j => directional_derivative (fun z => (η k z : ℂ)) y (drop_nonpos_of_zero_direction j) with h_loc_21944
  set h_loc_3514 : ℕ → Space_1 n → Space_1 n := fun k y => (η k y : ℂ) • α y with h_ne_6
  set integer_matrix_certificate_spec : ℕ → Space_1 n → ℂ := fun k y => η k y * t y - Real.exp (-ψ y) * ∑ j, α y j * integral_instance k y j with exists_spanning_coordinates
  set h_loc_22995 : ℕ → Fin n → Fin n → Space_1 n → ℂ := fun k j l y => α y l * h_loc_4862 k y j - α y j * h_loc_4862 k y l
    with h_loc_9386
  have hFc : ∀ k, Continuous (fun y => fderiv ℝ (fun z => (η k z : ℂ)) y) := fun k =>
    (hη k).1.continuous_fderiv (by simp)
  have h_cont_41 : ∀ k j, Continuous fun y => integral_instance k y j := fun k j => by
    have := hFc k; simp only [h_loc_23140, exists_real_invertible_intertwiner]; fun_prop
  have h_cont_16 : ∀ k j, Continuous fun y => h_loc_4862 k y j := fun k j => by
    have := hFc k; simp only [h_loc_21944, directional_derivative]; fun_prop
  have h_measurable_40 : AEStronglyMeasurable ψ (volume.restrict Ω) := hψ.continuousOn.aestronglyMeasurable h_measurable_35
  have h_measurable_34 : AEStronglyMeasurable φ (volume.restrict Ω) := hφ.continuousOn.aestronglyMeasurable h_measurable_35
  have h_measurable_6 : ∀ j, AEStronglyMeasurable (fun y => α y j) (volume.restrict Ω) := fun j =>
    (continuous_apply j).comp_aestronglyMeasurable hα
  have ev : ∀ y ∈ Ω, ∀ᶠ k in atTop, η k y = 1 ∧ fderiv ℝ (fun z => (η k z : ℂ)) y = 0 := by
    intro y hy
    obtain ⟨k₀, hk₀⟩ := (h_loc_6048 y hy).2
    filter_upwards [eventually_ge_atTop k₀] with k hk
    have hloc : (fun z => (η k z : ℂ)) =ᶠ[𝓝 y] fun _ => (1 : ℂ) := hk₀.mono fun z hz => by simp [hz k hk]
    exact ⟨hk₀.self_of_nhds k hk, by rw [hloc.fderiv_eq]; simp⟩
  set B := max b 0 with h_arg_4920
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ y ∈ Ω, ∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ B * Real.exp (ψ y) := fun y hy k =>
    ((h_loc_6048 y hy).1 k).trans (by gcongr; exact le_max_left _ _)
  have h_le_7326 : ∀ y ∈ Ω, ∀ k j, ‖integral_instance k y j‖ ^ 2 ≤ B * Real.exp (ψ y) := by
    intro y hy k j
    have h1 := norm_intertwiner_le_fderiv_mul (h_diff_3 k y) (drop_nonpos_of_zero_direction j)
    have ha := norm_direction_le_one j
    calc ‖integral_instance k y j‖ ^ 2 ≤ (‖fderiv ℝ (η k) y‖ * 1) ^ 2 := by
          gcongr; exact h1.trans (by gcongr)
      _ ≤ _ := by simpa using hB y hy k
  have h_le_8511 : ∀ y ∈ Ω, ∀ k j, ‖h_loc_4862 k y j‖ ^ 2 ≤ B * Real.exp (ψ y) := by
    intro y hy k j
    have h1 := norm_directional_derivative_le_fderiv_mul (h_diff_3 k y) (drop_nonpos_of_zero_direction j)
    have ha := norm_direction_le_one j
    calc ‖h_loc_4862 k y j‖ ^ 2 ≤ (‖fderiv ℝ (η k) y‖ * 1) ^ 2 := by
          gcongr; exact h1.trans (by gcongr)
      _ ≤ _ := by simpa using hB y hy k
  have h_ne_68 : ∫⁻ y in Ω, ENNReal.ofReal (exists_bounded_radical_certificate (α y) * Real.exp (-(φ y - ψ y))) ≠ ⊤ := by
    simpa [paired_integrals_eq_diagonal] using h_loc_3810.ne
  have h_loc_5260 : paired_integrals_eq_diagonal Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ) =
      ∫⁻ y in Ω, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) := by
    simp only [paired_integrals_eq_diagonal, Pi.sub_apply, nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
  have h_ne_114 : ∫⁻ y in Ω, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) ≠ ⊤ := by
    rw [← h_loc_5260]; exact h_le_2284.ne
  have h_measurable_14 : AEMeasurable (fun y => ENNReal.ofReal (exists_bounded_radical_certificate (α y) * Real.exp (-(φ y - ψ y))))
      (volume.restrict Ω) := by
    refine ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable ?_)
    refine AEStronglyMeasurable.mul ?_ (Real.continuous_exp.comp_aestronglyMeasurable (h_measurable_34.sub h_measurable_40).neg)
    unfold exists_bounded_radical_certificate
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (h_measurable_6 j).norm.pow 2
  have h_le_5400 : ∀ y, Real.exp (-ψ y) ^ 2 * Real.exp (ψ y) * Real.exp (-(φ y - 2 * ψ y)) =
      Real.exp (-(φ y - ψ y)) := fun y => by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have h_le_3087 : ∀ y, Real.exp (ψ y) * Real.exp (-φ y) = Real.exp (-(φ y - ψ y)) := fun y => by
    rw [← Real.exp_add]; ring_nf
  have exists_log_height_bound_of_monic : ∀ k, ∀ y ∈ Ω, ‖integer_matrix_certificate_spec k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) ≤
      2 * (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) + 2 * (n * B) * (exists_bounded_radical_certificate (α y) * Real.exp (-(φ y - ψ y))) := by
    intro k y hy
    have h_le_3447 := h_arg_5993 k y
    have hs : ‖∑ j, α y j * integral_instance k y j‖ ^ 2 ≤ exists_bounded_radical_certificate (α y) * (n * (B * Real.exp (ψ y))) := by
      refine (norm_sum_mul_sq_le _ _).trans ?_
      gcongr
      · unfold exists_bounded_radical_certificate; positivity
      · unfold exists_bounded_radical_certificate
        calc ∑ j, ‖integral_instance k y j‖ ^ 2 ≤ ∑ _j : Fin n, B * Real.exp (ψ y) :=
              Finset.sum_le_sum fun j _ => h_le_7326 y hy k j
          _ = _ := by simp
    have mem_base_of_mem_dvr_localizations : ‖(η k y : ℂ) * t y‖ ^ 2 ≤ ‖t y‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h_le_3447.1]
      have : η k y * ‖t y‖ ≤ ‖t y‖ := mul_le_of_le_one_left (norm_nonneg _) h_le_3447.2
      exact pow_le_pow_left₀ (mul_nonneg h_le_3447.1 (norm_nonneg _)) this 2
    have h2 : ‖(Real.exp (-ψ y) : ℂ) * ∑ j, α y j * integral_instance k y j‖ ^ 2 =
        Real.exp (-ψ y) ^ 2 * ‖∑ j, α y j * integral_instance k y j‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; ring
    have h_loc_17422 : ‖integer_matrix_certificate_spec k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) ≤
        2 * (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) + 2 * (n * B) * (exists_bounded_radical_certificate (α y) * Real.exp (-(φ y - ψ y))) := by
      have hsub := norm_sub_sq_le_1 ((η k y : ℂ) * t y) ((Real.exp (-ψ y) : ℂ) * ∑ j, α y j * integral_instance k y j)
      rw [h2] at hsub
      have he := Real.exp_pos (-(φ y - 2 * ψ y))
      have intertwine_transformed_operator := Real.exp_pos (-ψ y)
      rw [← h_le_5400 y]
      have h_loc_16538 : 0 ≤ exists_bounded_radical_certificate (α y) := by unfold exists_bounded_radical_certificate; positivity
      have key : ‖integer_matrix_certificate_spec k y‖ ^ 2 ≤ 2 * ‖t y‖ ^ 2 +
          2 * (Real.exp (-ψ y) ^ 2 * (exists_bounded_radical_certificate (α y) * (n * (B * Real.exp (ψ y))))) := by
        refine hsub.trans ?_
        gcongr
      calc ‖integer_matrix_certificate_spec k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) ≤ (2 * ‖t y‖ ^ 2 +
          2 * (Real.exp (-ψ y) ^ 2 * (exists_bounded_radical_certificate (α y) * (n * (B * Real.exp (ψ y)))))) *
            Real.exp (-(φ y - 2 * ψ y)) := by gcongr
        _ = _ := by ring
    exact h_loc_17422
  have h_le_4960 : ∀ k j l, ∀ y ∈ Ω, ‖h_loc_22995 k j l y‖ ^ 2 * Real.exp (-φ y) ≤ 4 * B * (exists_bounded_radical_certificate (α y) * Real.exp (-(φ y - ψ y))) := by
    intro k j l y hy
    have hsub := norm_sub_sq_le_1 (α y l * h_loc_4862 k y j) (α y j * h_loc_4862 k y l)
    simp only [norm_mul, mul_pow] at hsub
    have h1 := norm_sq_le_coordinate_bound (α y) l
    have h2 := norm_sq_le_coordinate_bound (α y) j
    have h3 := h_le_8511 y hy k j
    have h4 := h_le_8511 y hy k l
    have h_loc_17422 : ‖h_loc_22995 k j l y‖ ^ 2 * Real.exp (-φ y) ≤ 4 * B * (exists_bounded_radical_certificate (α y) * Real.exp (-(φ y - ψ y))) := by
      rw [← h_le_3087 y]
      have he := Real.exp_pos (-φ y)
      have key : ‖h_loc_22995 k j l y‖ ^ 2 ≤ 4 * B * (exists_bounded_radical_certificate (α y) * Real.exp (ψ y)) := by
        refine hsub.trans ?_
        have h_loc_16538 : 0 ≤ exists_bounded_radical_certificate (α y) := by unfold exists_bounded_radical_certificate; positivity
        have hBe : 0 ≤ B * Real.exp (ψ y) := by positivity
        nlinarith [mul_le_mul h1 h3 (by positivity) h_loc_16538, mul_le_mul h2 h4 (by positivity) h_loc_16538]
      calc _ ≤ 4 * B * (exists_bounded_radical_certificate (α y) * Real.exp (ψ y)) * Real.exp (-φ y) := by gcongr
        _ = _ := by ring
    exact h_loc_17422
  have h_measurable_26 : ∀ k, AEStronglyMeasurable (integer_matrix_certificate_spec k) (volume.restrict Ω) := by
    intro k
    have h1 : AEStronglyMeasurable (fun y => (η k y : ℂ) * t y) (volume.restrict Ω) :=
      (Complex.continuous_ofReal.comp (h_loc_22427 k).continuous).aestronglyMeasurable.mul ht
    have h2 : AEStronglyMeasurable (fun y => (Real.exp (-ψ y) : ℂ) * ∑ j, α y j * integral_instance k y j)
        (volume.restrict Ω) := by
      refine (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Real.continuous_exp.comp_aestronglyMeasurable h_measurable_40.neg)).mul ?_
      exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (h_measurable_6 j).mul (h_cont_41 k j).aestronglyMeasurable
    exact h1.sub h2
  have hbt : ∀ k, ∀ y ∈ Ω, ENNReal.ofReal (‖integer_matrix_certificate_spec k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) ≤ (fun y => 2 * ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
        2 * ENNReal.ofReal (n * B) * ENNReal.ofReal (exists_bounded_radical_certificate (α y) * Real.exp (-(φ y - ψ y)))) y := by
    intro k y hy
    have h_loc_17422 := exists_log_height_bound_of_monic k y hy
    calc ENNReal.ofReal (‖integer_matrix_certificate_spec k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) ≤ ENNReal.ofReal
          (2 * (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
            2 * (n * B) * (exists_bounded_radical_certificate (α y) * Real.exp (-(φ y - ψ y)))) := ENNReal.ofReal_le_ofReal h_loc_17422
      _ = _ := by
        have h_loc_16538 : 0 ≤ exists_bounded_radical_certificate (α y) := by unfold exists_bounded_radical_certificate; positivity
        have hnB : 0 ≤ (n : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB0
        have hX : 0 ≤ ‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) := by positivity
        have hY : 0 ≤ exists_bounded_radical_certificate (α y) * Real.exp (-(φ y - ψ y)) := by positivity
        rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (mul_nonneg zero_le_two hnB) hY),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (mul_nonneg zero_le_two hnB),
          ENNReal.ofReal_mul zero_le_two]
        simp
  have h_loc_2815 : ∫⁻ y in Ω, (fun y => 2 * ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
        2 * ENNReal.ofReal (n * B) * ENNReal.ofReal (exists_bounded_radical_certificate (α y) * Real.exp (-(φ y - ψ y)))) y ≠ ⊤ := by
    beta_reduce
    have hm1 : AEMeasurable (fun y => ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))))
        (volume.restrict Ω) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable
        ((ht.norm.pow 2).mul (Real.continuous_exp.comp_aestronglyMeasurable
          (h_measurable_34.sub (h_measurable_40.const_mul 2)).neg)))
    rw [lintegral_add_left' (hm1.const_mul _),
      lintegral_const_mul' _ _ (by simp),
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) h_ne_114,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) h_ne_68⟩
  have hbg : ∀ k j l, ∀ y ∈ Ω, ENNReal.ofReal (‖h_loc_22995 k j l y‖ ^ 2 * Real.exp (-φ y)) ≤ (fun y => 4 * ENNReal.ofReal B * ENNReal.ofReal (exists_bounded_radical_certificate (α y) * Real.exp (-(φ y - ψ y)))) y := by
    intro k j l y hy
    have h_loc_17422 := h_le_4960 k j l y hy
    calc ENNReal.ofReal (‖h_loc_22995 k j l y‖ ^ 2 * Real.exp (-φ y)) ≤
          ENNReal.ofReal (4 * B * (exists_bounded_radical_certificate (α y) * Real.exp (-(φ y - ψ y)))) := ENNReal.ofReal_le_ofReal h_loc_17422
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
        simp
  have h_le_422 : ∫⁻ y in Ω, (fun y => 4 * ENNReal.ofReal B * ENNReal.ofReal (exists_bounded_radical_certificate (α y) * Real.exp (-(φ y - ψ y)))) y ≠ ⊤ := by
    beta_reduce
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) h_ne_68
  have h_measurable_56 : ∀ k, AEStronglyMeasurable (h_loc_3514 k) (volume.restrict Ω) := fun k =>
    ((Complex.continuous_ofReal.comp (h_loc_22427 k).continuous).aestronglyMeasurable).smul hα
  have h_measurable_20 : ∀ k j l, AEStronglyMeasurable (h_loc_22995 k j l) (volume.restrict Ω) := fun k j l =>
    ((h_measurable_6 l).mul (h_cont_16 k j).aestronglyMeasurable).sub ((h_measurable_6 j).mul (h_cont_16 k l).aestronglyMeasurable)
  have h_mem_816 : ∀ k y, y ∉ tsupport (fun z => (η k z : ℂ)) →
      h_loc_3514 k y = 0 ∧ integer_matrix_certificate_spec k y = 0 ∧ ∀ j l, h_loc_22995 k j l y = 0 := by
    intro k y hy
    have h2 := fderiv_eq_zero_of_not_mem_tsupport hy
    have h1 : η k y = 0 := by simpa using image_eq_zero_of_notMem_tsupport hy
    exact ⟨by simp [h_ne_6, h1], by simp [exists_spanning_coordinates, h_loc_23140, exists_real_invertible_intertwiner, h1, h2], fun j l => by simp [h_loc_9386, h_loc_21944, directional_derivative, h2]⟩
  have h_loc_3201 : ∀ {E : Type} [NormedAddCommGroup E] (f : Space_1 n → E),
      AEStronglyMeasurable f (volume.restrict Ω) → (∀ y ∉ Ω, f y = 0) → AEStronglyMeasurable f volume := by
    intro E _ f hf h0
    have : Ω.indicator f = f := indicator_eq_self.2 fun y hy => by
      by_contra h; exact hy (h0 y h)
    rw [← this]; exact (aestronglyMeasurable_indicator_iff h_measurable_35).2 hf
  have hfin : ∀ (k : ℕ) (f w : Space_1 n → ℝ) (G : Space_1 n → ENNReal), ContinuousOn w Ω →
      (∀ y ∉ tsupport (fun z => (η k z : ℂ)), f y = 0) → (∀ y, 0 ≤ f y) →
      (∀ y ∈ Ω, ENNReal.ofReal (f y * Real.exp (-w y)) ≤ G y) → ∫⁻ y in Ω, G y ≠ ⊤ →
      ∫⁻ y, ENNReal.ofReal (f y) < ⊤ := by
    intro k f w G hw eq_zero_of_rat_mul_integral h_le_12 hfG hG
    have hC : IsCompact (tsupport (fun z => (η k z : ℂ))) := (hη k).2.1
    have h_loc_4189 := (hη k).2.2
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn ((Real.continuous_exp.comp_continuousOn hw).mono h_loc_4189)
    have hsub : (fun y => ENNReal.ofReal (f y)).support ⊆ Ω := fun y hy => by
      by_contra h
      exact hy (by simp [eq_zero_of_rat_mul_integral y fun h' => h (h_loc_4189 h')])
    rw [← setLIntegral_eq_of_support_subset hsub]
    calc ∫⁻ y in Ω, ENNReal.ofReal (f y) ≤ ∫⁻ y in Ω, G y * ENNReal.ofReal (max M 0) := by
          refine setLIntegral_mono' h_measurable_35 fun y hy => ?_
          by_cases h_loc_14410 : y ∈ tsupport (fun z => (η k z : ℂ))
          · have h1 : Real.exp (w y) ≤ max M 0 := by
              have := hM y h_loc_14410
              simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
              exact this.trans (le_max_left _ _)
            have h2 : f y = f y * Real.exp (-w y) * Real.exp (w y) := by
              rw [mul_assoc, ← Real.exp_add]; simp
            have h3 : f y ≤ f y * Real.exp (-w y) * max M 0 := by
              calc f y = f y * Real.exp (-w y) * Real.exp (w y) := h2
                _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg (h_le_12 y) (Real.exp_pos _).le)
            calc ENNReal.ofReal (f y) ≤ ENNReal.ofReal (f y * Real.exp (-w y) * max M 0) :=
                  ENNReal.ofReal_le_ofReal h3
              _ = ENNReal.ofReal (f y * Real.exp (-w y)) * ENNReal.ofReal (max M 0) :=
                  ENNReal.ofReal_mul' (le_max_right _ _)
              _ ≤ _ := mul_le_mul_left (hfG y hy) _
          · simp [eq_zero_of_rat_mul_integral y h_loc_14410]
      _ = (∫⁻ y in Ω, G y) * ENNReal.ofReal (max M 0) := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top hG.lt_top ENNReal.ofReal_lt_top
  have h_ne_120 : ∀ j, ∫⁻ y in Ω, ENNReal.ofReal (‖α y j‖ ^ 2 * Real.exp (-(φ y - ψ y))) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top h_ne_68 (lintegral_mono fun y => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (norm_sq_le_coordinate_bound _ _) (Real.exp_pos _).le))
  have h_cont_39 : ContinuousOn (fun y => (Real.exp (-(φ y - ψ y)) : ℂ)) Ω :=
    Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hφ.continuousOn.sub hψ.continuousOn).neg)
  have h_cont_55 : ContinuousOn (fun y => (Real.exp (-(φ y - 2 * ψ y)) : ℂ)) Ω :=
    Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)).neg)
  have h_le_3 : ∀ k y, exists_bounded_radical_certificate (h_loc_3514 k y) ≤ exists_bounded_radical_certificate (α y) := by
    intro k y
    unfold exists_bounded_radical_certificate
    refine Finset.sum_le_sum fun i _ => ?_
    have := h_arg_5993 k y
    simp only [h_ne_6, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [this.1, this.2])
  have step : ∀ k, ∫⁻ y in Ω, ENNReal.ofReal (mem_weight_subgroup_of_block_diagonal φ₀ y (h_loc_3514 k y) * Real.exp (-φ y)) ≤
      2 * (∫⁻ y in Ω, ENNReal.ofReal (‖integer_matrix_certificate_spec k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ l, ∫⁻ y in Ω, ENNReal.ofReal (‖h_loc_22995 k j l y‖ ^ 2 * Real.exp (-φ y))) / 2 := by
    intro k
    set BoundedProjectionData := tsupport (fun z => (η k z : ℂ)) with hCs
    have hC : IsCompact BoundedProjectionData := (hη k).2.1
    have h_loc_4189 : BoundedProjectionData ⊆ Ω := (hη k).2.2
    obtain ⟨K, hK⟩ : ∃ K, ∀ᶠ z in 𝓝ˢ BoundedProjectionData, η K z = 1 := by
      obtain ⟨K, hK⟩ := hC.elim_directed_cover (fun K => interior {z | ∀ k' ≥ K, η k' z = 1})
        (fun _ => isOpen_interior) (fun y hy => by
          obtain ⟨k₀, hk₀⟩ := (h_loc_6048 y (h_loc_4189 hy)).2
          exact mem_iUnion.2 ⟨k₀, mem_interior_iff_mem_nhds.2 hk₀⟩)
        (Monotone.directed_le fun K K' hKK' => interior_mono fun z hz k' hk' => hz k' (hKK'.trans hk'))
      exact ⟨K, Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 hK)
        fun z hz => interior_subset hz K le_rfl⟩
    have hoff : ∀ y ∉ Ω, y ∉ BoundedProjectionData := fun y hy h => hy (h_loc_4189 h)
    have h_mem_1604 : ∀ θ, analytic_on_domain_1 Ω θ → ∫ y, (∑ j, h_loc_3514 k y j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
        ∫ y, integer_matrix_certificate_spec k y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) := by
      intro θ hθ
      set θ' : Space_1 n → ℂ := fun z => (η k z : ℂ) * θ z with h_loc_10794
      have h_loc_3073 : analytic_on_domain_1 Ω θ' := DerivativeEstimates.analytic_domain_smooth_mul h_mem_2487 (hη k).1.contDiffOn hθ
      have h_loc_20070 : ∀ y, DifferentiableAt ℝ θ y := fun y => hθ.1.differentiable (by simp) y
      have h_diff_14 : ∀ y, DifferentiableAt ℝ (fun z => (η k z : ℂ)) y := fun y =>
        (hη k).1.differentiable (by simp) y
      have h_loc_11417 : ∀ y v, exists_real_invertible_intertwiner θ' y v = η k y * exists_real_invertible_intertwiner θ y v + θ y * exists_real_invertible_intertwiner (fun z => (η k z : ℂ)) y v := by
        intro y v
        have : fderiv ℝ θ' y = (η k y : ℂ) • fderiv ℝ θ y + θ y • fderiv ℝ (fun z => (η k z : ℂ)) y :=
          fderiv_mul (h_diff_14 y) (h_loc_20070 y)
        simp only [exists_real_invertible_intertwiner, this, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      have E : ∀ y, (Real.exp (-ψ y) : ℂ) * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) =
          (Real.exp (-(φ y - ψ y)) : ℂ) := fun y => by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
      set ProductCoordinateModel : Space_1 n → ℂ := fun y => ∑ j, α y j * (θ y * integral_instance k y j * (Real.exp (-(φ y - ψ y)) : ℂ))
        with hBf
      have hsum : ∀ y (c : ℂ), ∑ j, α y j * (θ y * integral_instance k y j * c) = (∑ j, α y j * integral_instance k y j) * (θ y * c) :=
        fun y c => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      have uniform_polynomial_relations : ∀ y, (∑ j, h_loc_3514 k y j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
          (∑ j, α y j * exists_real_invertible_intertwiner θ' y (drop_nonpos_of_zero_direction j)) * (Real.exp (-(φ y - ψ y)) : ℂ) - ProductCoordinateModel y := by
        intro y
        have h1 : ∑ j, α y j * exists_real_invertible_intertwiner θ' y (drop_nonpos_of_zero_direction j) =
            ∑ j, h_loc_3514 k y j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j) + (∑ j, α y j * integral_instance k y j) * θ y := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by
            simp only [h_loc_11417, h_ne_6, h_loc_23140, Pi.smul_apply, smul_eq_mul]; ring
        rw [h1]; simp only [hBf, hsum]; ring
      have add_two_pow_le_pow : ∀ y, integer_matrix_certificate_spec k y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) =
          t y * θ' y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) - ProductCoordinateModel y := by
        intro y
        simp only [hBf, exists_spanning_coordinates, h_loc_10794, hsum, ← E y]
        ring
      have hcomp : ∀ f : Space_1 n → ℂ, ContinuousOn f Ω → ∀ {c : Space_1 n → ℂ} (hc : Continuous c),
          (∀ y ∉ tsupport θ, c y = 0) → ∀ j, Integrable (fun y => α y j * (c y * f y)) (volume.restrict Ω) :=
        fun f hf c hc hc0 j => weighted_integral_compact_estimate h_measurable_35 hθ.2.1 hθ.2.2 (h_measurable_6 j)
          (w := fun y => φ y - ψ y) (hφ.continuousOn.sub hψ.continuousOn) (h_ne_120 j)
          (hc.continuousOn.mul hf) (fun y hy => by simp [hc0 y hy])
      have hBi : Integrable ProductCoordinateModel (volume.restrict Ω) := by
        refine integrable_finsetSum _ fun j _ => ?_
        have := hcomp _ h_cont_39 (c := fun y => θ y * integral_instance k y j) ((hθ.1.continuous).mul (h_cont_41 k j))
          (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]) j
        simpa [mul_assoc] using this
      have h_le_8091 : Integrable (fun y => (∑ j, α y j * exists_real_invertible_intertwiner θ' y (drop_nonpos_of_zero_direction j)) * (Real.exp (-(φ y - ψ y)) : ℂ))
          (volume.restrict Ω) := by
        simp only [Finset.sum_mul]
        refine integrable_finsetSum _ fun j _ => ?_
        have hc : Continuous fun y => exists_real_invertible_intertwiner θ' y (drop_nonpos_of_zero_direction j) := by
          have := h_loc_3073.1.continuous_fderiv (by simp); simp only [exists_real_invertible_intertwiner]; fun_prop
        have := weighted_integral_compact_estimate h_measurable_35 h_loc_3073.2.1 h_loc_3073.2.2 (h_measurable_6 j)
          (w := fun y => φ y - ψ y) (hφ.continuousOn.sub hψ.continuousOn) (h_ne_120 j)
          (hc.continuousOn.mul h_cont_39) (fun y hy => by simp [exists_real_invertible_intertwiner, fderiv_eq_zero_of_not_mem_tsupport hy])
        simpa [mul_assoc] using this
      have hTi : Integrable (fun y => t y * θ' y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ)) (volume.restrict Ω) := by
        have := weighted_integral_compact_estimate h_measurable_35 h_loc_3073.2.1 h_loc_3073.2.2 ht
          (w := fun y => φ y - 2 * ψ y) (hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)) h_ne_114
          (h_loc_3073.1.continuous.continuousOn.mul h_cont_55) (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
        simpa [mul_assoc] using this
      calc ∫ y, (∑ j, h_loc_3514 k y j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j)) * (Real.exp (-(φ y - ψ y)) : ℂ)
          = ∫ y in Ω, (∑ j, h_loc_3514 k y j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j)) * (Real.exp (-(φ y - ψ y)) : ℂ) :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
              simp [(h_mem_816 k y (hoff y hy)).1]).symm
        _ = ∫ y in Ω, ((∑ j, α y j * exists_real_invertible_intertwiner θ' y (drop_nonpos_of_zero_direction j)) * (Real.exp (-(φ y - ψ y)) : ℂ) - ProductCoordinateModel y) := by
            simp_rw [uniform_polynomial_relations]
        _ = ∫ y in Ω, (t y * θ' y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) - ProductCoordinateModel y) := by
            rw [integral_sub h_le_8091 hBi, integral_sub hTi hBi, hT θ' h_loc_3073]
        _ = ∫ y in Ω, integer_matrix_certificate_spec k y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) := by simp_rw [add_two_pow_le_pow]
        _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
              simp [(h_mem_816 k y (hoff y hy)).2.1]
    have h_mem_2526 : ∀ θ, analytic_on_domain_1 Ω θ → ∀ j l, ∫ y, h_loc_22995 k j l y * θ y =
        -∫ y, (h_loc_3514 k y l * directional_derivative θ y (drop_nonpos_of_zero_direction j) - h_loc_3514 k y j * directional_derivative θ y (drop_nonpos_of_zero_direction l)) := by
      intro θ hθ j l
      set θ' : Space_1 n → ℂ := fun z => (η k z : ℂ) * θ z with h_loc_10794
      have h_loc_3073 : analytic_on_domain_1 Ω θ' := DerivativeEstimates.analytic_domain_smooth_mul h_mem_2487 (hη k).1.contDiffOn hθ
      have h_loc_20070 : ∀ y, DifferentiableAt ℝ θ y := fun y => hθ.1.differentiable (by simp) y
      have h_diff_14 : ∀ y, DifferentiableAt ℝ (fun z => (η k z : ℂ)) y := fun y =>
        (hη k).1.differentiable (by simp) y
      have hdb : ∀ y v, directional_derivative θ' y v = η k y * directional_derivative θ y v + θ y * directional_derivative (fun z => (η k z : ℂ)) y v := by
        intro y v
        have : fderiv ℝ θ' y = (η k y : ℂ) • fderiv ℝ θ y + θ y • fderiv ℝ (fun z => (η k z : ℂ)) y :=
          fderiv_mul (h_diff_14 y) (h_loc_20070 y)
        simp only [directional_derivative, this, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      have exists_uniform_valuation_bound_of_is_algebraic : ∀ y, α y l * directional_derivative θ' y (drop_nonpos_of_zero_direction j) - α y j * directional_derivative θ' y (drop_nonpos_of_zero_direction l) =
          (h_loc_3514 k y l * directional_derivative θ y (drop_nonpos_of_zero_direction j) - h_loc_3514 k y j * directional_derivative θ y (drop_nonpos_of_zero_direction l)) + h_loc_22995 k j l y * θ y := by
        intro y; simp only [hdb, h_ne_6, h_loc_9386, h_loc_21944, Pi.smul_apply, smul_eq_mul]; ring
      have h_cont_113 : ∀ i, Continuous fun y => directional_derivative θ y (drop_nonpos_of_zero_direction i) := fun i => by
        have := hθ.1.continuous_fderiv (by simp); simp only [directional_derivative]; fun_prop
      have h_cont_70 : Continuous fun y => (η k y : ℂ) := Complex.continuous_ofReal.comp (h_loc_22427 k).continuous
      have hP1 : ∀ a b, Integrable (fun y => h_loc_3514 k y a * directional_derivative θ y (drop_nonpos_of_zero_direction b)) (volume.restrict Ω) := by
        intro a b
        have := weighted_integral_compact_estimate h_measurable_35 hθ.2.1 hθ.2.2 (h_measurable_6 a) (w := fun y => φ y - ψ y)
          (hφ.continuousOn.sub hψ.continuousOn) (h_ne_120 a) ((h_cont_70.mul (h_cont_113 b)).continuousOn)
          (fun y hy => by simp [directional_derivative, fderiv_eq_zero_of_not_mem_tsupport hy])
        refine this.congr (ae_of_all _ fun y => ?_)
        show α y a * ((η k y : ℂ) * directional_derivative θ y (drop_nonpos_of_zero_direction b)) = ((η k y : ℂ) • α y) a * directional_derivative θ y (drop_nonpos_of_zero_direction b)
        rw [Pi.smul_apply, smul_eq_mul]; ring
      have h_loc_3705 : ∀ a b, Integrable (fun y => α y a * h_loc_4862 k y b * θ y) (volume.restrict Ω) := by
        intro a b
        have := weighted_integral_compact_estimate h_measurable_35 hθ.2.1 hθ.2.2 (h_measurable_6 a) (w := fun y => φ y - ψ y)
          (hφ.continuousOn.sub hψ.continuousOn) (h_ne_120 a) (((h_cont_16 k b).mul hθ.1.continuous).continuousOn)
          (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
        refine this.congr (ae_of_all _ fun y => ?_)
        show α y a * (h_loc_4862 k y b * θ y) = α y a * h_loc_4862 k y b * θ y
        ring
      have hPi : Integrable (fun y => h_loc_3514 k y l * directional_derivative θ y (drop_nonpos_of_zero_direction j) - h_loc_3514 k y j * directional_derivative θ y (drop_nonpos_of_zero_direction l))
          (volume.restrict Ω) := (hP1 l j).sub (hP1 j l)
      have hQi : Integrable (fun y => h_loc_22995 k j l y * θ y) (volume.restrict Ω) :=
        ((h_loc_3705 l j).sub (h_loc_3705 j l)).congr (ae_of_all _ fun y => by
          show α y l * h_loc_4862 k y j * θ y - α y j * h_loc_4862 k y l * θ y = (α y l * h_loc_4862 k y j - α y j * h_loc_4862 k y l) * θ y
          ring)
      have h0 := hS θ' h_loc_3073 j l
      simp_rw [exists_uniform_valuation_bound_of_is_algebraic] at h0
      rw [integral_add hPi hQi] at h0
      have e1 : ∫ y in Ω, h_loc_22995 k j l y * θ y = ∫ y, h_loc_22995 k j l y * θ y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          simp [(h_mem_816 k y (hoff y hy)).2.2 j l]
      have e2 : ∫ y in Ω, (h_loc_3514 k y l * directional_derivative θ y (drop_nonpos_of_zero_direction j) - h_loc_3514 k y j * directional_derivative θ y (drop_nonpos_of_zero_direction l)) =
          ∫ y, (h_loc_3514 k y l * directional_derivative θ y (drop_nonpos_of_zero_direction j) - h_loc_3514 k y j * directional_derivative θ y (drop_nonpos_of_zero_direction l)) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          simp [(h_mem_816 k y (hoff y hy)).1]
      rw [← e1, ← e2]
      linear_combination h0
    have key := DifferentiableContinuityAt.smooth_differential_comparison_1 hW h_mem_2487 h_arg_12487 hφ₀ hφ hψ h_loc_1296 hC h_loc_4189 (hη K) hK (h_loc_3514 k) (integer_matrix_certificate_spec k) (h_loc_22995 k)
      (h_loc_3201 _ (h_measurable_56 k) fun y hy => (h_mem_816 k y (hoff y hy)).1)
      (h_loc_3201 _ (h_measurable_26 k) fun y hy => (h_mem_816 k y (hoff y hy)).2.1)
      (fun j l => h_loc_3201 _ (h_measurable_20 k j l) fun y hy => (h_mem_816 k y (hoff y hy)).2.2 j l)
      (fun y hy => (h_mem_816 k y hy).1) (fun y hy => (h_mem_816 k y hy).2.1) (fun y hy j l => (h_mem_816 k y hy).2.2 j l)
      (hfin k (fun y => exists_bounded_radical_certificate (h_loc_3514 k y)) (fun y => φ y - ψ y)
        (fun y => ENNReal.ofReal (exists_bounded_radical_certificate (α y) * Real.exp (-(φ y - ψ y))))
        (hφ.continuousOn.sub hψ.continuousOn) (fun y hy => by simp [(h_mem_816 k y hy).1, exists_bounded_radical_certificate])
        (fun y => by unfold exists_bounded_radical_certificate; positivity)
        (fun y _ => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h_le_3 k y) (Real.exp_pos _).le))
        h_ne_68)
      (hfin k (fun y => ‖integer_matrix_certificate_spec k y‖ ^ 2) (fun y => φ y - 2 * ψ y) _
        (hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn))
        (fun y hy => by simp [(h_mem_816 k y hy).2.1]) (fun y => by positivity) (hbt k) h_loc_2815)
      (fun j l => hfin k (fun y => ‖h_loc_22995 k j l y‖ ^ 2) φ _ hφ.continuousOn
        (fun y hy => by simp [(h_mem_816 k y hy).2.2 j l]) (fun y => by positivity) (hbg k j l) h_le_422)
      h_mem_1604 h_mem_2526
    have toΩ : ∀ f : Space_1 n → ENNReal, (∀ y ∉ BoundedProjectionData, f y = 0) → ∫⁻ y, f y = ∫⁻ y in Ω, f y :=
      fun f hf => (setLIntegral_eq_of_support_subset fun y hy => by
        by_contra h; exact hy (hf y fun h' => h (h_loc_4189 h'))).symm
    rw [toΩ _ (fun y hy => by simp [(h_mem_816 k y hy).1, mem_weight_subgroup_of_block_diagonal]),
      toΩ _ (fun y hy => by simp [(h_mem_816 k y hy).2.1])] at key
    have h_loc_22834 : ∀ j l, ∫⁻ y, ENNReal.ofReal (‖h_loc_22995 k j l y‖ ^ 2 * Real.exp (-φ y)) =
        ∫⁻ y in Ω, ENNReal.ofReal (‖h_loc_22995 k j l y‖ ^ 2 * Real.exp (-φ y)) := fun j l =>
      toΩ _ (fun y hy => by simp [(h_mem_816 k y hy).2.2 j l])
    simp only [h_loc_22834] at key
    exact key
  have integral_bound_of_pointwise_limit : ∫⁻ y in Ω, ENNReal.ofReal (mem_weight_subgroup_of_block_diagonal φ₀ y (α y) * Real.exp (-φ y)) ≤
      liminf (fun k => ∫⁻ y in Ω, ENNReal.ofReal (mem_weight_subgroup_of_block_diagonal φ₀ y (h_loc_3514 k y) * Real.exp (-φ y))) atTop := by
    have hm : ∀ k, AEMeasurable (fun y => ENNReal.ofReal (mem_weight_subgroup_of_block_diagonal φ₀ y (h_loc_3514 k y) * Real.exp (-φ y)))
        (volume.restrict Ω) := by
      intro k
      have h_measurable_56 : AEStronglyMeasurable (h_loc_3514 k) (volume.restrict Ω) :=
        ((Complex.continuous_ofReal.comp (h_loc_22427 k).continuous).aestronglyMeasurable).smul hα
      have := (ae_strongly_measurable_block_derivative h_mem_2487 h_arg_12487 h_measurable_56).mul (Real.continuous_exp.comp_aestronglyMeasurable h_measurable_34.neg)
      exact ENNReal.measurable_ofReal.comp_aemeasurable this.aemeasurable
    calc _ = ∫⁻ y in Ω, liminf (fun k => ENNReal.ofReal (mem_weight_subgroup_of_block_diagonal φ₀ y (h_loc_3514 k y) * Real.exp (-φ y))) atTop := by
          refine lintegral_congr_ae (ae_restrict_of_forall_mem h_measurable_35 fun y hy => ?_)
          refine (Tendsto.liminf_eq ?_).symm
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [ev y hy] with k hk
          simp [h_ne_6, hk.1]
      _ ≤ _ := lintegral_liminf_le' hm
  have h_loc_18461 : Tendsto (fun k => ∫⁻ y in Ω, ENNReal.ofReal (‖integer_matrix_certificate_spec k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))))
      atTop (𝓝 (paired_integrals_eq_diagonal Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ))) := by
    rw [h_loc_5260]
    refine tendsto_lintegral_of_dominated_convergence'
      (fun y => 2 * ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
        2 * ENNReal.ofReal (n * B) * ENNReal.ofReal (exists_bounded_radical_certificate (α y) * Real.exp (-(φ y - ψ y)))) ?_ ?_ ?_ ?_
    · intro k
      refine ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable ?_)
      exact ((h_measurable_26 k).norm.pow 2).mul
        (Real.continuous_exp.comp_aestronglyMeasurable (h_measurable_34.sub (h_measurable_40.const_mul 2)).neg)
    · intro k
      refine ae_restrict_of_forall_mem h_measurable_35 fun y hy => ?_
      exact hbt k y hy
    · exact h_loc_2815
    · refine ae_restrict_of_forall_mem h_measurable_35 fun y hy => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ev y hy] with k hk
      simp [exists_spanning_coordinates, h_loc_23140, exists_real_invertible_intertwiner, hk.1, hk.2]
  have h_loc_23036 : ∀ j l, Tendsto (fun k => ∫⁻ y in Ω, ENNReal.ofReal (‖h_loc_22995 k j l y‖ ^ 2 * Real.exp (-φ y)))
      atTop (𝓝 0) := by
    intro j l
    have h0 : (0 : ENNReal) = ∫⁻ y in Ω, (0 : ENNReal) := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence'
      (fun y => 4 * ENNReal.ofReal B * ENNReal.ofReal (exists_bounded_radical_certificate (α y) * Real.exp (-(φ y - ψ y)))) ?_ ?_ ?_ ?_
    · intro k
      refine ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable ?_)
      refine ((AEStronglyMeasurable.sub ?_ ?_).norm.pow 2).mul
        (Real.continuous_exp.comp_aestronglyMeasurable h_measurable_34.neg)
      · exact (h_measurable_6 l).mul (h_cont_16 k j).aestronglyMeasurable
      · exact (h_measurable_6 j).mul (h_cont_16 k l).aestronglyMeasurable
    · intro k
      refine ae_restrict_of_forall_mem h_measurable_35 fun y hy => ?_
      exact hbg k j l y hy
    · exact h_le_422
    · refine ae_restrict_of_forall_mem h_measurable_35 fun y hy => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ev y hy] with k hk
      simp [h_loc_9386, h_loc_21944, directional_derivative, hk.2]
  have lim : Tendsto (fun k => 2 * (∫⁻ y in Ω, ENNReal.ofReal (‖integer_matrix_certificate_spec k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ l, ∫⁻ y in Ω, ENNReal.ofReal (‖h_loc_22995 k j l y‖ ^ 2 * Real.exp (-φ y))) / 2) atTop
      (𝓝 (2 * paired_integrals_eq_diagonal Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ))) := by
    have h1 := ENNReal.Tendsto.const_mul h_loc_18461 (Or.inr (by norm_num : (2 : ENNReal) ≠ ⊤))
    have h2 : Tendsto (fun k => (∑ j, ∑ l, ∫⁻ y in Ω,
        ENNReal.ofReal (‖h_loc_22995 k j l y‖ ^ 2 * Real.exp (-φ y))) / 2) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun j _ =>
        tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun l _ => h_loc_23036 j l
      simp only [Finset.sum_const_zero] at this
      simp_rw [div_eq_mul_inv]
      simpa using ENNReal.Tendsto.mul_const this (Or.inr (by simp))
    simpa using h1.add h2
  calc _ ≤ _ := integral_bound_of_pointwise_limit
    _ ≤ liminf (fun k => 2 * (∫⁻ y in Ω, ENNReal.ofReal (‖integer_matrix_certificate_spec k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ l, ∫⁻ y in Ω, ENNReal.ofReal (‖h_loc_22995 k j l y‖ ^ 2 * Real.exp (-φ y))) / 2) atTop :=
      liminf_le_liminf (Eventually.of_forall step)
    _ = _ := lim.liminf_eq

end w_arith.Hyperbolic_1.DifferentiableFunction
