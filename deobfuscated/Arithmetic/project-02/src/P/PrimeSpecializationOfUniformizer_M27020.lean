import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

namespace core_property_of_measure

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate mem_weight_subgroup_of_block_diagonal exists_real_invertible_intertwiner directional_derivative drop_nonpos_of_zero_direction analytic_on_domain_1)

variable {n : ℕ}

lemma continuous_derivative_pairing (g : Space_1 n → ℂ) (hg : Continuous (fderiv ℝ g)) :
    Continuous (fun p : Space_1 n × Space_1 n => exists_real_invertible_intertwiner g p.1 p.2) := by
  unfold exists_real_invertible_intertwiner; fun_prop

lemma continuous_pairing (f : Space_1 n → ℝ) (hf : Continuous (fderiv ℝ (fderiv ℝ f))) :
    Continuous (fun p : Space_1 n × Space_1 n => mem_weight_subgroup_of_block_diagonal f p.1 p.2) := by
  unfold mem_weight_subgroup_of_block_diagonal; fun_prop

lemma ae_strongly_measurable_continuous_pair {E : Type} [TopologicalSpace E] (F : Space_1 n → Space_1 n → E)
    (hF : Continuous (fun p : Space_1 n × Space_1 n => F p.1 p.2)) {a : Space_1 n → Space_1 n}
    (ha : AEStronglyMeasurable a volume) : AEStronglyMeasurable (fun y => F y (a y)) volume :=
  hF.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk ha)

lemma cont_diff_complex_of_real (f : Space_1 n → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z => (f z : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

lemma continuous_second_fderiv (f : Space_1 n → ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (fderiv ℝ (fderiv ℝ f)) :=
  (contDiff_infty_iff_fderiv.1 hf).2.continuous_fderiv (by simp)

lemma norm_directional_derivative_le (g : Space_1 n → ℂ) (y v : Space_1 n) : ‖exists_real_invertible_intertwiner g y v‖ ≤ ‖fderiv ℝ g y‖ * ‖v‖ := by
  unfold exists_real_invertible_intertwiner
  have h1 := (fderiv ℝ g y).le_opNorm v
  have h2 := (fderiv ℝ g y).le_opNorm (Complex.I • v)
  have h3 : ‖(Complex.I • v : Space_1 n)‖ = ‖v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h4 := norm_sub_le (fderiv ℝ g y v) (Complex.I * fderiv ℝ g y (Complex.I • v))
  rw [norm_mul, Complex.norm_I, one_mul] at h4
  rw [h3] at h2
  have h5 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [norm_div, h5, div_le_iff₀ (by norm_num)]
  linarith

lemma integrable_of_bounded_support_and_majorant {E : Type} [NormedAddCommGroup E] {R C : ℝ} (Q : Space_1 n → ℝ)
    (hQ : Integrable Q) (g : Space_1 n → E) (hg : AEStronglyMeasurable g volume)
    (hout : ∀ y, R < ‖y‖ → g y = 0) (combine_arithmetic_bounds : ∀ y, ‖y‖ ≤ R → ‖g y‖ ≤ C * (1 + Q y)) :
    Integrable g := by
  have hI : Integrable ((closedBall (0 : Space_1 n) R).indicator (fun y => C * (1 + Q y))) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_closedBall
    exact Integrable.const_mul
      ((integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne).add hQ.integrableOn) C
  refine hI.mono' hg (Eventually.of_forall fun y => ?_)
  by_cases hy : ‖y‖ ≤ R
  · rw [indicator_of_mem (by simpa using hy)]
    exact combine_arithmetic_bounds y hy
  · rw [hout y (lt_of_not_ge hy)]
    simp [indicator, hy]

lemma mem_lp_of_bounded_support {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {R C : ℝ}
    (h : Space_1 n → F) (hh : MemLp h 2) (g : Space_1 n → E) (hg : AEStronglyMeasurable g volume)
    (hout : ∀ y, R < ‖y‖ → g y = 0) (combine_arithmetic_bounds : ∀ y, ‖y‖ ≤ R → ‖g y‖ ≤ C * ‖h y‖) :
    MemLp g 2 := by
  refine (hh.norm.const_smul |C|).of_le hg (Eventually.of_forall fun y => ?_)
  have hC : C * ‖h y‖ ≤ |C| * ‖h y‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_abs, abs_norm]
  by_cases hy : ‖y‖ ≤ R
  · exact (combine_arithmetic_bounds y hy).trans hC
  · rw [hout y (lt_of_not_ge hy), norm_zero]; positivity

lemma continuous_bounded_on_ball {E : Type} [NormedAddCommGroup E] (R : ℝ) (f : Space_1 n → E) (hf : Continuous f) :
    ∃ c, 0 ≤ c ∧ ∀ y, ‖y‖ ≤ R → ‖f y‖ ≤ c := by
  obtain ⟨c, hc⟩ := (isCompact_closedBall (0 : Space_1 n) R).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max c 0, le_max_right _ _, fun y hy => (hc y (by simpa using hy)).trans (le_max_left _ _)⟩

lemma hypersurface_bound_of_jacobian (T E L M P Q Γ : ℝ) (B r : ℂ) (hs : T + E ≠ 0) (hPQ : P * Q = 1) (hΓ : T * Γ = 0) :
    (L - ((T + E)⁻¹ * M + -((T + E) ^ 2)⁻¹ * ‖r‖ ^ 2)) * ((T + E) * P) -
      (‖(Q : ℂ) * B + ((T + E)⁻¹ : ℝ) * r‖ ^ 2 + Γ / 2) * ((T + E) * P) =
    ((T * L - M) * P - T * ‖B‖ ^ 2 * Q - 2 * (B * conj r).re) +
      E * (L * P - ‖B‖ ^ 2 * Q - Γ / 2 * P) := by
  set s := T + E with h_arg_579
  set u := s⁻¹ with h_arg_9824
  have hu : u * s = 1 := inv_mul_cancel₀ hs
  have hu2 : (s ^ 2)⁻¹ = u ^ 2 := by rw [h_arg_9824, inv_pow]
  rw [hu2]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  linear_combination (-M * P - 2 * (B.re * r.re + B.im * r.im) * Q * P) * hu +
    (-s * (B.re * B.re + B.im * B.im) * Q - 2 * (B.re * r.re + B.im * r.im)) * hPQ +
    (-P / 2) * hΓ

end core_property_of_measure

namespace core_property_of_measure

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate mem_weight_subgroup_of_block_diagonal exists_real_invertible_intertwiner directional_derivative drop_nonpos_of_zero_direction analytic_on_domain_1)

variable {n : ℕ}

lemma derivative_pairing_zero_right (g : Space_1 n → ℂ) (y : Space_1 n) : exists_real_invertible_intertwiner g y 0 = 0 := by simp [exists_real_invertible_intertwiner]

lemma directional_form_zero (f : Space_1 n → ℝ) (y : Space_1 n) : mem_weight_subgroup_of_block_diagonal f y 0 = 0 := by simp [mem_weight_subgroup_of_block_diagonal]

lemma le_one_add_sq (x : ℝ) : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]

lemma deriv_log_add_const (ε : ℝ) : deriv (fun t => Real.log (t + ε)) = fun t => (t + ε)⁻¹ :=
  funext fun t => by rw [deriv_comp_add_const Real.log ε t, Real.deriv_log]

lemma deriv_inv_add_const (ε t : ℝ) : deriv (fun t => (t + ε)⁻¹) t = -((t + ε) ^ 2)⁻¹ := by
  have h := deriv_comp_add_const (fun x : ℝ => x⁻¹) ε t
  beta_reduce at h
  rw [h, deriv_inv]

lemma directional_sub_log_shift (exists_map_of_projective_relations : NormalLevelSubgroup) (φ τ : Space_1 n → ℝ) (ε : ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hτ : ContDiff ℝ ∞ τ) (hpos : ∀ z, 0 < τ z + ε) (y v : Space_1 n) :
    mem_weight_subgroup_of_block_diagonal (fun z => φ z - Real.log (τ z + ε)) y v =
      mem_weight_subgroup_of_block_diagonal φ y v - ((τ y + ε)⁻¹ * mem_weight_subgroup_of_block_diagonal τ y v + -((τ y + ε) ^ 2)⁻¹ * ‖complex_directional_term τ y v‖ ^ 2) := by
  have hg : ContDiff ℝ ∞ (fun z => Real.log (τ z + ε)) :=
    (hτ.add contDiff_const).log fun z => (hpos z).ne'
  have h1 := (exists_map_of_projective_relations.second.second_derivative_rule n φ (fun z => Real.log (τ z + ε)) 0 y v
    (hφ.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))).2.1
  rw [h1]
  congr 1
  have hl : ContDiffAt ℝ 2 Real.log (τ y + ε) := Real.contDiffAt_log.2 (hpos y).ne'
  have hχ : ContDiffAt ℝ 2 (fun t => Real.log (t + ε)) (τ y) :=
    hl.comp (τ y) (contDiffAt_id.add contDiffAt_const)
  have h2 := exists_map_of_projective_relations.mem_weight_subgroup_of_block_diagonal.2.2.1 (Space_1 n) (fun t => Real.log (t + ε)) τ y v
    (hτ.contDiffAt.of_le (by simp)) hχ
  rw [deriv_log_add_const, deriv_inv_add_const] at h2
  exact h2

lemma complex_directional_sub_log_shift (exists_map_of_projective_relations : NormalLevelSubgroup) (φ τ : Space_1 n → ℝ) (ε : ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hτ : ContDiff ℝ ∞ τ) (hpos : ∀ z, 0 < τ z + ε) (y v : Space_1 n) :
    exists_real_invertible_intertwiner (fun z => ((φ z - Real.log (τ z + ε) : ℝ) : ℂ)) y v =
      complex_directional_term φ y v - (((τ y + ε)⁻¹ : ℝ) : ℂ) * complex_directional_term τ y v := by
  have hg : ContDiff ℝ ∞ (fun z => Real.log (τ z + ε)) :=
    (hτ.add contDiff_const).log fun z => (hpos z).ne'
  have e : (fun z => ((φ z - Real.log (τ z + ε) : ℝ) : ℂ)) =
      fun z => (φ z : ℂ) - (Real.log (τ z + ε) : ℂ) := funext fun z => by push_cast; ring
  rw [e, (exists_map_of_projective_relations.first.ring n _ _ y v ((cont_diff_complex_of_real φ hφ).differentiable (by simp) y)
    ((cont_diff_complex_of_real _ hg).differentiable (by simp) y)).2.2.1]
  have h3 := exists_map_of_projective_relations.first.real n (fun t => Real.log (t + ε)) τ y v (hτ.differentiable (by simp) y)
    ((differentiableAt_id.add_const ε).log (hpos y).ne')
  rw [deriv_log_add_const] at h3
  have h_loc_24669 : exists_real_invertible_intertwiner (fun z => ((Real.log (τ z + ε) : ℝ) : ℂ)) y v =
      (((τ y + ε)⁻¹ : ℝ) : ℂ) * complex_directional_term τ y v := h3
  rw [h_loc_24669]
  rfl

lemma compact_support_weighted_estimate (exists_map_of_projective_relations : NormalLevelSubgroup) (φ : Space_1 n → ℝ) (α : Space_1 n → Space_1 n) (b θ : Space_1 n → ℂ)
    (R : ℝ) (hφ : ContDiff ℝ ∞ φ) (hα : MemLp α 2) (hb : MemLp b 2)
    (hR : ∀ y, R < ‖y‖ → α y = 0 ∧ b y = 0)
    (height_ratio_le : local_differential_condition univ (fun y => Real.exp (-φ y) • α y) b) (hθ : analytic_on_domain_1 univ θ) :
    ∫ y, ((Real.exp (φ y) : ℂ) * b y + complex_directional_term φ y (α y)) * θ y =
      -∫ y, ∑ j, α y j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j) := by
  have hE : ContDiff ℝ ∞ (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) :=
    cont_diff_complex_of_real _ (Real.contDiff_exp.comp hφ)
  have h_loc_9527 := exists_map_of_projective_relations.second.parts n univ (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) θ 0 isOpen_univ
    hE.contDiffOn hθ
  have h_loc_20070 : ContDiff ℝ ∞ θ := hθ.1
  have h1 := height_ratio_le _ h_loc_9527.1
  rw [Measure.restrict_univ] at h1
  beta_reduce at h1
  have h_loc_4054 : ∀ y v, exists_real_invertible_intertwiner θ y v = ∑ j, v j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j) :=
    fun y v => (exists_map_of_projective_relations.first.coords n θ y v).1
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ y, ∑ j, (Real.exp (-φ y) • α y) j *
      exists_real_invertible_intertwiner (fun z => ((Real.exp (φ z) : ℝ) : ℂ) * θ z) y (drop_nonpos_of_zero_direction j) =
      ∑ j, α y j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j) + θ y * complex_directional_term φ y (α y) := by
    intro y
    have hm : ∀ v, exists_real_invertible_intertwiner (fun z => ((Real.exp (φ z) : ℝ) : ℂ) * θ z) y v =
        (Real.exp (φ y) : ℂ) * exists_real_invertible_intertwiner θ y v + exists_real_invertible_intertwiner (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) y v * θ y :=
      fun v => (exists_map_of_projective_relations.first.ring n _ θ y v (hE.differentiable (by simp) y)
        (h_loc_20070.differentiable (by simp) y)).2.2.2.2.1
    have hr : ∀ v, exists_real_invertible_intertwiner (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) y v =
        (Real.exp (φ y) : ℂ) * complex_directional_term φ y v := fun v => by
      have := exists_map_of_projective_relations.first.real n Real.exp φ y v (hφ.differentiable (by simp) y)
        Real.differentiableAt_exp
      rw [Real.deriv_exp] at this
      exact this
    have hc : complex_directional_term φ y (α y) = ∑ j, α y j * complex_directional_term φ y (drop_nonpos_of_zero_direction j) :=
      (exists_map_of_projective_relations.first.coords n (fun z => (φ z : ℂ)) y (α y)).1
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((Real.exp (-φ y) : ℝ) : ℂ) * ((Real.exp (φ y) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    simp only [hm, hr, Pi.smul_apply, Complex.real_smul]
    rw [hc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (α y j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j) +
      α y j * complex_directional_term φ y (drop_nonpos_of_zero_direction j) * θ y) * parabolic_lie_automorphism_exp_of_nilpotent_ad
  have hS : ∀ y, ∑ j, α y j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j) = exists_real_invertible_intertwiner θ y (α y) := fun y => (h_loc_4054 y _).symm
  set Q : Space_1 n → ℝ := fun y => ‖α y‖ ^ 2 + ‖b y‖ ^ 2 with h_loc_22225
  have hQ : Integrable Q := ((memLp_two_iff_integrable_sq_norm hα.aestronglyMeasurable).1 hα).add
    ((memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).1 hb)
  have harnack_imaginary_part : ∀ y, ‖α y‖ ≤ 1 + Q y := fun y => by
    have := le_one_add_sq ‖α y‖; have := sq_nonneg ‖b y‖; simp only [h_loc_22225]; linarith
  have hb1 : ∀ y, ‖b y‖ ≤ 1 + Q y := fun y => by
    have := le_one_add_sq ‖b y‖; have := sq_nonneg ‖α y‖; simp only [h_loc_22225]; linarith
  have h_cont_34 : Continuous (fun z => ((Real.exp (φ z) : ℝ) : ℂ) * θ z) := h_loc_9527.1.1.continuous
  obtain ⟨shifted_commutator_sandwich_eq_zero, val_151, h_loc_5511⟩ := continuous_bounded_on_ball R _ h_cont_34
  obtain ⟨mul_106, valuation_condition_of_analytic_hypotheses, h_loc_10060⟩ := continuous_bounded_on_ball R _ h_loc_20070.continuous
  obtain ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection, prime_measure_eq_4, h_loc_11924⟩ := continuous_bounded_on_ball R _ (hφ.continuous_fderiv (by simp))
  obtain ⟨scaled_product_le_scaled_sq, h_le_8537, h_arg_9281⟩ := continuous_bounded_on_ball R _ (h_loc_20070.continuous_fderiv (by simp))
  have hI1 : Integrable (fun y => b y * (((Real.exp (φ y) : ℝ) : ℂ) * θ y)) := by
    refine integrable_of_bounded_support_and_majorant (R := R) (C := shifted_commutator_sandwich_eq_zero) Q hQ _
      (hb.aestronglyMeasurable.mul h_cont_34.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2]) (fun y hy => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (h_loc_5511 y hy) (hb1 y) (norm_nonneg _) val_151
  have h_loc_12385 : Continuous (fun p : Space_1 n × Space_1 n => complex_directional_term φ p.1 p.2) :=
    continuous_derivative_pairing _ ((cont_diff_complex_of_real φ hφ).continuous_fderiv (by simp))
  have hI2 : Integrable (fun y => θ y * complex_directional_term φ y (α y)) := by
    refine integrable_of_bounded_support_and_majorant (R := R) (C := mul_106 * ad_mul_vec_eq_inclusion_mul_ad_mul_projection) Q hQ _ (by
        have h1 := ae_strongly_measurable_continuous_pair (complex_directional_term φ) h_loc_12385 hα.aestronglyMeasurable
        exact h_loc_20070.continuous.aestronglyMeasurable.mul h1)
      (fun y hy => by simp [(hR y hy).1, complex_directional_term, derivative_pairing_zero_right]) (fun y hy => ?_)
    rw [norm_mul, mul_assoc]
    refine mul_le_mul (h_loc_10060 y hy) ?_ (norm_nonneg _) valuation_condition_of_analytic_hypotheses
    calc ‖complex_directional_term φ y (α y)‖ ≤ ‖fderiv ℝ φ y‖ * ‖α y‖ := (exists_map_of_projective_relations.first.bound n φ y (α y) 0).1
      _ ≤ ad_mul_vec_eq_inclusion_mul_ad_mul_projection * (1 + Q y) := mul_le_mul (h_loc_11924 y hy) (harnack_imaginary_part y) (norm_nonneg _) prime_measure_eq_4
  have imaginary_unit_cube : Integrable (fun y => ∑ j, α y j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j)) := by
    refine Integrable.congr ?_ (Eventually.of_forall fun y => (hS y).symm)
    refine integrable_of_bounded_support_and_majorant (R := R) (C := scaled_product_le_scaled_sq) Q hQ _
      (ae_strongly_measurable_continuous_pair (exists_real_invertible_intertwiner θ) (continuous_derivative_pairing θ (h_loc_20070.continuous_fderiv (by simp))) hα.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, derivative_pairing_zero_right]) (fun y hy => ?_)
    exact (norm_directional_derivative_le θ y (α y)).trans (mul_le_mul (h_arg_9281 y hy) (harnack_imaginary_part y) (norm_nonneg _) h_le_8537)
  have h_loc_3877 : ∀ y, ((Real.exp (φ y) : ℂ) * b y + complex_directional_term φ y (α y)) * θ y =
      b y * (((Real.exp (φ y) : ℝ) : ℂ) * θ y) + θ y * complex_directional_term φ y (α y) := fun y => by ring
  rw [integral_congr_ae (Eventually.of_forall h_loc_3877), integral_add hI1 hI2, h1,
    integral_congr_ae (Eventually.of_forall exists_ad_nilpotent_eigenvector_of_row_pairings)]
  rw [integral_add imaginary_unit_cube hI2]
  ring

end core_property_of_measure

namespace core_property_of_measure

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate mem_weight_subgroup_of_block_diagonal exists_real_invertible_intertwiner directional_derivative drop_nonpos_of_zero_direction analytic_on_domain_1)

theorem prime_specialization_of_uniformizer : auxiliary_growth_condition := by
  intro exists_map_of_projective_relations hW n φ τ α b γ R hφ hτ h_le_4907 hα hb hγ hR h_arg_4594 h_loc_17973 height_ratio_le
  have h_loc_17278 := hα.aestronglyMeasurable
  have dedekind_bound_of_eliminant := hb.aestronglyMeasurable
  have h_loc_5862 : Integrable (fun y => ‖α y‖ ^ 2) := (memLp_two_iff_integrable_sq_norm h_loc_17278).1 hα
  have pri_105 : Integrable (fun y => ‖b y‖ ^ 2) := (memLp_two_iff_integrable_sq_norm dedekind_bound_of_eliminant).1 hb
  have h_integrable_58 : Integrable (fun y => ∑ j, ∑ k, ‖γ j k y‖ ^ 2) :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      (memLp_two_iff_integrable_sq_norm (hγ j k).aestronglyMeasurable).1 (hγ j k)
  set Q : Space_1 n → ℝ := fun y => ‖α y‖ ^ 2 + ‖b y‖ ^ 2 + ∑ j, ∑ k, ‖γ j k y‖ ^ 2 with h_loc_22225
  have hQ : Integrable Q := (h_loc_5862.add pri_105).add h_integrable_58
  have h_le_6979 : ∀ y, 0 ≤ ∑ j, ∑ k, ‖γ j k y‖ ^ 2 := fun y =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hA : ∀ y, ‖α y‖ ^ 2 ≤ 1 + Q y := fun y => by
    have := sq_nonneg ‖b y‖; have := h_le_6979 y; simp only [h_loc_22225]; linarith
  have hB : ∀ y, ‖b y‖ ^ 2 ≤ 1 + Q y := fun y => by
    have := sq_nonneg ‖α y‖; have := h_le_6979 y; simp only [h_loc_22225]; linarith
  have hG : ∀ y, ∑ j, ∑ k, ‖γ j k y‖ ^ 2 ≤ 1 + Q y := fun y => by
    have := sq_nonneg ‖α y‖; have := sq_nonneg ‖b y‖; simp only [h_loc_22225]; linarith
  have hAB : ∀ y, ‖b y‖ * ‖α y‖ ≤ 1 + Q y := fun y => by
    have := h_le_6979 y; simp only [h_loc_22225]; nlinarith [sq_nonneg (‖α y‖ - ‖b y‖)]
  have hφ2 := continuous_second_fderiv φ hφ
  have hτ2 := continuous_second_fderiv τ hτ
  have hPc : Continuous (fun y => Real.exp (-φ y)) := Real.continuous_exp.comp hφ.continuous.neg
  have hlo_107 : Continuous (fun y => Real.exp (φ y)) := Real.continuous_exp.comp hφ.continuous
  obtain ⟨c1, hc1, h_ne_zero_1003⟩ := continuous_bounded_on_ball R _ hφ2
  obtain ⟨c2, nor_101, h_le_6513⟩ := continuous_bounded_on_ball R _ hτ2
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, hc3, h_loc_2248⟩ := continuous_bounded_on_ball R _ (hτ.continuous_fderiv (by simp))
  obtain ⟨integer_ring_criterion_of_saturation, hlo_110, h_loc_1302⟩ := continuous_bounded_on_ball R _ hτ.continuous
  obtain ⟨curve_point_bound_of_auxiliary_bounds, h_loc_9592, h_le_1314⟩ := continuous_bounded_on_ball R _ hlo_107
  obtain ⟨valuation_extension_of_approximation, h_loc_21023, h_loc_10836⟩ := continuous_bounded_on_ball R _ hPc
  have h_loc_21296 : ∀ y, ‖y‖ ≤ R → |τ y| ≤ integer_ring_criterion_of_saturation := fun y hy => by
    have := h_loc_1302 y hy; rwa [Real.norm_eq_abs] at this
  have hPb : ∀ y, ‖y‖ ≤ R → Real.exp (-φ y) ≤ valuation_extension_of_approximation := fun y hy => by
    have := h_loc_10836 y hy; rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
  have h_loc_3752 : ∀ y, ‖y‖ ≤ R → Real.exp (φ y) ≤ curve_point_bound_of_auxiliary_bounds := fun y hy => by
    have := h_le_1314 y hy; rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
  have h_ne_zero_1086 : ∀ y, ‖y‖ ≤ R → |mem_weight_subgroup_of_block_diagonal φ y (α y)| ≤ c1 * ‖α y‖ ^ 2 := fun y hy =>
    (exists_map_of_projective_relations.second.real_function_condition n φ φ y (α y)).1.trans
      (mul_le_mul_of_nonneg_right (h_ne_zero_1003 y hy) (sq_nonneg _))
  have hMb : ∀ y, ‖y‖ ≤ R → |mem_weight_subgroup_of_block_diagonal τ y (α y)| ≤ c2 * ‖α y‖ ^ 2 := fun y hy =>
    (exists_map_of_projective_relations.second.real_function_condition n τ τ y (α y)).1.trans
      (mul_le_mul_of_nonneg_right (h_le_6513 y hy) (sq_nonneg _))
  have computability_principle_3 : ∀ y, ‖y‖ ≤ R → ‖complex_directional_term τ y (α y)‖ ≤ curve_point_vanishing_of_fiber_hypotheses * ‖α y‖ := fun y hy =>
    (exists_map_of_projective_relations.first.bound n τ y (α y) 0).1.trans
      (mul_le_mul_of_nonneg_right (h_loc_2248 y hy) (norm_nonneg _))
  have h_loc_4295 := ae_strongly_measurable_continuous_pair (mem_weight_subgroup_of_block_diagonal φ) (continuous_pairing φ hφ2) h_loc_17278
  have h_monic_27 := ae_strongly_measurable_continuous_pair (mem_weight_subgroup_of_block_diagonal τ) (continuous_pairing τ hτ2) h_loc_17278
  have hrm := ae_strongly_measurable_continuous_pair (complex_directional_term τ)
    (continuous_derivative_pairing _ ((cont_diff_complex_of_real τ hτ).continuous_fderiv (by simp))) h_loc_17278
  have ist_101 : Integrable (fun y => τ y * mem_weight_subgroup_of_block_diagonal φ y (α y) * Real.exp (-φ y)) := by
    refine integrable_of_bounded_support_and_majorant (R := R) (C := integer_ring_criterion_of_saturation * c1 * valuation_extension_of_approximation) Q hQ _
      ((hτ.continuous.aestronglyMeasurable.mul h_loc_4295).mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, directional_form_zero]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |τ y| * |mem_weight_subgroup_of_block_diagonal φ y (α y)| * Real.exp (-φ y) ≤ integer_ring_criterion_of_saturation * (c1 * ‖α y‖ ^ 2) * valuation_extension_of_approximation :=
          mul_le_mul (mul_le_mul (h_loc_21296 y hy) (h_ne_zero_1086 y hy) (abs_nonneg _) hlo_110) (hPb y hy)
            (Real.exp_pos _).le (mul_nonneg hlo_110 (mul_nonneg hc1 (sq_nonneg _)))
      _ = integer_ring_criterion_of_saturation * c1 * valuation_extension_of_approximation * ‖α y‖ ^ 2 := by ring
      _ ≤ integer_ring_criterion_of_saturation * c1 * valuation_extension_of_approximation * (1 + Q y) :=
          mul_le_mul_of_nonneg_left (hA y) (mul_nonneg (mul_nonneg hlo_110 hc1) h_loc_21023)
  have ite_101 : Integrable (fun y => mem_weight_subgroup_of_block_diagonal τ y (α y) * Real.exp (-φ y)) := by
    refine integrable_of_bounded_support_and_majorant (R := R) (C := c2 * valuation_extension_of_approximation) Q hQ _ (h_monic_27.mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, directional_form_zero]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |mem_weight_subgroup_of_block_diagonal τ y (α y)| * Real.exp (-φ y) ≤ (c2 * ‖α y‖ ^ 2) * valuation_extension_of_approximation :=
          mul_le_mul (hMb y hy) (hPb y hy) (Real.exp_pos _).le (mul_nonneg nor_101 (sq_nonneg _))
      _ = c2 * valuation_extension_of_approximation * ‖α y‖ ^ 2 := by ring
      _ ≤ c2 * valuation_extension_of_approximation * (1 + Q y) := mul_le_mul_of_nonneg_left (hA y) (mul_nonneg nor_101 h_loc_21023)
  have ite_102 : Integrable (fun y => τ y * ‖b y‖ ^ 2 * Real.exp (φ y)) := by
    refine integrable_of_bounded_support_and_majorant (R := R) (C := integer_ring_criterion_of_saturation * curve_point_bound_of_auxiliary_bounds) Q hQ _
      ((hτ.continuous.aestronglyMeasurable.mul (dedekind_bound_of_eliminant.norm.pow 2)).mul hlo_107.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (sq_nonneg ‖b y‖)]
    calc |τ y| * ‖b y‖ ^ 2 * Real.exp (φ y) ≤ integer_ring_criterion_of_saturation * ‖b y‖ ^ 2 * curve_point_bound_of_auxiliary_bounds :=
          mul_le_mul (mul_le_mul_of_nonneg_right (h_loc_21296 y hy) (sq_nonneg _)) (h_loc_3752 y hy)
            (Real.exp_pos _).le (mul_nonneg hlo_110 (sq_nonneg _))
      _ = integer_ring_criterion_of_saturation * curve_point_bound_of_auxiliary_bounds * ‖b y‖ ^ 2 := by ring
      _ ≤ integer_ring_criterion_of_saturation * curve_point_bound_of_auxiliary_bounds * (1 + Q y) := mul_le_mul_of_nonneg_left (hB y) (mul_nonneg hlo_110 h_loc_9592)
  have fou_104 : Integrable (fun y => (b y * conj (complex_directional_term τ y (α y))).re) := by
    refine integrable_of_bounded_support_and_majorant (R := R) (C := curve_point_vanishing_of_fiber_hypotheses) Q hQ _
      (Complex.continuous_re.comp_aestronglyMeasurable
        (dedekind_bound_of_eliminant.mul (Complex.continuous_conj.comp_aestronglyMeasurable hrm)))
      (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => ?_)
    rw [Real.norm_eq_abs]
    calc |(b y * conj (complex_directional_term τ y (α y))).re| ≤ ‖b y * conj (complex_directional_term τ y (α y))‖ :=
          Complex.abs_re_le_norm _
      _ = ‖b y‖ * ‖complex_directional_term τ y (α y)‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ ‖b y‖ * (curve_point_vanishing_of_fiber_hypotheses * ‖α y‖) := mul_le_mul_of_nonneg_left (computability_principle_3 y hy) (norm_nonneg _)
      _ = curve_point_vanishing_of_fiber_hypotheses * (‖b y‖ * ‖α y‖) := by ring
      _ ≤ curve_point_vanishing_of_fiber_hypotheses * (1 + Q y) := mul_le_mul_of_nonneg_left (hAB y) hc3
  have iterate_five_apply : Integrable (fun y => mem_weight_subgroup_of_block_diagonal φ y (α y) * Real.exp (-φ y)) := by
    refine integrable_of_bounded_support_and_majorant (R := R) (C := c1 * valuation_extension_of_approximation) Q hQ _ (h_loc_4295.mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, directional_form_zero]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |mem_weight_subgroup_of_block_diagonal φ y (α y)| * Real.exp (-φ y) ≤ (c1 * ‖α y‖ ^ 2) * valuation_extension_of_approximation :=
          mul_le_mul (h_ne_zero_1086 y hy) (hPb y hy) (Real.exp_pos _).le (mul_nonneg hc1 (sq_nonneg _))
      _ = c1 * valuation_extension_of_approximation * ‖α y‖ ^ 2 := by ring
      _ ≤ c1 * valuation_extension_of_approximation * (1 + Q y) := mul_le_mul_of_nonneg_left (hA y) (mul_nonneg hc1 h_loc_21023)
  have iterate_six_apply : Integrable (fun y => ‖b y‖ ^ 2 * Real.exp (φ y)) := by
    refine integrable_of_bounded_support_and_majorant (R := R) (C := curve_point_bound_of_auxiliary_bounds) Q hQ _
      ((dedekind_bound_of_eliminant.norm.pow 2).mul hlo_107.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg ‖b y‖)]
    calc ‖b y‖ ^ 2 * Real.exp (φ y) ≤ (1 + Q y) * curve_point_bound_of_auxiliary_bounds :=
          mul_le_mul (hB y) (h_loc_3752 y hy) (Real.exp_pos _).le (by linarith [hB y, sq_nonneg ‖b y‖])
      _ = curve_point_bound_of_auxiliary_bounds * (1 + Q y) := by ring
  have mul_le_two_pow : Integrable (fun y => (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2 * Real.exp (-φ y)) := by
    refine integrable_of_bounded_support_and_majorant (R := R) (C := valuation_extension_of_approximation) Q hQ _
      ((h_integrable_58.div_const 2).aestronglyMeasurable.mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2.2]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (h_le_6979 y) zero_le_two)
      (Real.exp_pos _).le)]
    nlinarith [mul_le_mul_of_nonneg_left (hPb y hy) (h_le_6979 y),
      mul_le_mul_of_nonneg_right (hG y) h_loc_21023, Real.exp_pos (-φ y), h_le_6979 y]
  set D : Space_1 n → ℝ := fun y => local_derivation_defect τ φ y (α y) (b y) with h_arg_1973
  set Y : Space_1 n → ℝ := fun y => mem_weight_subgroup_of_block_diagonal φ y (α y) * Real.exp (-φ y) - ‖b y‖ ^ 2 * Real.exp (φ y) -
    (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2 * Real.exp (-φ y) with h_loc_21456
  have h_loc_20039 : Integrable D := by
    refine (((ist_101.sub ite_101).sub ite_102).sub (fou_104.const_mul 2)).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply, h_arg_1973, local_derivation_defect]
    ring
  have h_le_3682 : Integrable Y := ((iterate_five_apply.sub iterate_six_apply).sub mul_le_two_pow).congr (Eventually.of_forall fun y => rfl)
  have h_cont_122 : Continuous (fun p : Space_1 n × Space_1 n => complex_directional_term φ p.1 p.2) :=
    continuous_derivative_pairing _ ((cont_diff_complex_of_real φ hφ).continuous_fderiv (by simp))
  obtain ⟨polynomial_reduction_of_finite_count, h_le_6282, h_arg_12954⟩ := continuous_bounded_on_ball R _ (hφ.continuous_fderiv (by simp))
  set β : Space_1 n → ℂ := fun y => ((Real.exp (φ y) : ℝ) : ℂ) * b y + complex_directional_term φ y (α y) with h_arg_7427
  have hβ : MemLp β 2 := by
    have h1 : MemLp (fun y => ((Real.exp (φ y) : ℝ) : ℂ) * b y) 2 :=
      mem_lp_of_bounded_support (R := R) (C := curve_point_bound_of_auxiliary_bounds) b hb _
        ((Complex.continuous_ofReal.comp hlo_107).aestronglyMeasurable.mul dedekind_bound_of_eliminant)
        (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (h_loc_3752 y hy) (norm_nonneg _))
    have h2 : MemLp (fun y => complex_directional_term φ y (α y)) 2 :=
      mem_lp_of_bounded_support (R := R) (C := polynomial_reduction_of_finite_count) α hα _ (ae_strongly_measurable_continuous_pair (complex_directional_term φ) h_cont_122 h_loc_17278)
        (fun y hy => by simp [(hR y hy).1, complex_directional_term, derivative_pairing_zero_right])
        (fun y hy => (exists_map_of_projective_relations.first.bound n φ y (α y) 0).1.trans
          (mul_le_mul_of_nonneg_right (h_arg_12954 y hy) (norm_nonneg _)))
    exact h1.add h2
  have hα' : ∀ j, MemLp (fun y => α y j) 2 := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp_memLp' hα
  have hsupp : ∀ y, R < ‖y‖ → β y = 0 ∧ ∀ j, α y j = 0 ∧ ∀ k, γ j k y = 0 := fun y hy => by
    obtain ⟨h1, h2, h3⟩ := hR y hy
    exact ⟨by simp [h_arg_7427, h1, h2, complex_directional_term, derivative_pairing_zero_right], fun j => ⟨by simp [h1], fun k => h3 j k⟩⟩
  have h_loc_12464 : ∀ θ, analytic_on_domain_1 univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α y j * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j) ∧
      ∀ j k, ∫ y, γ j k y * θ y =
        -∫ y, (α y k * directional_derivative θ y (drop_nonpos_of_zero_direction j) - α y j * directional_derivative θ y (drop_nonpos_of_zero_direction k)) := by
    intro θ hθ
    refine ⟨compact_support_weighted_estimate exists_map_of_projective_relations φ α b θ R hφ hα hb (fun y hy => ⟨(hR y hy).1, (hR y hy).2.1⟩) height_ratio_le hθ,
      fun j k => ?_⟩
    have h := h_loc_17973 θ hθ j k
    rw [Measure.restrict_univ] at h
    exact h
  have step : ∀ ε > (0 : ℝ), ∫ y, D y ≤ -(ε * ∫ y, Y y) := by
    intro ε hε
    have hpos : ∀ z, 0 < τ z + ε := fun z => by linarith [h_le_4907 z]
    obtain ⟨ψ, h_loc_18013⟩ : ∃ ψ : Space_1 n → ℝ, ψ = fun z => φ z - Real.log (τ z + ε) := ⟨_, rfl⟩
    have hψ : ContDiff ℝ ∞ ψ := by
      rw [h_loc_18013]; exact hφ.sub ((hτ.add contDiff_const).log fun z => (hpos z).ne')
    set fL : Space_1 n → ℝ := fun y => mem_weight_subgroup_of_block_diagonal ψ y (α y) * Real.exp (-ψ y) with h_arg_3541
    set definable_relation_of_terms : Space_1 n → ℝ := fun y => (‖β y - ∑ j, exists_real_invertible_intertwiner (fun z => (ψ z : ℂ)) y (drop_nonpos_of_zero_direction j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-ψ y) with h_arg_2811
    have h_le_3977 : ∫ y, fL y ≤ ∫ y, definable_relation_of_terms y := hW n ψ (fun j y => α y j) β γ R hψ hα' hβ hγ hsupp h_loc_12464
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ y, fL y - definable_relation_of_terms y = D y + ε * Y y := by
      intro y
      have hsum : ∑ j, exists_real_invertible_intertwiner (fun z => (ψ z : ℂ)) y (drop_nonpos_of_zero_direction j) * α y j =
          exists_real_invertible_intertwiner (fun z => (ψ z : ℂ)) y (α y) := by
        rw [(exists_map_of_projective_relations.first.coords n _ y (α y)).1]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-ψ y) = (τ y + ε) * Real.exp (-φ y) := by
        rw [h_loc_18013, show -(φ y - Real.log (τ y + ε)) = Real.log (τ y + ε) + -φ y by ring,
          Real.exp_add, Real.exp_log (hpos y)]
      have h_loc_11417 : exists_real_invertible_intertwiner (fun z => (ψ z : ℂ)) y (α y) =
          complex_directional_term φ y (α y) - (((τ y + ε)⁻¹ : ℝ) : ℂ) * complex_directional_term τ y (α y) := by
        rw [h_loc_18013]; exact complex_directional_sub_log_shift exists_map_of_projective_relations φ τ ε hφ hτ hpos y (α y)
      have h_loc_1296 : mem_weight_subgroup_of_block_diagonal ψ y (α y) = mem_weight_subgroup_of_block_diagonal φ y (α y) - ((τ y + ε)⁻¹ * mem_weight_subgroup_of_block_diagonal τ y (α y) +
          -((τ y + ε) ^ 2)⁻¹ * ‖complex_directional_term τ y (α y)‖ ^ 2) := by
        rw [h_loc_18013]; exact directional_sub_log_shift exists_map_of_projective_relations φ τ ε hφ hτ hpos y (α y)
      have h_loc_4736 : β y - (complex_directional_term φ y (α y) - (((τ y + ε)⁻¹ : ℝ) : ℂ) * complex_directional_term τ y (α y)) =
          ((Real.exp (φ y) : ℝ) : ℂ) * b y + (((τ y + ε)⁻¹ : ℝ) : ℂ) * complex_directional_term τ y (α y) := by
        simp only [h_arg_7427]; ring
      have hPQ : Real.exp (-φ y) * Real.exp (φ y) = 1 := by rw [← Real.exp_add]; simp
      have hΓ : τ y * (∑ j, ∑ k, ‖γ j k y‖ ^ 2) = 0 := by
        by_cases h : τ y = 0
        · rw [h, zero_mul]
        · simp [h_arg_4594 y h]
      simp only [h_arg_3541, h_arg_2811]
      rw [hsum, h_loc_11417, h_loc_4736, h_loc_1296, parabolic_lie_automorphism_exp_of_nilpotent_ad]
      exact hypersurface_bound_of_jacobian (τ y) ε (mem_weight_subgroup_of_block_diagonal φ y (α y)) (mem_weight_subgroup_of_block_diagonal τ y (α y)) (Real.exp (-φ y)) (Real.exp (φ y))
        (∑ j, ∑ k, ‖γ j k y‖ ^ 2) (b y) (complex_directional_term τ y (α y)) (hpos y).ne' hPQ hΓ
    have h_loc_2490 := continuous_second_fderiv ψ hψ
    have h_loc_9247 : Continuous (fun y => Real.exp (-ψ y)) := Real.continuous_exp.comp hψ.continuous.neg
    obtain ⟨d1, exists_normalized_moment_derivative, h_loc_21462⟩ := continuous_bounded_on_ball R _ h_loc_2490
    obtain ⟨d2, has_deriv_at_linear_mul_difference, h_le_8625⟩ := continuous_bounded_on_ball R _ h_loc_9247
    have h_le_4646 : Integrable fL := by
      refine integrable_of_bounded_support_and_majorant (R := R) (C := d1 * d2) Q hQ _
        ((ae_strongly_measurable_continuous_pair (mem_weight_subgroup_of_block_diagonal ψ) (continuous_pairing ψ h_loc_2490) h_loc_17278).mul h_loc_9247.aestronglyMeasurable)
        (fun y hy => by simp [h_arg_3541, (hR y hy).1, directional_form_zero]) (fun y hy => ?_)
      simp only [h_arg_3541]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |mem_weight_subgroup_of_block_diagonal ψ y (α y)| ≤ d1 * ‖α y‖ ^ 2 := (exists_map_of_projective_relations.second.real_function_condition n ψ ψ y (α y)).1.trans
        (mul_le_mul_of_nonneg_right (h_loc_21462 y hy) (sq_nonneg _))
      have h2 : Real.exp (-ψ y) ≤ d2 := by
        have := h_le_8625 y hy; rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
      calc |mem_weight_subgroup_of_block_diagonal ψ y (α y)| * Real.exp (-ψ y) ≤ (d1 * ‖α y‖ ^ 2) * d2 :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg exists_normalized_moment_derivative (sq_nonneg _))
        _ = d1 * d2 * ‖α y‖ ^ 2 := by ring
        _ ≤ d1 * d2 * (1 + Q y) := mul_le_mul_of_nonneg_left (hA y) (mul_nonneg exists_normalized_moment_derivative has_deriv_at_linear_mul_difference)
    have hfR : Integrable definable_relation_of_terms := by
      refine (h_le_4646.sub (h_loc_20039.add (h_le_3682.const_mul ε))).congr (Eventually.of_forall fun y => ?_)
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith [exists_ad_nilpotent_eigenvector_of_row_pairings y]
    have e1 : ∫ y, D y = ∫ y, ((fL y - definable_relation_of_terms y) - ε * Y y) :=
      integral_congr_ae (Eventually.of_forall fun y => by simp only; linarith [exists_ad_nilpotent_eigenvector_of_row_pairings y])
    have e2 := integral_sub (h_le_4646.sub hfR) (h_le_3682.const_mul ε)
    have spe_100 := integral_sub h_le_4646 hfR
    try simp only [Pi.sub_apply] at e2
    rw [e1, e2, spe_100, integral_const_mul]
    linarith
  refine ⟨h_loc_20039, ?_⟩
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hq : 0 < |∫ y, Y y| + 1 := by positivity
  have h1 := step (δ / (|∫ y, Y y| + 1)) (by positivity)
  have h2 : -(δ / (|∫ y, Y y| + 1) * ∫ y, Y y) ≤ δ := by
    rw [div_mul_eq_mul_div, ← neg_div, div_le_iff₀ hq]
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (∫ y, Y y)) hδ.le]
  linarith

end core_property_of_measure

theorem core_property_of_measure : auxiliary_growth_condition := by
  exact core_property_of_measure.prime_specialization_of_uniformizer

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
