import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.IntegrableDerivatives

open w_arith.Hyperbolic_1

variable {N n : ℕ}

private lemma laplacian_norm_sq (z : ℂ) : mem_weight_subgroup_of_block_diagonal (fun w : ℂ => ‖w‖ ^ 2) z 1 = 1 := by
  unfold mem_weight_subgroup_of_block_diagonal
  rw [fderiv_norm_sq, ← FunLike.coe_smul, ContinuousLinearMap.fderiv]
  simp only [smul_apply, smul_eq_mul, mul_one]
  rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  simp
  norm_num

theorem integrable_log_unit_ball (h_arg_10657 : analytic_differential_hypothesis_1) :
    IntegrableOn (fun z : ℂ => 2 / Real.pi * (-Real.log ‖z‖)) (ball 0 1) := by
  by_contra h
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun w : ℂ => ‖w‖ ^ 2) z :=
    fun z _ => (contDiff_norm_sq ℝ).contDiffAt
  have key := h_arg_10657.1 _ hu
  have h1 : Real.circleAverage (fun w : ℂ => ‖w‖ ^ 2) 0 1 = 1 :=
    Real.circleAverage_const_on_circle fun w hw => by simp at hw; simp [hw]
  simp only [laplacian_norm_sq, mul_one] at key
  rw [integral_undef h, h1] at key
  norm_num at key

private lemma matrix_differential_expansion (C : ConeMatrixWitness N n) (δ : ℝ) (φ : Space_1 N → ℝ) (y V : Space_1 N) :
    C.gram_form_eq_quadratic_of_sum δ φ y V - C.gram_form_eq_quadratic_of_sum 0 φ y V = δ * (exists_hermitian_quadratic_potential (Matrix.of (C.pow_dvd_of_mem_sup_span y)) V + measurable_fiber_integral_sum y V) := by
  unfold ConeMatrixWitness.gram_form_eq_quadratic_of_sum
  ring

private lemma continuous_hermitian_potential : Continuous fun p : (Fin N → Fin N → ℂ) × Space_1 N => exists_hermitian_quadratic_potential (Matrix.of p.1) p.2 := by
  simp only [exists_hermitian_quadratic_potential, Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.of_apply]
  fun_prop

private lemma continuous_on_analytic_disk (formHeight_1 : DifferentialExactnessHypotheses) (C : ConeMatrixWitness N n) (δ : ℝ) {φ : Space_1 N → ℝ}
    (hφ : field_point_condition φ) {X : ℂ → Space_1 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.homogeneous_system_of_integral_extension) :
    ContinuousOn (fun z => C.gram_form_eq_quadratic_of_sum δ φ (X z) (deriv X z)) (closedBall 0 1) := by
  obtain ⟨H, h_loc_1738, h_mem_1209⟩ := (formHeight_1 N n C δ φ hφ).1
  have hcomp : ContinuousOn (fun z => H (X z)) (closedBall 0 1) := h_loc_1738.comp hX.continuousOn hXC
  refine (continuous_hermitian_potential.comp_continuousOn (hcomp.prodMk hX.deriv.continuousOn)).congr fun z hz => ?_
  exact ((h_mem_1209 (X z) (hXC z hz)).2 (deriv X z))

private lemma integral_bound_on_closed_ball (formHeight_1 : DifferentialExactnessHypotheses) (h_arg_10657 : analytic_differential_hypothesis_1) (C : ConeMatrixWitness N n) (δ : ℝ)
    {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) {X : ℂ → Space_1 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.homogeneous_system_of_integral_extension) :
    IntegrableOn (fun z => 2 / Real.pi * (-Real.log ‖z‖) * C.gram_form_eq_quadratic_of_sum δ φ (X z) (deriv X z)) (ball 0 1) := by
  have hc := continuous_on_analytic_disk formHeight_1 C δ hφ hX hXC
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  refine (integrable_log_unit_ball h_arg_10657).mul_bdd
    ((hc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) (c := M) ?_
  exact (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun z hz => hM z (ball_subset_closedBall hz))

theorem analytic_vector_bound (formHeight_1 : DifferentialExactnessHypotheses) (h_loc_12706 : PrimeFamilyEstimates) (h_arg_10657 : analytic_differential_hypothesis_1) (C : ConeMatrixWitness N n)
    {δ : ℝ} (hδ : 0 ≤ δ) {φ : Space_1 N → ℝ} (hφ : field_point_condition φ) {X : ℂ → Space_1 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.homogeneous_system_of_integral_extension) :
    C.complex_curve_bound 0 φ X ≤ C.complex_curve_bound δ φ X := by
  unfold ConeMatrixWitness.complex_curve_bound
  refine setIntegral_mono_on (integral_bound_on_closed_ball formHeight_1 h_arg_10657 C 0 hφ hX hXC)
    (integral_bound_on_closed_ball formHeight_1 h_arg_10657 C δ hφ hX hXC) measurableSet_ball fun z hz => ?_
  have exh_100 : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) (le_of_lt (by simpa using hz))
  have hw : 0 ≤ 2 / Real.pi * (-Real.log ‖z‖) := mul_nonneg (by positivity) (by linarith)
  have hy := hXC z (ball_subset_closedBall hz)
  have hq : 0 ≤ exists_hermitian_quadratic_potential (Matrix.of (C.pow_dvd_of_mem_sup_span (X z))) (deriv X z) :=
    (Complex.nonneg_iff.1 ((C.left_integral_valuation_presentation.2.1 (X z) hy).1.dotProduct_mulVec_nonneg (deriv X z))).1
  have hf : 0 ≤ measurable_fiber_integral_sum (X z) (deriv X z) := (((h_loc_12706 N 0).2 (X z) hy.1).2 (deriv X z)).2.1
  have hd := matrix_differential_expansion C δ φ (X z) (deriv X z)
  have h2 : C.gram_form_eq_quadratic_of_sum 0 φ (X z) (deriv X z) ≤ C.gram_form_eq_quadratic_of_sum δ φ (X z) (deriv X z) := by
    nlinarith [mul_nonneg hδ (add_nonneg hq hf)]
  exact mul_le_mul_of_nonneg_left h2 hw

theorem analytic_linear_system_estimate (formHeight_1 : DifferentialExactnessHypotheses) (C : ConeMatrixWitness N n) {φ : Space_1 N → ℝ} (hφ : field_point_condition φ)
    {X : ℂ → Space_1 N} {b : ℂ → Fin n → Space_1 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (hF : ∀ z ∈ closedBall (0 : ℂ) 1, C.IntegralDifferentialBasis (X z) (Fin.cons (X z) (b z)))
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, exists_bounded_radical_certificate (X z) = 1 ∧
      Real.exp (-φ (X z)) ≤ sum_100 (Fin.cons (X z) (b z) : Fin (n + 1) → Space_1 N)) :
    -Real.log (sum_100 (Fin.cons (X 0) (b 0) : Fin (n + 1) → Space_1 N)) + (n + 1) * Real.log (exists_bounded_radical_certificate (X 0)) ≤
      φ (X 0) + C.complex_curve_bound 0 φ X := by
  have hB : AnalyticOnNhd ℂ (fun z => (Fin.cons (X z) (b z) : Fin (n + 1) → Space_1 N)) (closedBall 0 1) := by
    intro z hz
    refine analyticAt_pi_iff.2 fun a => ?_
    refine Fin.cases ?_ (fun j => ?_) a
    · simpa using hX z hz
    · simpa using (analyticAt_pi_iff.1 (hb z hz)) j
  have hchar := (formHeight_1 N n C 0 φ hφ).2.2.2 X _ hX hB hF
  have hP : ∀ z ∈ sphere (0 : ℂ) |1|,
      0 ≤ box_approximation_bound 0 φ (X z) (Fin.cons (X z) (b z) : Fin (n + 1) → Space_1 N) := by
    intro z hz
    rw [abs_one] at hz
    obtain ⟨h1, h2⟩ := hS z hz
    have hg : 0 < sum_100 (Fin.cons (X z) (b z) : Fin (n + 1) → Space_1 N) := lt_of_lt_of_le (Real.exp_pos _) h2
    have : -φ (X z) ≤ Real.log (sum_100 (Fin.cons (X z) (b z) : Fin (n + 1) → Space_1 N)) :=
      (Real.le_log_iff_exp_le hg).2 h2
    simp only [box_approximation_bound, h1, Real.log_one]
    linarith
  have hav := Real.circleAverage_nonneg_of_nonneg hP
  rw [hchar]
  simp only [box_approximation_bound, add_zero, one_mul, sub_zero] at hav ⊢
  linarith

end w_arith.Hyperbolic_1.IntegrableDerivatives
