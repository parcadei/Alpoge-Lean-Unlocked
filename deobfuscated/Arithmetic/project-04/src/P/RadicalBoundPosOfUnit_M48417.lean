import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.ExistsEmbeddingTensorRetraction_M89577
import P.RadicalBoundPosOfUnit_M47531
import P.EvalSmulOfHomogeneousTernary_M37748

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.PolynomialMeasurability

open MultivariatePolynomialMeasure

variable {N n R : ℕ}

private theorem quadratic_value_smul_eq_sq_mul (a : ℂ) (y : Space_1 N) : exists_bounded_radical_certificate (a • y) = ‖a‖ ^ 2 * exists_bounded_radical_certificate y := by
  simp only [exists_bounded_radical_certificate, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem radical_bound_pos_of_unit {y : Space_1 N} (hy : y ≠ 0) : 0 < exists_bounded_radical_certificate y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩

private theorem exists_positive_normalizing_scalar {y : Space_1 N} (hy : y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ exists_bounded_radical_certificate (((r⁻¹ : ℝ) : ℂ) • y) = 1 := by
  have hp := radical_bound_pos_of_unit hy
  refine ⟨Real.sqrt (exists_bounded_radical_certificate y), Real.sqrt_pos.mpr hp, ?_⟩
  rw [quadratic_value_smul_eq_sq_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hp), inv_pow,
    Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

theorem homogeneous_system_pointwise_condition {C : ConeMatrixWitness N n} {δ : ℝ} {φ : Space_1 N → ℝ} {e : ℕ}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ}
    (h_loc_18719 : analytic_section_differentiability_condition) (hc : C.polynomial_cocycle_condition δ φ e σ c) :
    ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ i, C.HomogeneousOppositeMap y fun l => MvPolynomial.eval y (σ i l) := by
  intro y hy i
  obtain ⟨r, hr, h_loc_6260⟩ := exists_positive_normalizing_scalar hy.1
  have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hr).ne'
  have hu : ((r⁻¹ : ℝ) : ℂ) • y ∈ C.homogeneous_system_of_integral_extension := (((h_loc_18719 N n C.toCone).2.2 y hy).1 _ hr0).1
  have htu := (hc.2 _ hu h_loc_6260).1 i
  have h_loc_5812 : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h_loc_18247 := (((h_loc_18719 N n C.toCone).2.2 _ hu).1 _ h_loc_5812).2 _ htu
  have h_loc_99 : ((r : ℝ) : ℂ) • ((r⁻¹ : ℝ) : ℂ) • y = y := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
  rw [h_loc_99] at h_loc_18247
  intro j
  have h := h_loc_18247 j
  simp only [HomogeneousFormBounds.eval_smul_of_homogeneous_ternary (hc.1 i _)] at h
  have ten_101 : (((r⁻¹ : ℝ) : ℂ)) ^ e ≠ 0 := pow_ne_zero _ hr0
  have h' : ((r⁻¹ : ℝ) : ℂ) ^ e * (prime_factors_at_chart (C.eqn j) y ⬝ᵥ fun l => MvPolynomial.eval y (σ i l)) = 0 := by
    rw [← h]
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact (mul_eq_zero.mp h').resolve_left ten_101

theorem complex_frame_estimate (h_loc_18719 : analytic_section_differentiability_condition) {C : ConeMatrixWitness N n} {δ : ℝ} {φ : Space_1 N → ℝ} {e : ℕ}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ}
    (hc : C.polynomial_cocycle_condition δ φ e σ c) {T : ℝ} {X : ℂ → Space_1 N} {B : ℂ → Fin n → Space_1 N}
    {L : ℂ → Fin (n + 1) → Space_1 N} (hX : C.analytic_frame_condition T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (Matrix.of (polynomial_pairing_matrix σ c L X z)).PosDef := by
  have hy : X z ∈ C.homogeneous_system_of_integral_extension := (hX.1 z hz).1.1
  obtain ⟨r, hr, h_loc_6260⟩ := exists_positive_normalizing_scalar hy.1
  have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hr).ne'
  have hu : ((r⁻¹ : ℝ) : ℂ) • X z ∈ C.homogeneous_system_of_integral_extension := (((h_loc_18719 N n C.toCone).2.2 _ hy).1 _ hr0).1
  have hpos := (hc.2 _ hu h_loc_6260).2.2.1
  have h_loc_24499 : eval_polynomial_matrix c (X z) = Matrix.of fun i j =>
      MvPolynomial.eval (fun p => (((r⁻¹ : ℝ) : ℂ) • X z) p.1 * star ((((r⁻¹ : ℝ) : ℂ) • X z) p.2)) (c i j) := by
    rw [← PolynomialMeasure_6.eval_polynomial_matrix_smul c hr0 (X z), PolynomialMeasure_6.matrix_eval_star_eq c h_loc_6260]
  have hinj : Function.Injective (exists_embedding_tensor_retraction σ L X z).mulVec := by
    intro w w' h
    by_contra eva_108
    exact HomogeneousFormBounds.polynomial_chart_estimate h_loc_18719 hc hX hz (sub_ne_zero.mpr eva_108)
      (by rw [Matrix.mulVec_sub, h, sub_self])
  have hP := Matrix.PosDef.conjTranspose_mul_mul_same (h_loc_24499 ▸ hpos) hinj
  convert hP using 1
  ext a b
  rfl

end w_arith.Hyperbolic_1.PolynomialMeasurability
