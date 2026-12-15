import P.SubstitutionOfIntegralPolynomialTests_M98322
import P.RadicalBoundPosOfUnit_M47531

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.Log_1.AnalyticMeasurability_1

open w_arith.Hyperbolic_1.MultivariatePolynomialMeasure w_arith.Hyperbolic_1.PolynomialMeasure_6

variable {N n : ℕ}

theorem exists_uniform_growth_exponent_1 (h_loc_12706 : PrimeFamilyEstimates) (h_loc_18719 : analytic_section_differentiability_condition) (h_loc_21774 : analytic_derivative_condition_65) {C : ConeMatrixWitness N n} {δ : ℝ}
    {φ : Space_1 N → ℝ} {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.polynomial_cocycle_condition δ φ h) :
    ∃ β : ℕ, 1 ≤ β ∧ ∀ (X : ℂ → Space_1 N) (η : ℂ → Space_1 C.R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → X z ∈ C.homogeneous_system_of_integral_extension →
        -(β : ℝ) * measurable_fiber_integral_sum (X z) (deriv X z) ≤ mem_weight_subgroup_of_block_diagonal (fun t => Real.log (exists_hermitian_quadratic_potential (eval_polynomial_matrix h (X t)) (η t))) z 1 := by
  set K : Set (Space_1 N) := {y ∈ C.homogeneous_system_of_integral_extension | exists_bounded_radical_certificate y = 1} with h_loc_10744
  have hK : IsCompact K := (h_loc_18719 N n C.toCone).1
  have h0 : (0 : Space_1 N) ∉ K := fun h => h.1.1 rfl
  have h_loc_22298 : ∀ y ∈ K, (Matrix.of ((fun y : Space_1 N => fun i j => eval_polynomial_matrix h y i j) y)).PosDef := by
    intro y hy
    have hy' := (hc y hy.1 hy.2).1
    have he : Matrix.of ((fun y : Space_1 N => fun i j => eval_polynomial_matrix h y i j) y) =
        Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (h i j) := by
      rw [← matrix_eval_star_eq h hy.2]
      rfl
    rw [he]
    exact hy'
  have eval_weighted_homogeneous_smul_1 : ∀ (a : ℂ) (y : Space_1 N), a ≠ 0 →
      (fun y : Space_1 N => fun i j => eval_polynomial_matrix h y i j) (a • y) = (fun y : Space_1 N => fun i j => eval_polynomial_matrix h y i j) y := by
    intro a y ha
    simp only [eval_polynomial_matrix_smul h ha y]
  obtain ⟨b, hb, hB⟩ := h_loc_21774 N C.R (fun y => fun i j => eval_polynomial_matrix h y i j) K (cont_diff_on_eval_polynomial_matrix h) eval_weighted_homogeneous_smul_1 hK h0 h_loc_22298
  refine ⟨⌈b⌉₊ + 1, le_add_self, fun X η z hX hη h_ne_zero_955 h_loc_21766 => ?_⟩
  refine le_trans (b := -b * measurable_fiber_integral_sum (X z) (deriv X z)) ?_ ?_
  · have hf : 0 ≤ measurable_fiber_integral_sum (X z) (deriv X z) := (((h_loc_12706 N 0).2 (X z) h_loc_21766.1).2 (deriv X z)).2.1
    have : b ≤ ((⌈b⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil b]
    nlinarith
  have hpos : 0 < exists_bounded_radical_certificate (X z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h_loc_21766.1
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
      (Finset.single_le_sum (f := fun j => ‖X z j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  set a : ℂ := (((Real.sqrt (exists_bounded_radical_certificate (X z)))⁻¹ : ℝ) : ℂ) with ha
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact_mod_cast (inv_pos.mpr (Real.sqrt_pos.mpr hpos)).ne'
  have hmem : a • X z ∈ K := by
    refine ⟨((h_loc_18719 N n C.toCone).2.2 (X z) h_loc_21766).1 a ha0 |>.1, ?_⟩
    simp only [exists_bounded_radical_certificate, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [← Finset.mul_sum, ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hpos.le]
    exact inv_mul_cancel₀ hpos.ne'
  exact hB X η z hX hη h_ne_zero_955 ⟨a, hmem⟩

end w_arith.Hyperbolic_1.Log_1.AnalyticMeasurability_1
