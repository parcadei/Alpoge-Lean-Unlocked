import P.ExistsIntermediateFieldDescent_M99855
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.UniformPowerMemTransformSet_M28889
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.H
open Polynomial Finset Matrix IsHypersurfacePresentation finite_scale_index.L
variable {n : ℕ} {L : IntegralLieBracket n} {S : Finset ℂ} {P : ℚ[X]}
theorem integral_minpoly_of_field_extension (sp : has_prescribed_valuation_exponents.integer_polynomial_root_and_separation_bounds) (weighted_projectors_mul_inverse : has_prescribed_valuation_exponents.field_extension_polynomial_condition) : separable_minpoly_and_fixed_space := fun D => ⟨2 * D.n * D.n, fun 𝔱 x δ₀ δ N N' homogeneous_relation_matrix h₀ h ⟨is_compatible_lie_extension, _, A, _, hA, _⟩ l => by
  have a : ∀ δ, root_datum_compatible D 𝔱 δ → (minpoly ℚ δ).Separable ∧ ∀ b ∈ polynomial_relation_of_integral δ, ‖b‖ = 1 := fun δ h =>
    have := weighted_projectors_mul_inverse D x homogeneous_relation_matrix.1.1 δ h.1.1 h.2.1 ((mul_vec_mem_of_generators (W := LinearMap.eqLocus (toLin' (exists_positive_trace_ratio δ)) LinearMap.id)).2
      (fun a m => (lifted_matrix_mul_vec δ a).trans (congrArg cartier_operator_of_perfect_field (h.2.2 a m))) homogeneous_relation_matrix.1.2.2)
    ⟨this.2.1, fun b m => this.2.2.1 b (mem_rootSet.2 ⟨algebraic_independent_of_generation _, mem_polynomial_relation_iff_aeval_minpoly.1 m⟩)⟩
  have cont_diff_at_smul_fderiv_apply : ∀ {g : transform_compatible D.n ℚ} {v : complex_coordinate_condition D.n ℂ} {b : ℂ} (N : ℕ), quadratic_form_eq_neg_trace ℂ g *ᵥ v = b • v → quadratic_form_eq_neg_trace ℂ ((N : ℚ) • g) *ᵥ v = (N * b) • v :=
    fun N e => by rw [map_smul, smul_mulVec, e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  obtain ⟨s, u⟩ := a _ h₀
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := exists_finite_coordinates_of_rel_prime s h₀.2.2 l
  refine ⟨s, fun a => ⟨l1 a, h₀.2.2 a⟩, fun exists_symplectic_action_with_shift i => ?_⟩
  obtain ⟨d, d0, dl, hd⟩ := (spectral_condition_of_separable_minpoly s).den projection_sum_smul_eq_self rational_box_approximation_of_relation (R := N) polynomial_relation_card_le is_compatible_lie_extension (fun i j => by
    have := congrArg (fun B : transform_compatible D.n ℚ => (B i j : ℂ)) hA
    simp only [multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    exact this ▸ integer_eigenvalue_filtration _) fun b m => by
      obtain ⟨v, v0, e⟩ := exists_trace_eigenvector m
      exact ⟨factorial_smul_is_integral (hA ▸ integral_of_integer_matrix A) (cont_diff_at_smul_fderiv_apply N e) v0, by rw [norm_mul, u b m, mul_one, Complex.norm_natCast]⟩
  obtain ⟨δ₁, -, pl, -⟩ := sp D 𝔱 x homogeneous_relation_matrix
  have c : δ * δ₀ = δ₀ * δ := by
    obtain ⟨P, rfl⟩ := pl δ h
    obtain ⟨Q, rfl⟩ := pl δ₀ h₀
    rw [← map_mul, ← map_mul, mul_comm]
  have k : ∀ b ∈ polynomial_relation_of_integral δ₀, ∃ a : ℂ, IntegerEigenvalueFiltration (N' * a) ∧ ‖a‖ = 1 ∧ ∀ v, quadratic_form_eq_neg_trace ℂ δ₀ *ᵥ v = b • v → quadratic_form_eq_neg_trace ℂ δ *ᵥ v = a • v := fun b m => by
    obtain ⟨r, hr⟩ := exists_square_decomposition_of_quartic δ c h.2.2 b m
    obtain ⟨v, v0, e⟩ := exists_trace_eigenvector m
    exact ⟨r, factorial_smul_is_integral i (cont_diff_at_smul_fderiv_apply N' (hr v e)) v0, (a δ h).2 r ((spectral_condition_of_separable_minpoly (a δ h).1).pow_mul_mem_of_span_mul_le (hr v e) v0), hr⟩
  choose Z int_109 using hd ((N' : ℚ) • δ) fun b m => (k b m).elim fun r hr => ⟨_, hr.1, fun v e => cont_diff_at_smul_fderiv_apply N' (hr.2.2 v e)⟩
  choose Z' hZ' using hd ((N' : ℚ) • δ⁻¹) fun b m => (k b m).elim fun r hr => ⟨N' * r⁻¹, by
    rw [Complex.inv_eq_conj hr.2.1, ← map_natCast (starRingEnd ℂ), ← map_mul]
    exact map_isIntegral_int _ hr.1, fun v e => cont_diff_at_smul_fderiv_apply N' (by
      rw [eq_inv_smul_iff₀ (norm_ne_zero_iff.1 (hr.2.1.trans_ne one_ne_zero)), ← mulVec_smul, ← hr.2.2 v e, mulVec_mulVec, ← map_mul,
        nonsing_inv_mul _ h.2.1.isUnit, map_one, one_mulVec])⟩
  refine ⟨d, dl, mul_pos d0 exists_symplectic_action_with_shift, h.2.1, of Z, of Z', Matrix.ext fun i j => (int_109 i j).trans ?_, Matrix.ext fun i j => (hZ' i j).trans ?_⟩ <;>
  simp [mul_assoc]⟩
end finite_scale_index.RankedValueSpace.H
