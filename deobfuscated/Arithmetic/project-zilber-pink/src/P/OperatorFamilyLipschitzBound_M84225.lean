import P.BoundLeNormMulPow_M82933
import P.ExistsIndicesOfPrimePresentation_M03563
import P.ExistsUniformHypersurfaceExponent_M19944
import P.OneMatrixAction_M12715

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
open Matrix Filter finite_scale_index.L finite_scale_index.H
open Module (finrank)

open Polynomial in
theorem operator_family_lipschitz_bound (weighted_projectors_mul_inverse : SiegelGeometry.F.zilber_pink_height_bound_13) (red : valuation_reduction_principle) (exists_polynomial_relation_of_periodic : analytic_differentiability_condition_2) (separating_coordinates_smul : unlikely_intersection_height_bound) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (lo : Z.polynomial_identity_condition_5) (euler_derivation_extension : theta_exponential_bounds)
    (transfer_invariant_valuation_predicate : scaled_integrality_and_embedding_bounds) (number_field_property_of_siegel : hypersurface_size_condition_1) (S : DerivationEmbeddingInvariance) : absolute_value_height_condition S := fun D => by
  generalize S.C D = M
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  have b := (M.base 3 three_pos dvd_rfl).1
  obtain ⟨k, hk⟩ := exists_uniform_hypersurface_exponent exists_polynomial_relation_of_periodic separating_coordinates_smul dyadic_quadratic_valuation_bound cn lo euler_derivation_extension number_field_property_of_siegel c b
  obtain ⟨c₀, PP, c0, local_orbit_comparison⟩ := red D
  obtain ⟨k₁, shifted_commutator_sandwich_eq_zero, h1⟩ := ((eventually_ge_atTop 1).and ((eventually_all_finset PP).2 fun P _ => hk P c₀ c0)).exists
  obtain ⟨c₁, h2⟩ := exists_indices_of_prime_presentation (D := D) transfer_invariant_valuation_predicate ((scaled_mul_mem_filtration D.L ℤ).det.natAbs ^ 2)
  obtain ⟨e, he⟩ := exists_pow_ge_polynomial (((C (k : ℝ) + 1) * (C (M.r 3 : ℝ) * (X * X) + X) ^ k₁ + X) ^ c₁)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one] at he
  refine ⟨e, fun y F η V B hi ho o d => ?_⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := local_orbit_comparison y hi.1
  have g := holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level hγ
  obtain ⟨o', ws', md'⟩ := local_approximation_bound.trdeg_of_independent_coordinate_polynomials canonical_heights group_module_condition_2 g o
  have eta_pos := ho.1
  have d0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have constantZero_1 : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨X₀, hX⟩ : ∃ X₀ : ℝ, X₀ = finrank ℚ F + η + B + 2 := ⟨_, rfl⟩
  have log_product_ratio_le_matrix_bound : 2 ≤ X₀ := by linarith
  have tendsto_inv_pow_at_top_zero : 0 ≤ (M.r 3 : ℝ) * (X₀ * X₀) := by positivity
  have r1 : (M.r 3 : ℝ) * (finrank ℚ F * η) ≤ M.r 3 * (X₀ * X₀) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) eta_pos (by linarith)) (Nat.cast_nonneg _)
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, mul_le_small_rpow⟩ := h1 P hP _ _ B (M.r 3 * (X₀ * X₀) + X₀) r o' (local_approximation_bound.matrix_condition_map g d) (by linarith) (by linarith) (by
    rw [Z.PolynomialDifferentials_2.theta_height_invariant b hi.1 hγ]
    exact (Real.exp_le_exp.2 (by linarith)).trans (depth weighted_projectors_mul_inverse hi ho))
  rw [md'] at mul_le_small_rpow
  have polynomial_identity_property_1 : 2 ≤ (M.r 3 * (X₀ * X₀) + X₀) ^ k₁ := le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have mono : ∀ j : ℕ, ((k + 1) * (M.r 3 * (X₀ * X₀) + X₀) ^ k₁ + j) ^ c₁ ≤ (finrank ℚ F + η + B + j + 2) ^ e := fun j => by
    have eventually_eq_of_equal_invariants : (0 : ℝ) ≤ j := j.cast_nonneg
    refine le_trans ?_ (he _ (by linarith))
    have a1 : X₀ ≤ finrank ℚ F + η + B + j + 2 := by linarith
    have a2 : (j : ℝ) ≤ finrank ℚ F + η + B + j + 2 := by linarith
    generalize (finrank ℚ F + η + B + j + 2 : ℝ) = X₁ at a1 a2
    have a3 : 0 ≤ X₁ := by linarith
    gcongr
  generalize (M.r 3 * (X₀ * X₀) + X₀) ^ k₁ = Z at mixed_anticommutator_eq_scaled_delta mul_le_small_rpow polynomial_identity_property_1 mono
  have h_loc_1966 : 0 ≤ k * Z := by positivity
  obtain ⟨I, hI⟩ := h2 _ _ _ _ _ ((k + 1) * Z) _ Y (by linarith) (by linarith) (one_le_pow₀ (Real.one_le_exp (by linarith)))
    ((Real.exp_nat_mul Z k).symm.trans_le (Real.exp_le_exp.2 (by linarith))) mul_le_small_rpow
  refine ⟨I, fun j Φ hΦ z => hI j Φ hΦ fun α N bounded_relation_complexity_of_section_coordinate n m => ?_⟩
  obtain ⟨x, x1, deformed_anticommutator⟩ := ws'.ge ⟨bounded_relation_complexity_of_section_coordinate.hom.2 _ o'.1, m⟩
  replace deformed_anticommutator : arithmeticAction_1 γ x = exists_positive_trace_ratio α *ᵥ arithmeticAction_1 γ y := deformed_anticommutator
  have norm_leading_coeff_mul_le := (RationalAutomorphismLevel.inv_height_bound_iff_mul_mem (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level (inv_mem hγ))).mul (bounded_relation_complexity_of_section_coordinate.mul (RationalAutomorphismLevel.inv_height_bound_iff_mul_mem g))
  rw [one_mul, mul_one] at norm_leading_coeff_mul_le
  have ex : W.aeval_eq_zero_iff_of_prime_relation (inv_height_bound_iff_mul_mem γ⁻¹ * (α * inv_height_bound_iff_mul_mem γ)) y = x := by
    show exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ⁻¹ * (α * inv_height_bound_iff_mul_mem γ)) *ᵥ y = x
    rw [matrix_transform_mul_1, matrix_transform_mul_1, ← mulVec_mulVec, ← mulVec_mulVec, local_approximation_bound.action_matrix_mul_vec, local_approximation_bound.action_matrix_mul_vec, ← deformed_anticommutator, ← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel, local_approximation_bound.one_matrix_action]
  have map_zeta_ratio_inv_action := z _ _ norm_leading_coeff_mul_le.hom norm_leading_coeff_mul_le.exi_145 (((Real.log_le_iff_le_exp (Nat.cast_pos.2 norm_leading_coeff_mul_le.exi_145.1)).2 n).trans (mono j)) (by rwa [ex])
  obtain ⟨s, -, eval_sum_smul_basis⟩ := (b.sep x x1.1 _ (local_approximation_bound.aeval_mem_valuation_subring_2 g x1.1)).2 ⟨γ, hγ, rfl⟩
  rw [ex] at map_zeta_ratio_inv_action
  rw [← deformed_anticommutator, eval_sum_smul_basis]
  exact (ev_algebra_map_mul hΦ s (M.θ 3 x ∘ I)).trans (by rw [map_zeta_ratio_inv_action, mul_zero])

end finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
