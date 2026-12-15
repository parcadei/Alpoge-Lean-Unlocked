import P.DifferentialHeightData_M94968
import P.ExistsUniformBoundOfSmallSqIntegral_M53652
set_option autoImplicit false

namespace ProjectiveVarieties_1.centralizes_rational_vector
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

theorem matrix_submodule_of_algebra_and_matrix : height_data_analytic_differential_condition → bounded_reduction_derivative_condition → analytic_differentiation_principle_1 := by
  intro pl eigenvalue_valuation_eq_of_integral_left_mul n r p N T Y transfer_invariant_valuation_predicate hN wt on sp
  obtain ⟨exists_uniform_bound_of_bounded_displacement, v⟩ := eigenvalue_valuation_eq_of_integral_left_mul r
  have exists_bezout_on_zero_locus : ∀ X : Matrix (Fin r) (Fin r) ℂ, ‖exi_110 X‖ ^ 2 = (trace (Xᴴ * X)).re := fun X => by
    rw [← (v X X).1]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (exi_110 X)).symm
  obtain ⟨-, p2, projection_eq_of_bracket_eq_zero, -⟩ := pl (Matrix (Fin r) (Fin r) ℂ) n N
  obtain ⟨bracket_quadratic_form_le, -, definable_formula_exists_arrays, eva_104, -⟩ := projection_eq_of_bracket_eq_zero transfer_invariant_valuation_predicate
  have he : ∀ k, (thi_100 n k N)ᴴ = thi_100 n k N := (p2 (fun x x' => xᴴ = x') N conjTranspose_one hN (by
    rintro x _ y _ rfl rfl
    exact ⟨conjTranspose_add x y, conjTranspose_mul x y⟩) (by
    rintro c x _ rfl
    exact (conjTranspose_smul (c : ℂ) x).trans (congrArg (· • xᴴ) (Complex.conj_ofReal c)))).1
  have evr_100 : ‖exi_110 N‖ ^ 2 ≤ (n : ℝ) ^ 2 * r := by
    rw [exists_bezout_on_zero_locus, hN]
    refine uniformized_torsion_subgroup.trace_square_real_le (P := fun k => thi_100 n k N) definable_formula_exists_arrays eva_104 fun k => (sq_nonneg ‖exi_110 (thi_100 n k N)‖).trans_eq ?_
    rw [exists_bezout_on_zero_locus, he, bracket_quadratic_form_le, if_pos rfl]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 sp
  have e : ∑ a, c a • Y a = T := exists_uniform_bound_of_bounded_displacement.1 (by simpa only [map_sum, map_smul] using hc)
  have e2 : exi_110 (Tᴴ * T - T * Tᴴ) = ∑ a, c a • exi_110 (Tᴴ * Y a - Y a * Tᴴ) := by
    have h := uniformized_torsion_subgroup.adjoint_commutator_estimate Tᴴ c Y
    rw [e] at h
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  have blm_100 := uniformized_torsion_subgroup.exists_uniform_bound_of_small_sq_integral on (fun a => exi_110 (Tᴴ * Y a - Y a * Tᴴ)) c
  rw [hc, ← e2] at blm_100
  have def_100 : 2 * ‖exi_110 T‖ ^ 2 ≤ ‖exi_110 N‖ * ‖exi_110 (Tᴴ * T - T * Tᴴ)‖ := by
    refine le_trans (le_of_eq ?_) (re_inner_le_norm (𝕜 := ℂ) _ _)
    rw [(v _ _).1, hN, uniformized_torsion_subgroup.fraction_field_evaluation wt, exists_bezout_on_zero_locus]
    simp
  exact uniformized_torsion_subgroup.exists_exponential_counting_parameters (sq_nonneg _) (Finset.sum_nonneg fun a _ => sq_nonneg _) def_100 evr_100 blm_100

end ProjectiveVarieties_1.centralizes_rational_vector
