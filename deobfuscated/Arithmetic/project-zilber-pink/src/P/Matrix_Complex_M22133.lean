import P.DotProductSingletonWords_M27608
import P.CommutingSpanInvolutionBound_M22096

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.C.vanishes_on_lifts
open SiegelGeometry Matrix Complex SiegelGeometry.holds_for_admissible_forms.MatrixMinors PolynomialMatrix_4 PolynomialMatrix_4.P PolynomialMatrix_4.P.M
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym weight_submonoid)

theorem nz (eval_sum_smul_basis : analytic_polynomial_family_condition_2) : vanishes_on_lifts := by
  intro g M hM v wed_100 z α hα hz h
  have hΛ : exists_ring_maps_with_nilpotent_images 2 (g + 8) ≤ M / 2 := by
    have : 2 * exists_ring_maps_with_nilpotent_images 2 (g + 8) ≤ M := (Nat.mul_le_pow (a := 2) (by norm_num) _).trans hM.1
    omega
  have h2 : (2 : ℝ) ≤ (M / 2 : ℕ) := by exact_mod_cast le_trans (by omega) ((term_le_fibre_bound 2 (g + 8)).trans hΛ)
  obtain ⟨b, rfl⟩ : ∃ b : Fin g → ℝ, z = sym v *ᵥ commuting_span_involution_bound α + commuting_span_involution_bound b :=
    ⟨fun j => (z j).re - ((sym v).map re *ᵥ α) j, funext fun j => Complex.ext (by simp [mulVec, dotProduct])
      (by simpa [mulVec, dotProduct] using congrFun hz j)⟩
  have k := (eval_sum_smul_basis g (M / 2) α b [] hΛ hα (by simp) v wed_100).2.1
  have t : ∀ F, EvenAutomorphicFunctionConditions M 0 0 F v = cont_diff_at_smul_fderiv_apply (M / 2) 0 0 F v := fun F => by
    unfold EvenAutomorphicFunctionConditions; congr <;> funext j <;> simp
  have e : cont_diff_at_smul_fderiv_apply (M / 2) α b (fun _ => 1) v = ex (commuting_span_involution_bound α ⬝ᵥ sym v *ᵥ commuting_span_involution_bound α / 2 + commuting_span_involution_bound α ⬝ᵥ commuting_span_involution_bound b) *
      EvenAutomorphicFunctionConditions M 0 0 (specialize_integer_variables ((2 * Real.pi * I) • (sym v *ᵥ commuting_span_involution_bound α + commuting_span_involution_bound b))) v := by
    rw [t, rational_linear_map_bound, rational_linear_map_bound, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have c0 : commuting_span_involution_bound (0 : Fin g → ℝ) = 0 := funext fun _ => ofReal_zero
    rw [show commuting_span_involution_bound (eva_110 (M / 2) α n) = commuting_span_involution_bound α + commuting_span_involution_bound (eva_110 (M / 2) 0 n) from funext fun j => by simp [commuting_span_involution_bound, eva_110], c0]
    generalize commuting_span_involution_bound (eva_110 (M / 2) 0 n) = w
    simp only [specialize_integer_variables, ex, rational_linear_map_apply, one_mul, ← exp_add, dotProduct_zero, dotProduct_smul, smul_eq_mul, add_dotProduct,
      dotProduct_add, mulVec_add, dot_mul_vec_comm_of_symm (sym_is_symmetric_1 v) (commuting_span_involution_bound α) w]
    congr 1; ring
  simp only [List.map_nil, List.prod_nil, if_true, e, h, mul_zero, zero_div, zero_sub, norm_neg, norm_one] at k
  rw [le_div_iff₀ (by linarith)] at k
  linarith

end differentiable_function_integral_estimate.C.vanishes_on_lifts
