import P.DotProductSingletonWords_M27608
import P.CommutingSpanInvolutionBound_M22096
import P.AnalyticNormEstimate_M26915

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.C.paired_transform_analytic_at_and_fderiv
open SiegelGeometry Matrix Complex SiegelGeometry.holds_for_admissible_forms.MatrixMinors PolynomialMatrix_4.P.M
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym weight_submonoid)
open PolynomialMatrix_4.P (ConjugatePeriodLattice bounded_correction_condition cont_diff_at_smul_fderiv_apply specialize_integer_variables)
variable {g : ℕ}

def opposite_eigenvalues_mul_eq_one (u : ConjugatePeriodLattice g) : invariant_forms_submodule g × ConjugatePeriodLattice g →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun p => complex_linear_map_of_rational u p.1 + u ⬝ᵥ p.2
    map_add' := fun e e' => by simp only [Prod.fst_add, Prod.snd_add, map_add, dotProduct_add]; ring
    map_smul' := fun c e => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
theorem period_pairing_apply (u : ConjugatePeriodLattice g) (p : invariant_forms_submodule g × ConjugatePeriodLattice g) : opposite_eigenvalues_mul_eq_one u p = complex_linear_map_of_rational u p.1 + u ⬝ᵥ p.2 := rfl
theorem norm_linear_map_le (u : ConjugatePeriodLattice g) : ‖opposite_eigenvalues_mul_eq_one u‖ ≤ ‖complex_linear_map_of_rational u‖ + g * ‖u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  rw [period_pairing_apply, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (((complex_linear_map_of_rational u).le_opNorm _).trans (by gcongr; exact norm_fst_le p))
    ((norm_dot_product_le_1 _ _).trans ?_))
  rw [mul_assoc]; gcongr; exact norm_snd_le p

theorem continuous_matrix_principle : paired_transform_analytic_at_and_fderiv := by
  intro g Λ a b F p hΛ hF hp
  have polynomial_atlas_data : bounded_correction_condition fun u : ConjugatePeriodLattice g => ((Real.exp (g * ‖u‖) : ℝ) : ℂ) :=
    bounded_correction_of_exponential_growth (A := 1) (B := g) zero_le_one (by positivity) fun u => by
      rw [one_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; gcongr; exact norm_commutator_le u
  obtain ⟨r, hr, s⟩ := exists_exponential_summability a b hΛ (hasse_deriv_mul (hasse_deriv_mul hF (bounded_correction_exp p.2 fun _ => le_rfl)) polynomial_atlas_data) hp
  have m0 := lt_min hr one_pos
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := SiegelGeometry.holds_for_admissible_forms.analytic_norm_estimate _ _ (fun n => F (commuting_span_involution_bound (eva_110 Λ a n)) * ex (commuting_span_involution_bound (eva_110 Λ a n) ⬝ᵥ commuting_span_involution_bound b))
    (fun n => opposite_eigenvalues_mul_eq_one (commuting_span_involution_bound (eva_110 Λ a n))) p (min r 1) m0 (Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => by
      generalize commuting_span_involution_bound (eva_110 Λ a n) = u
      have k : min r 1 * ‖opposite_eigenvalues_mul_eq_one u‖ ≤ r * ‖complex_linear_map_of_rational u‖ + g * ‖u‖ :=
        calc _ ≤ min r 1 * (‖complex_linear_map_of_rational u‖ + g * ‖u‖) := by gcongr; exact norm_linear_map_le u
          _ ≤ _ := by
            rw [mul_add]
            exact add_le_add (by gcongr; exact min_le_left _ _) (mul_le_of_le_one_left (by positivity) (min_le_right _ _))
      simp only [Pi.mul_apply, norm_mul, norm_exp, norm_real, Real.norm_eq_abs, Real.abs_exp, period_pairing_apply, add_re]
      calc _ ≤ ‖F u‖ * ‖ex (u ⬝ᵥ commuting_span_involution_bound b)‖ * Real.exp ((complex_linear_map_of_rational u p.1).re + (u ⬝ᵥ p.2).re + (r * ‖complex_linear_map_of_rational u‖ + g * ‖u‖)) := by gcongr
        _ = _ := by simp only [Real.exp_add]; ring) s)
  have e : (fun p : invariant_forms_submodule g × ConjugatePeriodLattice g => cont_diff_at_smul_fderiv_apply Λ a b (fun u => F u * specialize_integer_variables p.2 u) p.1) =
      fun y => ∑' n, F (commuting_span_involution_bound (eva_110 Λ a n)) * ex (commuting_span_involution_bound (eva_110 Λ a n) ⬝ᵥ commuting_span_involution_bound b) * exp (opposite_eigenvalues_mul_eq_one (commuting_span_involution_bound (eva_110 Λ a n)) y) := funext fun y => by
    rw [rational_linear_map_bound]; exact tsum_congr fun n => by simp only [specialize_integer_variables, period_pairing_apply, exp_add]; ring
  rw [e]
  refine ⟨shifted_commutator_sandwich_eq_zero, fun ξ => ?_⟩
  rw [← (mul_106 ξ).tsum_eq, rational_linear_map_bound]
  exact tsum_congr fun n => by simp only [specialize_integer_variables, period_pairing_apply, exp_add, rational_linear_map_apply _ ξ.1]; ring

end differentiable_function_integral_estimate.C.paired_transform_analytic_at_and_fderiv
