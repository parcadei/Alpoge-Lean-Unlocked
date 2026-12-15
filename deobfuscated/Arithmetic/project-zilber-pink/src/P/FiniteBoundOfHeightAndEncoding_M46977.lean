import P.SeparatingFormFamily_M23661
import P.FiniteIndexCondition_M04431
import P.ExistsIntegralAdjointSeparator_M22991
import P.ExistsExponentialCountingParameters_M67857

set_option autoImplicit false
namespace PolynomialMethods.ArithmeticPolynomials_9.bounded_span_condition
open finite_scale_index

theorem finite_bound_of_height_and_encoding (lv : finite_scale_index.F.CanonicalHeights_1) (fr : RationalBoxApproximation.weighted_irreducibility_automorphism_condition) (ho : RationalBoxApproximation.analytic_differential_condition_7) (exists_valuation_comparison_family : RationalBoxApproximation.dehomogenization_coeff_spec_1) (exists_bezout_on_zero_locus : B.finite_encoding_bound) (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (a : RelativeForm_1) (b : FiltrationBreakpoints) : finite_index_condition_7 :=
    fun n L J M s m cont_diff_at_smul_fderiv_apply M0 lie_word_functional_list l r θ ζ local_congruence_of_intertwining => by
  have exists_projective_image_data := F.adjoint_translation_formula.projective_image_criterion_mono local_congruence_of_intertwining (le_integral_lift s)
  have e : coefficient_growth_condition L J θ M fun ω => exists_integral_lift_of_integer (ω + s) := fun Γ u v S => by
    have k : ∀ W, S = mem_of_iterate_smul_relation Γ W → mem_of_iterate_smul_relation (norm_kronecker_eq_mul L J M) S = S := by
      rintro W rfl
      exact RationalBoxApproximation.saturation_eq_self_iff.2 fun γ h => RationalBoxApproximation.saturation_eq_self_iff.1 (RationalBoxApproximation.relation_closure_subset (D := ⟨n, L, J, m⟩) le_rfl W) γ (u h)
    obtain ⟨p, q⟩ := (b n L J M s m cont_diff_at_smul_fderiv_apply M0 lie_word_functional_list l r θ ζ local_congruence_of_intertwining).2 Γ (Q.exists_uniform_integral_span_bound (D := ⟨n, L, J, m⟩) lv M0 u v) S
    exact ⟨fun ω c => c.elim fun _ z => Eq.subst (motive := has_bounded_height_1 L J θ _) (k _ z.2.2) (p ω c), fun V W o c => c.1.1.elim fun _ z =>
      Eq.subst (motive := fun Z => ValuationExtensionWithFrame L J Γ W (V ∩ Z)) (k _ z.2.2) (q V W o c)⟩
  exact ⟨a n L J M s m cont_diff_at_smul_fderiv_apply M0 lie_word_functional_list l r θ ζ local_congruence_of_intertwining, e, Q.H.polynomial_criterion_of_level_bounds (D := ⟨n, L, J, m⟩) lv fr ho exists_valuation_comparison_family exists_bezout_on_zero_locus n1 cont_diff_at_smul_fderiv_apply.1 M0 exists_projective_image_data (a n L J M (exists_integral_lift_of_integer s) m
    ⟨cont_diff_at_smul_fderiv_apply.1.trans (le_integral_lift s), fun i j k => (cont_diff_at_smul_fderiv_apply.2 i j k).trans (by exact_mod_cast le_integral_lift s)⟩ M0 lie_word_functional_list (l.trans (le_integral_lift s)) r θ ζ exists_projective_image_data) e⟩
end PolynomialMethods.ArithmeticPolynomials_9.bounded_span_condition
