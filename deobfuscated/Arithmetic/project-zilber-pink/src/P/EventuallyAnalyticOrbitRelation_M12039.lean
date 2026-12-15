import P.PolynomialFiltrationCondition_M73633
import P.PrimeQuotientEstimate_M01167

set_option autoImplicit false
namespace PolynomialMethods.G
open finite_scale_index PolynomialMethods.U.Pol_101

theorem eventually_analytic_orbit_relation : intermediate_field_matrix_condition_2 := fun n L J _ J' m M R r θ' ζ k a b => by
  have h := quotient_relations_eq L m
  obtain ⟨θ, p, q⟩ : ∃ θ, level_set_condition L (prime_quotient_substitution_relations L J) (mollify_support_and_fderiv L J) (norm_kronecker_eq_mul L J) θ M R ζ ∧
      evaluation_image L (prime_quotient_substitution_relations L J) (mollify_support_and_fderiv L J) θ = evaluation_image L (prime_quotient_substitution_relations L J') (mollify_support_and_fderiv L J') θ' := by
    rw [← h, ← mollify_congr L m, ← kronecker_norm_invariant h]
    exact ⟨θ', (projective_image_criterion_1 L).1 a, rfl⟩
  refine ⟨θ, (projective_image_criterion_1 L).2 p, ?_⟩
  unfold complex_matrix_condition_4 Over rational_subspace_weight_condition at b ⊢
  rwa [show con_100 L J θ = con_100 L J' θ' from q, ← h, ← kronecker_norm_invariant h, ← specialization_bounds_eq_1 h]

end PolynomialMethods.G
