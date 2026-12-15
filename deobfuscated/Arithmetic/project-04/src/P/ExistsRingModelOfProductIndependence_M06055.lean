import P.OrthogonalTripotentDecomposition_M32657
import P.ExistsResidueSpecialization_M40362

set_option autoImplicit false
namespace UniformBounds_1.GeneratedSubfields
theorem exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition := by
  refine ⟨fun k F L _ _ _ _ _ _ _ _ K _ _ j fg hg fr => ?_, fun k K _ _ _ _ fg F _ _ => ?_⟩
  · obtain ⟨σ, _, z, hz⟩ := exists_finite_transcendence_basis fg
    have definable_formula_forall_of_reindex := theta_congruence_of_odd_level j hz fr.1 fr.2
    exact ⟨exists_iterate_stable_prime_subset hg j hz definable_formula_forall_of_reindex fr.1, fun ι ψ h => algebraic_dependence_over_tower hg j hz definable_formula_forall_of_reindex h, fun F' L' _ _ _ _ _ _ j' s fr' => lift_unique_of_jacobian hg j hz definable_formula_forall_of_reindex fr.1 j' s (theta_congruence_of_odd_level j' hz fr'.1 fr'.2)⟩
  · obtain ⟨σ, _, z, hz⟩ := exists_finite_transcendence_basis fg
    exact exists_extension_of_transcendence_basis hz F
end UniformBounds_1.GeneratedSubfields
