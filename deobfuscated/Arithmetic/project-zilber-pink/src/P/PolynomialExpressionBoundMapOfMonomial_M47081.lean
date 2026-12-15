import P.BlockMatrixCommutatorEq_M17472
import P.BlockMatrixCommutatorEq_M90916

set_option autoImplicit false
namespace PolynomialMethods.prime_finset_condition_6
open PolynomialMethods.AckermannBounds_1
variable {F G : Sc}
theorem polynomial_expression_bound_map_of_monomials (h : ∀ R, A 9 R ≤ F R) : intermediate_field_elimination_condition_1 F := fun _ _ _ _ _ _ _ => matrix_submodule.monotone_scale_operator_estimate h
theorem power_series_lift_comparison (h : domain_vector_condition F G) : intermediate_field_continuity_condition_3 G := fun R σ _ _ b c => ⟨fun _ _ p u s => valuation_tuple_equivalent.mono ((valuation_bound_mono_3 (by omega) R).trans (h.hierarchy_le_of_domain_vector R)) (matrix_submodule.valuation_equivalent_of_countable_locus b c p u s),
  fun _ _ _ m x0 e => is_dependent_over_set_mono_1 (matrix_submodule.isolate_weight_component b c m x0 e) ((PolynomialMethods.K.generated_subring_le h.1 (by omega) R).trans (h.valuation_le_aeval_pow R 5))⟩
end PolynomialMethods.prime_finset_condition_6
