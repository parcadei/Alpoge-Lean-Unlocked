import P.TransferDefinableIffFromDistinguishedM_M72156
import P.ContDiffAndPolynomialOfLinearGenerator_M90223
import P.ExistsBoundedCounterexampleCondition_M36685

set_option autoImplicit false
namespace PolynomialMethods.prime_measure_bound_condition_1

theorem exists_column_choice_for_det_product : tagged_matrix_uniform_bound (A 100) := valuation_growth_of_local_bounds finite_scale_index.BinaryPolynomial_1.box_residue.matrix_submodule_property_7 K.box_parametrization_principle.pow_lt_of_scaled_bound K.box_parametrization_principle.complex_automorphic_norm_spec
theorem valuation_growth_of_generators {F : ℕ → ℕ} (g : GradedFractionGenerators F) : tagged_matrix_uniform_bound (mem_succ_of_bounded_iteration F) := exists_column_choice_for_det_product.mono (K.generated_subring_le g (n := 99) (by omega))

end PolynomialMethods.prime_measure_bound_condition_1
