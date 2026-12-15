import P.NormSqMulPowLeSumOfSquares_M43018
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.AbsoluteValueComparisonOfExtensionTest_M86979
import P.ExistsIntegralCommutatorExpansion_M20025
import P.LieRepresentationOfAdjointGeneration_M35830

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.number_field_polynomial_bound.C
open finite_scale_index NumberFieldPolynomials_5
open polynomial_differentiation_condition_1 (has_valuation_pullback_bounds)
variable (S : DerivationEmbeddingInvariance) (D : IsHypersurfacePresentation) (n : ℕ)
def translation_domain := norm_sq_mul_pow_le_sum_of_squares fun h : IntegralFieldExtensions_4.polynomial_atlas_prime_condition => h n
def arithmetic_translation_condition := norm_sq_mul_pow_le_sum_of_squares fun h : IntegralFieldExtensions_4.number_field_generation_of_filtered_span => h n
def bounded_translation_set := norm_sq_mul_pow_le_sum_of_squares fun h : IntegralFieldExtensions_4.irreducibility_polynomial_measure_condition S => h n
def translation_cover := norm_sq_mul_pow_le_sum_of_squares fun h : IntegralFieldExtensions_4.saturation_equivalence_for_tripotent_data S => h n
def auxiliary_data := norm_sq_mul_pow_le_sum_of_squares fun h : IntegralFieldExtensions_4.weierstrass_field_condition S => h n
def prime_coordinate_data := norm_sq_mul_pow_le_sum_of_squares fun h : idempotent_component_hom.parametric_polynomial_prime_condition => h n
def base_datum := norm_sq_mul_pow_le_sum_of_squares fun h : polynomial_differentiation_condition_1.finite_fiber_closure => h n
def auxiliary_datum := norm_sq_mul_pow_le_sum_of_squares fun h : polynomial_differentiation_condition_1.scale_dominance_valuation_extension => h n
def core_data := norm_sq_mul_pow_le_sum_of_squares fun h : polynomial_differentiation_condition_1.differential_growth_condition => h n
def core_data_3 := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.local_test_polynomial_differential_condition S ∧ has_valuation_pullback_bounds D => h.1 D h.2
def translation_index := norm_sq_mul_pow_le_sum_of_squares fun h : idempotent_component_hom.exists_vanishing_component_of_large_order S ∧ has_valuation_pullback_bounds D => h.1 D h.2
def core_data_2 := norm_sq_mul_pow_le_sum_of_squares fun h : IntegralFieldExtensions_4.bounded_integral_lie_matrix_realization S ∧ has_valuation_pullback_bounds D ∧ idempotent_component_hom.NaturalScalarFamilyCondition (S.C D) => h.1 D h.2.1 h.2.2 n
def core_data_witness_predicate := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.number_field_valuation_condition_101 S ∧ has_valuation_pullback_bounds D => h.1 D h.2 n
end PolynomialMethods.number_field_polynomial_bound.C
