module
public import P.IndexedGrowthProperty_M55995

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses w_arith.V.EffectiveHeightBounds exponential_integrability_inequality HeightTransfer_1 Moc_101

def computable_map_condition : Prop := uniform_growth_bound_1 size_bound_1

def computable_family_condition_1 : Prop := indexed_growth_property 0 fun G => Num_100 G → StableLiftFamily (jump_1^[2] G) (arithmetic_polynomial_condition G)

def effective_enumeration_condition_1 : Prop := indexed_growth_property 4 number_field_polynomial_log_condition

def computable_reduction_condition : Prop := indexed_growth_property 4 finite_set_log_bound

def is_computable : Prop := indexed_growth_property 8 height_discriminant_specialization_criterion

def computability_condition_19 : Prop := indexed_growth_property 9 minimal_polynomial_growth_condition

def computable_encoding_condition : Prop := indexed_growth_property 10 log_height_discriminant_estimate

def effective_construction_condition : Prop := indexed_growth_property 10 finite_log_bound_arithmetic_polynomial_condition

def computable_bound_condition_2 : Prop := indexed_growth_property 10 nat_function_growth_condition_1

def recursive_predicate_condition : Prop := indexed_growth_property 10 fun G => Lang_1.arithmetic_degree_bounds G G

def computable_map_condition_1 : Prop := indexed_growth_property 1 adapted_basis_valuation_condition

def effective_reduction_condition : Prop := indexed_growth_property 1 alg_size_bound_of_polynomial_root

def computable_sequence_condition : Prop := indexed_growth_property 1 minpoly_degree_and_coeff_size_bounds

def recursive_coding_condition : Prop := indexed_growth_property 1 arithmetic_period_condition

def computable_selection_condition : Prop := indexed_growth_property 1 exists_bounded_height_kernel_vector

def effective_construction_condition_1 : Prop := indexed_growth_property 1 field_descent_hypothesis_1

def intermediate_field_indexed_growth : Prop := indexed_growth_property 1 intermediate_field_condition_33

def degree_bound_mono_in_parameters : Prop := ∀ (d : ℕ) (e C e' C' : ℕ → ℕ), (∀ n, e n ≤ e' n) → (∀ n, C n ≤ C' n) →
  NumberFieldPolynomials_2.degree_bound_condition_3 d e C → NumberFieldPolynomials_2.degree_bound_condition_3 d e' C'

def computable_family_condition : Prop := Lang_1.number_field_polynomial_vanishing_condition

def recursive_function_condition : Prop := Computable field_computation_bound

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
