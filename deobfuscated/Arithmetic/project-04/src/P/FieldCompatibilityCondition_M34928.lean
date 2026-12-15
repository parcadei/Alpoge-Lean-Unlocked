module
public import P.SequenceBoundCondition_M74793

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses w_arith.V.EffectiveHeightBounds

def field_compatibility_condition_1 : Prop := sequence_bound_condition 3 Pol_100.EquivariantRadialContraction

def field_extension_compatibility_condition : Prop := sequence_bound_condition 3 field_coordinate_bound_for_projective_data

def field_generation_compatibility_condition : Prop := sequence_bound_condition 4 SmoothCenterResolutionWithNormalizedGap

def coset_sequence_bound : Prop := sequence_bound_condition 7 coset_bound_condition

def number_field_polynomial_sequence_bound : Prop := sequence_bound_condition 8 multi_index_number_field_polynomial_condition

def arithmetic_polynomial_sequence_bound : Prop := sequence_bound_condition 8 arithmetic_mv_polynomial_condition_2

def field_embedding_compatibility_condition : Prop := sequence_bound_condition 8 fun G => FiniteIndexData.arithmetic_predicate_condition G fun _ => True

def field_tower_compatibility_condition : Prop := sequence_bound_condition 8 effective_faltings_coset_bound_candidate

def local_absolute_value_sequence_bound : Prop := sequence_bound_condition 8 Field.local_absolute_value_condition_2

def field_isomorphism_condition_1 : Prop := sequence_bound_condition 8 multiindex_polynomial_bound

def field_relation_condition : Prop := sequence_bound_condition 8 polynomial_integrality_condition_3

def field_basis_condition_1 : Prop := sequence_bound_condition 8 number_field_polynomial_condition_1

def field_element_condition_1 : Prop := sequence_bound_condition 8 number_field_polynomial_hypothesis_2

def field_compatibility_condition : Prop := sequence_bound_condition 8 Lang_1.specialized_root_height_bound

def is_field_condition : Prop := sequence_bound_condition 8 fun G => Lang_1.uniform_exponent_degree_bounds G (faltings_coset_bound G)

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
