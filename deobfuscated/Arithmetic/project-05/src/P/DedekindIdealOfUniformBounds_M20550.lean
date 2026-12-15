module
public import P.HomogeneousFamilyGrowthBound_M37195
public import P.PrimitiveRecursiveDegreeBound_M94129
public import P.IndexBlockHypothesis_M62425
public import P.BinaryMapMatrixReduction_M87487
public import P.DeterminantCongruence_M53808

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1

open w_arith.uniform_boundedness_of_preperiodic_points

def dedekind_ideal_of_uniform_bounds : Prop :=
  binary_map_bound_iff_of_matrix_expansion → binary_map_matrix_reduction → dedekind_specialization_condition → prime_ideal_condition_32 → number_field_global_bound → arithmetic_uniform_bound →
    polynomial_growth_dedekind_ideal_condition

def primitive_recursive_construction_1 : Prop := binary_map_bound_iff_of_matrix_expansion → binary_map_matrix_reduction → prime_ideal_bound_condition_1

def number_field_bound_of_power_basis_discriminant : Prop :=
  exists_generating_subset_card_le_finrank → bounded_primitive_element → dedekind_basis_condition_1 → power_basis_discriminant_bound → number_field_bound_function_condition primitive_recursive_degree_bound

def primitive_recursive_encoding : Prop := Primrec primitive_recursive_degree_bound

def primitive_recursive_predicate_condition : Prop := ∀ B : ℕ → ℕ → ℕ, Primrec₂ B → Primrec₂ (homogeneous_family_growth_bound B)

end w_arith.uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1
