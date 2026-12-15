module
public import P.DimensionDegreeBound_M10191
public import P.IntermediateFieldCondition_M54019

@[expose] public section

namespace Corollaries_1.LogCotangent_1

def transformed_parameter_compatibility : Prop := intermediate_field_condition_108 → ∀ A B, effective_faltings_coset_bound_1 A B →
  polynomial_growth_bounds_1 (fun g => 3 * A (dimension_degree_bound g)) fun g d => B (dimension_degree_bound g) d + A (dimension_degree_bound g) * dimension_degree_bound g * d

def compatibility_condition_2 : Prop := ∀ A B, polynomial_growth_bounds_1 A B →
  polynomial_height_growth (fun g => A (dimension_degree_bound g) * dimension_degree_bound g ^ 4)
    fun g d => B (dimension_degree_bound g) d + A (dimension_degree_bound g) * dimension_degree_bound g ^ 5 * d

end Corollaries_1.LogCotangent_1
