import P.ValuationReductionInTower_M19851
import P.TwiceSuccLeGrowthBound_M00149
import P.NumberFieldBoundMono_M56682
import P.DegreeLogEstimate_M07920
import P.PrimrecSquare_M39238
import P.PrimrecSumRange_M18260
import P.ComputableSumRange_M45752

namespace w_arith.uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1

open w_arith.uniform_boundedness_of_preperiodic_points

theorem number_field_computability_estimate : polynomial_growth_dedekind_ideal_condition :=
  primitive_recursive_condition_1 finite_field_estimate exists_filtered_binary_map_expansion field_criterion_4 prime_ideal_criterion_3 intermediate_integer_criterion number_field_subfield_estimate

theorem number_field_primitive_recursive_bound : prime_ideal_bound_condition_1 := field_construction_primrec finite_field_estimate exists_filtered_binary_map_expansion

theorem effective_intermediate_field_bound_1 : number_field_bound_function_condition primitive_recursive_degree_bound :=
  primitive_recursive_bound_5 dedekind_extension_bound_holds exists_bounded_primitive_element_2 integer_ring_field_property_1 power_basis_discriminant_estimate

theorem primrec_auxiliary_function : Primrec primitive_recursive_degree_bound := encoding_primrec

theorem primrec_polynomial_growth_bound {B : ℕ → ℕ → ℕ} (hB : Primrec₂ B) : Primrec₂ (homogeneous_family_growth_bound B) :=
  finset_predicate_primrec B hB

theorem computable_polynomial_growth_bound {B : ℕ → ℕ → ℕ} (hB : Computable₂ B) : Computable₂ (homogeneous_family_growth_bound B) :=
  finset_partial_recursive B hB

end w_arith.uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1
