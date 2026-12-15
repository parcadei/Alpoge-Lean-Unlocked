import P.SolutionSetFiniteUnionOfCosets_M86985
import P.WittLiftSubtractionCompatibility_M59692
import P.ArithmeticGeometryCondition_M74193

namespace AbelianSetting_1

open Corollaries_1.LogCotangent_1

def valuation_estimate_reduction : Prop :=
  abelian_variety_affine_ratio_cover → abelian_coordinate_compatibility → projective_equation_criterion → JacobianSystem → Corollaries_1.LogCotangent_1.solution_set_finite_union_of_cosets →
    AbelianSetting_1.solution_set_finite_union_of_cosets

namespace SemiAbelianExtension

def valuation_estimate_reduction : Prop :=
  semiabelian_polynomial_functor_model → additive_lift_polynomial_presentation → exists_complete_projective_addition_laws → arithmetic_geometry_condition_2 → additive_model_transfer →
    Corollaries_1.LogCotangent_1.solution_set_finite_union_of_cosets → SemiAbelianExtension.solution_set_finite_union_of_cosets

def arithmetic_reduction_condition : Prop := SemiAbelianExtension.solution_set_finite_union_of_cosets → weierstrass_relation_1

end SemiAbelianExtension
end AbelianSetting_1
