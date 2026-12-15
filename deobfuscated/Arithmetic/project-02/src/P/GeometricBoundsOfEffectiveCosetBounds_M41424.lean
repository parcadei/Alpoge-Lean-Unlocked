import P.GeometricDegreeBound_M56823
import P.FieldExtensionGrowthCondition_M26613
import P.NumberFieldValuationHypothesis_M82260
import P.GeneratingPointFieldExtensionCondition_M99338
import P.ArithmeticGeometryCondition_M74193

namespace AbelianSetting_1

open Corollaries_1.LogCotangent_1

def jacobian_finiteness_reduction : Prop := abelian_coordinate_compatibility → projective_equation_criterion → JacobianSystem → analytic_derivative_bound → effective_coset_bound →
  ∀ α, field_extension_growth_condition_1 α → geometric_degree_bound_1 α

namespace SemiAbelianExtension

def geometric_bounds_of_effective_coset_bounds : Prop := abelian_variety_affine_ratio_cover → abelian_coordinate_compatibility → JacobianSystem → analytic_derivative_bound → number_field_valuation_hypothesis_2 → exists_projective_addition_model →
  effective_coset_bound → ∀ α β, extension_degree_and_log_height_bounds α β → geometric_degree_height_bound α β

end SemiAbelianExtension
end AbelianSetting_1
