import P.HomogeneousChartData_M94907
import P.SubextensionBoundLift_M32514
import P.FieldExtensionGrowthCondition_M26613
import P.GeneratingPointFieldExtensionCondition_M99338

namespace AbelianSetting_1

open Corollaries_1.LogCotangent_1 w_arith.V.EffectiveForm_1

def is_regular : Prop := abelian_coordinate_compatibility → JacobianSystem → analytic_derivative_bound →
  ∀ G G', theta_locus_at 1 G G' → normalized_addition_law_lift G → field_extension_growth_condition_1 G → coordinate_growth_condition G'

def frame_bound_condition : Prop := abelian_coordinate_compatibility → JacobianSystem → analytic_derivative_bound →
  ∀ G G', theta_locus_at 1 G G' → normalized_addition_law_lift G → finite_place_height_discriminant_bound G (faltings_coset_bound G) → extension_growth_condition_1 G'

def basic_condition_1 : Prop := abelian_coordinate_compatibility → JacobianSystem → analytic_derivative_bound → coset_count_condition →
  uniform_polynomial_bounds_2 → ∀ G G', theta_locus_at 1 G G' → normalized_addition_law_lift G → polynomial_degree_bounds G (faltings_coset_bound G) → field_degree_growth_condition_1 G'

def base_condition_14 : Prop := abelian_coordinate_compatibility → projective_equation_criterion → JacobianSystem → analytic_derivative_bound → coset_count_condition →
  uniform_polynomial_bounds_2 → ∀ G G', theta_locus_at 1 G G' → normalized_addition_law_lift G → polynomial_height_bounds G (faltings_coset_bound G) → generator_growth_condition G'

def is_admissible : Prop := effective_faltings_condition_3 → intermediate_field_size_hypothesis

end AbelianSetting_1
