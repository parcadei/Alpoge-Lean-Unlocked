import P.EffectiveFaltingsBound_M84867
import P.DifferentialExpression_M29544
import P.ArithmeticGeometryCondition_M56513

namespace AbelianSetting_1

open Corollaries_1.LogCotangent_1 w_arith.V.EffectiveForm_1

def is_compatible : Prop := abelian_coordinate_compatibility → JacobianSystem → ∀ G G', theta_locus_at 1 G G' → number_field_extension_condition_2 G →
  number_field_extension_condition_22 G → effective_faltings_bound_1 G' (faltings_coset_bound G')

def growth_filtration_condition : Prop := abelian_coordinate_compatibility → projective_equation_criterion → JacobianSystem → effective_faltings_condition_3

end AbelianSetting_1
