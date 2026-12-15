import P.Value_M77818
import P.ProjectiveImageCriterion_M00680

noncomputable section
namespace w_arith.witt_homogeneous_certificate
open NumberFieldPolynomials_2 AbcStatement_1 NumberField Height MvPolynomial Module V V.ValuationIntegralityCriterion

def ExplicitInequalities_1 : Prop := ∀ evaluation_at_injective_places 𝒟 e B C, uniform_place_evaluation_bound evaluation_at_injective_places 𝒟 e B C →
  evaluation_bound_condition evaluation_at_injective_places 𝒟 (finsum_over_fiber_eq_base_add_ite e) (lift e B) (lift e C) ∧
      effective_evaluation_condition evaluation_at_injective_places 𝒟 (finsum_over_fiber_eq_base_add_ite e) (lift e B) (lift e C)

end w_arith.witt_homogeneous_certificate
