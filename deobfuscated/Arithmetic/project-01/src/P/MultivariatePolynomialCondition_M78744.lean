import P.ValuationAevalLePowTotalDegree_M59221
import P.TotalDegreeAevalLeOfWeightedHomogeneou_M84824

namespace w_arith.Hyperbolic_1

theorem multivariate_polynomial_condition_9 : weighted_frame_bombieri_lang_condition := by
  intro k K _ _ _ n j ξ w hξ
  constructor
  · exact BoundedPolynomialTower.exists_monic_irreducible_section ξ w hξ
  · rintro ⟨Q, hQ, -, hw, hb⟩
    exact BoundedPolynomialTower.dominates_cons_one_pow ξ w Q hQ hw hb

end w_arith.Hyperbolic_1
