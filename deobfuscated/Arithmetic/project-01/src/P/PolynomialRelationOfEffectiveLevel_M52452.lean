import P.InseparableResidueComparison_M45289
import P.HermitianPairingEqTwiceNormSq_M75055

set_option autoImplicit false
namespace ProjectiveVarieties_1.E
open estimate_le_of_index_le.MultivariatePolynomialConstructions constraint_indicator_product

theorem polynomial_relation_of_effective_level : EffectiveLevelHypotheses → mv_polynomial_relation_hypothesis := fun o =>
  ⟨fun _ _ _ _ t => ⟨fun _ h => rational_box_approximation_singleton o.toNormalLevelSubgroup t h, fun _ _ _ int_109 h hb =>
      ⟨exists_bounded_coeffs_of_mem_span o.toNormalLevelSubgroup t int_109 h, ana_103 o.toNormalLevelSubgroup (definable_total_degree_le o.toNormalLevelSubgroup t h hb) (exists_bounded_coeffs_of_mem_span o.toNormalLevelSubgroup t int_109 h), hom o.toNormalLevelSubgroup t h hb, homogeneous_pullback_vanishing o.toNormalLevelSubgroup t h⟩⟩,
    fun _ _ _ _ t _ _ hN hH _ _ _ int_109 hb hf => exists_bounded_polynomial_coefficients o.toNormalLevelSubgroup (analytic_relation_fraction o.toNormalLevelSubgroup hN) t hb hH int_109 hf,
    fun _ _ _ _ t _ _ _ hN hb h => definable_of_reindexed_polynomials o.toNormalLevelSubgroup (analytic_relation_fraction o.toNormalLevelSubgroup hN) t hb h⟩

end ProjectiveVarieties_1.E
