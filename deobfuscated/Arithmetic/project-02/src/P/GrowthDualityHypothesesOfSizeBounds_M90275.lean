import P.Core_M11465
import P.Core_M99874
import P.Core_M51600
import P.GrowthDualityHypotheses_M71104

namespace w_arith.ValuedFieldExtensions_5.Loc

open IntermediateFieldIndependence_2

theorem growth_duality_hypotheses_of_size_bounds (k : NormalLevelSubgroup) (l : DiscriminantErrorHypotheses) (v : Val.EquivariantRadialContraction) : GrowthDualityHypotheses :=
  have G : Ground_1 := ⟨k.has_100, k.valuation_group_data, k.pow_dvd_of_mem_sup_span⟩
  have K := k.loc
  have W := k.form
  have m768693 := FiniteValuationWeights.nonnegative_valuation_bound G K (FiniteValuationWeights.valuation_restriction_condition_holds_6 G K W)
  have st := FiniteValuationWeights.finitely_supported_valuation_bound_2 G K
  have ta := FiniteValuationWeights.valuation_sum_estimate G K W
  ⟨k, K, Local_1.valuation_polynomial_submodule_bound G K.gaussSum K.local_finite_submodule_condition K.coord K.factor, SubmoduleSystem.valuation_extension_property_holds_1, m768693,
    FiniteValuationWeights.valued_extension_of_relative_valuation G K (FiniteValuationWeights.chart_fiber k.has_100) m768693, FiniteValuationWeights.finite_field_valuation_bound, FiniteValuationWeights.finite_valuation_extension,
    FiniteValuationWeights.global_place_condition_holds G K m768693 (FiniteValuationWeights.valuation_finset_comparison G K (FiniteValuationWeights.finitely_supported_valuation_bound G K)),
    FiniteValuationWeights.relative_valuation_estimate_of_local_condition G K (FiniteValuationWeights.finite_valuation_family_bound G K m768693), FiniteValuationWeights.place_extension_condition_holds_1 G K,
    FiniteValuationWeights.linear_independence_mod_prime G K (FiniteValuationWeights.valuation_finset_bound G K ta (FiniteValuationWeights.valuation_subfield_bound_1 G K W st (FiniteValuationWeights.real_valuation_comparison G K ta)))
      (FiniteValuationWeights.place_incidence_bound K.skel) (FiniteValuationWeights.valuation_extension_property_11 G K st (FiniteValuationWeights.finite_valuation_product_bound G K)),
    l.rings, l.one, l.deg, l.mul, l.discriminant_error_control, l.monodromy_comparison_of_scale_bounds, v⟩

end w_arith.ValuedFieldExtensions_5.Loc
