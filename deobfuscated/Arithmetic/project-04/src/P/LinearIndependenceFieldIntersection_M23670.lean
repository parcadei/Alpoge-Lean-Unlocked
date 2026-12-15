import P.ScaleDominates_M61470
import P.LieWordBoundOfInjectiveSumElim_M37258
import P.AlgebraicIndependentOfAdjoinEqTop_M19842
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.FiniteCoordinates_1.C
open UniformBounds_1 MvPowerSeries

theorem linear_independence_field_intersection (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exists_unique_power_series_lift : UniformBounds_1.intermediate_field_ideal_condition_2) (exists_computable_phase_bound : UniformBounds_1.subfield_ideal_condition) : UniformPoints_1.C.period_growth_of_subspace_bound := by
  intro k K _ _ _ _ hg n t D τ U T fg b cp E q hq i p
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k E
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (hs.cardinalMk_eq_trdeg.trans hq)
  have hz := hs.comp_equiv e.symm
  have even_coordinate_form := valuation_extension_tower (K := K) T.fg hz
  obtain ⟨D', f, -⟩ := (exists_homogeneous_of_bounded_polynomial k E even_coordinate_form (Fin q) _ hz).1
  obtain ⟨τ', T'⟩ := (exists_unique_power_series_lift.1 k E even_coordinate_form (Fin q) _ D' f).1
  refine lie_102 τ' T'.const (fg.pow i) (fun m u c => (exists_unique_power_series_lift.2 k E K T.fg hg q _ D' τ' U T' fg m u c).1) ?_
  rintro _ ⟨m, u, c, hu, rfl⟩ s0
  have sum_range_double_even_odd : (valuation_bound_of_derivation_stability τ' u c).order = (valuation_bound_of_derivation_stability τ u fun i => algebraMap E K (c i)).order := ENat.eq_of_forall_natCast_le_iff fun N => (SubmoduleFiltration.order_ge_iff_vanishing_condition exists_computable_phase_bound T T' u c).trans (SubmoduleFiltration.order_ge_iff_vanishing_condition exists_computable_phase_bound T T u _).symm
  exact sum_range_double_even_odd ▸ cp i p _ ⟨m, u, _, hu, rfl⟩ fun h => s0 (order_eq_top_iff.1 (sum_range_double_even_odd.trans (order_eq_top_iff.2 h)))
end UniformPoints_1.FiniteCoordinates_1.C
