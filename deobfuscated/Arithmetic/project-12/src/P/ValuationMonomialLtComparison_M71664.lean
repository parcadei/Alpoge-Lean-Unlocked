import P.LogHeightNatLe_M02276
import P.SeparatingFormFamily_M85440

namespace w_arith.PlaneOctic_1
open Corollaries_1

theorem valuation_monomial_lt_comparison : fueter_polya_assertion := CoprimeSumHypotheses.four_term_height_alternative

theorem collapse_dual_numbers : PolynomialEliminationData := fun _ _ _ N h7 h_loc_9582 c x p => CoprimeSumHypotheses.height_bound_of_place_count N h7 h_loc_9582 c x p

theorem low : wit_100 := fun k L _ _ _ _ _ h g => CoprimeSumHypotheses.valuation_geometry_estimate k L h g (distance_configuration_condition.DedekindValuations_1.curve_points_nonempty h)

theorem exists_quotient_derivation_det : BaseValGeom.is_local_equation_pair :=
  CoprimeSumHypotheses.exists_local_equation_pair (Curves_1.riemann_roch_dimension Curves_1.curve_absolute_value_compatibility Curves_1.curve_integrality_corollary (Curves_1.tower_pairing_reduction_holds Curves_1.curve_integrality_corollary)).1

theorem number_field_condition_holds_5 : number_field_condition_12 := by
  intro k L _ _ _ _ h
  obtain ⟨t, ht, -⟩ := h.1
  obtain ⟨B, -⟩ := Curves_1.curve_absolute_value_compatibility k L h t ht
  obtain ⟨-, h1, -, -, h2⟩ := Curves_1.tower_pairing_reduction_holds Curves_1.curve_integrality_corollary k L B
  let φ := (LinearMap.toSpanSingleton L _ (KaehlerDifferential.D k L B.t)).restrictScalars k
  have := FiniteDimensional.span_of_finite k (Set.finite_range B.s)
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span k (Set.range B.s)).map φ) fun ω hω => ?_
  obtain ⟨s, rfl⟩ := h2.2 ω
  exact ⟨s, h1 s hω, rfl⟩

end w_arith.PlaneOctic_1
