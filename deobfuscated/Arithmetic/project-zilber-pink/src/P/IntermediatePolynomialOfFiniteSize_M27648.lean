module
public import P.BoundedPolynomialSubspaceMono_M67376
public import P.PeriodDegreeBoundOfIntegral_M26762
public import P.LocalizedIndicatorWeightSubEq_M51492

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

theorem intermediate_polynomial_of_finite_size {g M : ℕ} {c : ℝ} (hL : finite_size_condition g c M) : derivation_rank_condition g M :=
  ⟨submodule_condition_of_finite_size hL, level_relation_of_finite_size hL, finite_level_condition_holds g M,
    period_polynomial_of_finite_size hL, linear_independent_complex_of_adjoin hL.localized_indicator_weight_sub_eq⟩

theorem intermediate_polynomial_of_complex_matrix (h : complex_matrix_condition) : eventual_level_conditions_at_multiples_of_four := by
  intro g
  obtain ⟨c, M₀, h_loc_3537⟩ := eventually_finite_size_of_matrix_condition h g
  exact ⟨M₀, fun M hM hle h4 => intermediate_polynomial_of_finite_size (h_loc_3537 M hle hM h4)⟩

end w_arith.AbelianHeights_1
