import P.PrimePowerConditionOfResidueConditions_M39488
import P.ExistsQuarticDuplicationMatrix_M64616

open scoped NNReal BigOperators
namespace w_arith.E.ResidueIndices.InseparableResidueComparison.NonnegativeRealBounds_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E w_arith.E.SubmoduleLimitModel w_arith.E.ResidueIndices

theorem reduction_hypothesis_holds_2 : initial_reduction_hypothesis := by
  intro _hV h_arg_3791 h_arg_5585 hF
  obtain ⟨-, -, -, -, filtered_interpolant, -, h_loc_4793, -, h_arg_11794⟩ := hF
  intro A σ _ _ Z α γ y ρ k H N π' F d n S b C J t a e p m s hN hB hn hαγ hL hy hR ha hI hk hH hρ
      hD hs polynomial_criterion_of_level_bounds
  obtain ⟨matrix_comparison_of_local_data, prime_condition_of_integral_matrix⟩ := hk
  have exc_101 : (0 : ℝ) ≤ t := by
    have h1 := hB.two_le_order.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  exact FiniteEnumeration_19.exists_quartic_duplication_matrix F S b C J t t a e p m s hN hB exc_101 le_rfl ha matrix_comparison_of_local_data prime_condition_of_integral_matrix hH hρ hD polynomial_criterion_of_level_bounds
    (h_arg_11794 n S.κ _ _ S.parameter_nonneg_4 hI).2
    (filtered_interpolant F S s hy hs).2.2.2
    (fun T hT hp => (h_loc_4793 F S s a e p m T hn hαγ hL hy hR hI matrix_comparison_of_local_data hp hs hT).1)

end w_arith.E.ResidueIndices.InseparableResidueComparison.NonnegativeRealBounds_1
