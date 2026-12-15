import P.PrimePowerEvaluation_M69035

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition Ari_102.Pri_101.PolynomialElimination_2 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform prime_measure_space_2)

theorem prime_measure_condition_of_prime_density : witt_length_comparison_of_prime_density := by
  intro h_le_2503 hMod h_loc_19247 h_loc_20798 h_arg_1680 h_arg_12265 h_loc_6009 polynomial_product_bound_holds ι _ _ dep p _ _ W n ζ ξ κ l E P ok h_loc_11894 s hp h_linIndep_45 hcont
    hunif
  obtain ⟨d, D, m, hm⟩ := h_arg_12265 dep p W n ζ ξ κ l E P s hMod h_loc_20798 hp h_linIndep_45 hcont hunif ok
  obtain ⟨h, χ, h_le_5128, trace_bound_of_entry_bounds⟩ := h_arg_1680 dep p W.M κ d.exists_iterate_stable_prime_subset P D m h_le_2503 ok h_loc_11894
  refine ⟨d, D, m, h, fun y hy T hT => ⟨fun a => ?_, ?_⟩⟩
  · exact h_loc_6009 dep p W n ζ ξ κ l E d P h_loc_19247 hcont ok _ T a hT
  · obtain ⟨x, hx⟩ := polynomial_product_bound_holds dep p D y
    exact ⟨x, χ y, h_le_5128 y, trace_bound_of_entry_bounds x y hx, fun d' a ha => hm y hy x hx T hT d' a ha⟩

end w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
