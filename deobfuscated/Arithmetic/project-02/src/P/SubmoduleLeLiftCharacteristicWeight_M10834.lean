import P.PrimePowerEvaluation_M69035

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition Ari_102.Pri_101.PolynomialElimination_2 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform prime_measure_space_2)

theorem submodule_le_lift_characteristic_weight : prime_measure_condition_18 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E P s h_loc_10984 h_loc_21923 hp2 h_linIndep_45 hcont hunif h_loc_2816
  obtain ⟨d, c, exi_115⟩ := h_loc_21923 p W n ζ ξ κ l dep E s hp2 h_linIndep_45 hcont hunif
  obtain ⟨D, ⟨u, hu⟩, orbit_height⟩ := (exi_115.and (h_loc_10984 p (RelationTerm dep) (transform_germ_unique dep) W.M κ d.exists_iterate_stable_prime_subset P h_loc_2816 c)).exists
  obtain ⟨m, hm⟩ := orbit_height u
  refine ⟨d, D, m, fun y hy x hx T hT d' a ha => ?_⟩
  refine hm x (exists_field_extension_of_integral dep T) _ hT (fun b => ?_) d' a ha
  exact hu y hy x hx (exists_field_extension_of_integral dep T) b
