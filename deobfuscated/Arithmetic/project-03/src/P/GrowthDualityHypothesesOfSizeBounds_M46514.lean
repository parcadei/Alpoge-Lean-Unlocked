import P.EffectiveFormBombieriLangHeight_M86246
import P.GrowthDualityHypothesesOfSizeBounds_M58958
import P.StableLiftFamilySucc_M78429
import P.EffectiveFormBoundMono_M55636
import P.CoeffNatAbsSumAddLe_M55359
import P.AlgOfSizeMono_M83234
import P.EffectiveFormBoundMono_M68574
import P.AlgOfSizeMono_M85732
import P.EffectiveFormBoundMono_M92417
import P.EffectiveFormBoundMono_M99776
import P.EffectiveFormBoundMono_M86504
import P.BoundedOfCoeffReindex_M20268
import P.EvalTwoOptionEquivLeftEqAeval_M25757
import P.AlgOfSizeMono_M80889
import P.EffectiveFormBoundMono_M15695
import P.PrimePowerWindowBounds_M56796
import P.NatAbsCoeffLeOfUnitTorusBound_M57370
import P.AlgOfSizeMono_M92035
import P.EffectiveFormBoundMono_M20992
import P.EffectiveFormBoundMono_M12989
import P.AlgOfSizeMono_M31518
import P.ExistsHomogeneousDotProduct_M24602
import P.AlgOfSizeMono_M82603
import P.MultivariatePolynomialConditionHolds_M60818
import P.EffectiveFormBoundMono_M95936
import P.EffectiveFormBoundMono_M85991
import P.EffectiveFormBoundMono_M21509
import P.EffectiveFormBoundMono_M12087
import P.EffectiveFormBoundMono_M37666
import P.PeriodSeriesRelation_M63214
import P.EffectiveFormBoundMono_M58177
import P.BoundedRenameOfLe_M43481

namespace w_arith.NatBounds.BasicResults

open w_arith.V.EffectiveForm_1

theorem radial_contraction_of_theta_locus (G G' : ℕ → ℕ) (h : theta_locus_at 3 G G') : Pol_100.EquivariantRadialContraction G' :=
  integral_intermediate_field_condition_holds Pol_100.intermediate_field_integrality_criterion_1 Pol_100.integral_extension_property_3 Pol_100.height_bound_succ_pow_genus_succ Pol_100.polynomial_jet_space_of_integrality_conditions Pol_100.interfield_integrality Pol_100.interfield_integral_transfer
    Pol_100.intermediate_field_integrality_holds Pol_100.polynomial_size_integrality_bound Pol_100.interfield_integral_bound Pol_100.intermediate_field_integrality_condition_holds Pol_100.multivariate_polynomial_condition_holds_8 Pol_100.intermediate_field_integrality_holds_3 Pol_100.intermediate_field_integrality_reduction
    Pol_100.integral_extension_condition_holds_3 Pol_100.interfield_integral_criterion Pol_100.specialize_to_univariate_1 Pol_100.interfield_integral_comparison Pol_100.integral_size_bound_1 Pol_100.exists_monic_relation_with_degree_bounds_1
    Pol_100.integral_extension_law Pol_100.interfield_integral_extension G G' h

open w_arith.number_field_absolute_value_condition_33 in
theorem growth_duality_hypotheses_of_size_bounds : GrowthDualityHypotheses := number_field_absolute_value_condition_33.growth_duality_hypotheses_of_size_bounds radial_contraction_of_theta_locus Pol_100.integral_size_bound_1 AnalyticHypotheses.effective_form_bombieri_lang_height

open w_arith.scalar_extension_condition_1.EffectiveForm_1 in
theorem stable_lift_of_double_jump {G : ℕ → ℕ} (h : Num_100 G) : StableLiftFamily (jump_1 (jump_1 G)) weighted_valuation_extension_condition_1 := by
  have de := h.stable_lift_family_succ 0 fun _ k => polynomial_vanishing_of_elimination_and_factors multivariate_polynomial_result _ _ k
  have no := h.stable_lift_family_succ 0 fun _ k => polynomial_compatibility_holds _ _ k
  have gradient_eq_fderiv_sum := h.stable_lift_family_succ 0 fun _ k => polynomial_transfer_result _ _ k
  have tr := h.stable_lift_family_succ 1 fun _ k => polynomial_core_hypothesis _ _ k (de.at h 1) (no.at h 1)
  have st := h.stable_lift_family_succ 1 fun _ k => fixed_degree_polynomial_transfer_holds _ _ k (de.at h 1) (no.at h 1) (gradient_eq_fderiv_sum.at h 1)
  exact h.jump_1.stable_lift_of_theta_locus fun _ k =>
    polynomial_reduction_result_1 finite_field_principle _ _ k ((tr.next h).at h.jump_1 0) ((st.next h).at h.jump_1 0)

end w_arith.NatBounds.BasicResults
