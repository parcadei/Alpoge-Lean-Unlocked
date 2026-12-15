import P.NormLeTwiceError_M72515
import P.TendstoOfFlatValuationTransfer_M13895
import P.AlgebraicOfLargerCoefficientRing_M96457
import P.ExistsBalancedAffineRescaling_M52909
import P.NoEntireCurveMono_M09770
import P.NumberFieldSpecialization_M06151
import P.ExistsIntegralPolynomialRelation_M32533
import P.RegularOnOfSubset_M50308
import P.ExistsSmoothProperIntegralModel_M20155
import P.RegularRingOfLocalization_M52868
import P.IntegralValuationStatement_M78236
import P.BombieriBoundConditionHolds_M41032
import P.InvMemLocalRing_M33793
import P.FieldAlgebraConditionHolds_M67662
import P.PrimeIdealValuationCondition_M21119
import P.PadicDepthDifference_M69403
import P.RegularOnOfSubset_M61857
import P.ModelLiftingPrinciples_M37723
import P.Cone_M39539
import P.TransportDerivationApply_M82384
import P.ExistsNormalizedGenericPoint_M51526
import P.ResidueCongrMul_M76159

namespace w_arith.ProjectiveHeights_1

open V.SchemeSetting_1 SearchHeights_1

theorem hom_congruence_of_trace_nondegenerate : IterateUpperBound := ack_multivariate_bound number_field_extension_condition_holds_3 (le_refl 16)

theorem projective_valuation_transfer : projective_valuation_iso_condition :=
  field_equiv_invariance_holds has_trdeg_over_rat_of_number_field bombieri_lang_condition_holds_1 bombieri_lang_conjecture_holds_2

theorem number_field_intermediate_property_3 : projective_valuation_of_general_type := valuation_extension_condition_204 field_valuation_principle
  (prime_valuation_of_algebra_conditions regularity_of_integral_ideals integral_valuation_statement bombieri_bound_condition_holds
    bombieri_lang_hypothesis_holds field_algebra_condition_holds prime_ideal_valuation_condition) projective_valuation_transfer

theorem arithmetic_growth_of_auxiliary_bounds (h : Birational_1 fun n => ack 9 (n + 1)) :
    (projective_valuation_matrix_condition ∧ dyadic_derivation_condition ∧ Hyperbolic_1 ∧ marked_label_condition) ∧ log_height_bound_of_nonvanishing fun g => ack 21 (g + 5) := by
  obtain ⟨field, point, image⟩ := field_bound_of_adapted_basis number_field_extension_condition_holds_3 (by norm_num : 9 ≤ 16) le_rfl
    (intermediate_field_valuation_theorem _ (fun _ => ack_pos _ _) h)
  exact ⟨⟨fun g M X hM hX gen => field g M X hM hX fun _ => number_field_intermediate_property_3 M X gen,
    fun g M hM F _ _ y hy => (point g M hM F y hy).imp_right fun ⟨X, a, b, c, d, e⟩ =>
      ⟨X, a, b, c, d, fun gen => e (number_field_intermediate_property_3 M X gen)⟩,
    number_field_specialization_2 projective_valuation_transfer (number_field_valuation_condition_holds_2 Hyperbolic_1.bombieri_lang_height_bound_holds projective_valuation_transfer)
      (polynomial_extension_bound_4 Hyperbolic_1.bombieri_lang_reduction_holds projective_valuation_transfer) _ point,
    image (valuation_support_bound bombieri_lang_height_bound_5 bombieri_lang_condition_holds_1) number_field_intermediate_property_3⟩, point⟩

theorem exists_marked_curve_family : ∃ (M g : ℕ) (X : HeightTransfer_1.EquivariantResidueModel M), 0 < X.n ∧ M ≤ g ∧ X.Pol_100 g ∧ IsGeneralType_1 ℚ X.K X.n :=
  exists_bounded_general_type_model (valuation_support_bound bombieri_lang_height_bound_5 bombieri_lang_condition_holds_1) field_polynomial_criterion
    valuation_ideal_criterion_2

end w_arith.ProjectiveHeights_1
