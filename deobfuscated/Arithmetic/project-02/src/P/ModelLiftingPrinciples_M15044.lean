import P.ValuationGrowthOfAuxiliaryBounds_M25194
import P.ExistsAlgOfSizeOfBasis_M16693
import P.CoeffLeDegreeOfNonneg_M92092
import P.PowMulInvPowAdd_M73233
import P.ModularIndependenceCondition_M85917
import P.MemOfIntegralFraction_M76870
import P.LePowOfLeSq_M95899
import P.TendstoOfFlatValuationTransfer_M30608
import P.SharpSzpiroOfTransfer_M29202
import P.IteratedDerivationProductFormula_M30267
import P.ExistsClearedNumerator_M67177
import P.DerivationMvPolynomialAeval_M54200
import P.AlgOfSizeCoord_M08486
import P.AlgOfSizeCoord_M84548
import P.MemOfIntegralFraction_M82876
import P.DerivationAevalOption_M94691
import P.JacobianEqLogDerivFirst_M90624
import P.PlaceValZero_M44814
import P.ValuationBoundOfCurveExpansion_M24198
import P.PointComplexityBoundAntitone_M32862
import P.PlaceValZero_M11512
import P.AevalScaledAlgebraMapOfHomogeneous_M46102
import P.ArithmeticValuationConditionHolds_M19291
import P.ScaleErrorLeFourthPow_M21377
import P.NormalizedGapBasisBound_M43911
import P.PrimeParameterGrowthBound_M42576
import P.LogarithmicValuationBound_M93061
import P.ProjectiveHeightErrorBound_M78901
import P.EffectiveFormBoundedMono_M47828

namespace w_arith.polynomial_submodule_integrality_condition
open w_arith.V w_arith.V.EffectiveForm_1

theorem model_lifting_principles_1 : ModelLiftingPrinciples :=
  ⟨common_modulus_approximation, exists_simple_residue_equation_1, integral_denominator_exists, modular_independence_condition_1, restricted_valuation_of_arithmetic_atlas,
    integrality_of_nonzero_coordinate, integral_valuation_condition_holds_3, sharp_szpiro_of_transfer, has_adic_valuation_holds, valuation_integrality_condition_holds_1,
    polynomial_expansion_condition_holds, integral_matrix_condition_holds_4, polynomial_height_condition_holds, integral_derivation_condition_holds, ring_condition_holds_1,
    valuation_bound_lift_holds, valuation_normalization_holds_1, valuation_integrality, integral_submodule_lift, place_number_field_valuation_condition,
    logarithmic_valuation_property, arithmetic_valuation_condition_holds_2, logarithmic_height_valuation_condition, number_field_valuation_condition_holds_18, integral_submodule_number_field_valuation,
    logarithmic_valuation_bound, local_valuation_estimate⟩

theorem uniform_bound_of_galois_measure : ExplicitInequalities_1 := explicit_inequalities_and_arithmetic_geometry model_lifting_principles_1

theorem height_comparison_principle_for_ackermann : height_comparison_principle fun g => ack 17 (g + 5) := by
  intro g P T m k N f p q hf hd hp hq F _ _ y hy
  refine (uniform_bound_of_galois_measure.1.2.1 g P T m k N f p q hf hd hp hq F y hy).imp
    (NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.exceptional_mono_1 (field_computation_bound_le_iterate_ack g)) fun h => h.trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (field_computation_bound_le_iterate_ack _))
    (add_nonneg zero_le_one (NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.log_abs_number_field_discr_nonneg_1 F))

theorem bombieri_lang_height_bound_ackermann : bombieri_lang_height_condition_5 fun g => ack 17 (g + 5) := by
  intro g P T m f hf hd hi F _ _ y hy
  refine (uniform_bound_of_galois_measure.1.2.2.1 g P T m f hf hd hi F y hy).imp
    (NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.exceptional_mono_1 (field_computation_bound_le_iterate_ack g)) fun h => h.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (field_computation_bound_le_iterate_ack _)) (NumberFieldProjectiveHeights.ArithmeticPolynomials_1.pair_height_nonneg P y)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (field_computation_bound_le_iterate_ack _))
      (add_nonneg zero_le_one (NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.log_abs_number_field_discr_nonneg_1 F))

theorem bombieri_lang_growth_ackermann : SchemeSetting_1.bombieri_lang_growth fun g => ack 17 (g + 5) := by
  intro g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_loc_15676 F _ _ _ x hx hxb
  refine (uniform_bound_of_galois_measure.1.2.2.2 g k θ V b hb n m T f hθ hg ht hw hf h_loc_15676 F x hx hxb).imp
    (NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.exceptional_mono_1 (field_computation_bound_le_iterate_ack g)) fun h => h.trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (field_computation_bound_le_iterate_ack _))
    (add_nonneg zero_le_one (NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.log_abs_number_field_discr_nonneg_1 F))

theorem scheme_bombieri_lang_conjecture : SchemeSetting_1.bombieri_lang_conjecture_6 := SchemeSetting_1.bombieri_lang_conjecture_7 _ bombieri_lang_growth_ackermann

end w_arith.polynomial_submodule_integrality_condition
