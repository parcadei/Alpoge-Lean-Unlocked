import P.SumNatAbsCoeffAddLe_M03094
import P.Value_M00023
import P.PadicNormLeOne_M32548
import P.RatLogHeightLeOfMulEq_M63479
import P.ExceptionalGeneratorBound_M04058
import P.ExistsWeightedEnumeration_M88653
import P.MapEquivAddSmulAdd_M39411
import P.ConeConditionOfPrimeWindows_M37075
import P.MapAddSmulSub_M62708
import P.AevalRatCastEqIntCast_M55020
import P.LogHeightIntLeOfAbsLe_M61756
import P.PeriodSeriesRelation_M03345
import P.IterateGrowthLeDoubleExponential_M13981
import P.LargeDegreePowerBounds_M17857
import P.EllipticRelationDescent_M89823
import P.SumEqSingleOfEqNeutral_M17141
import P.AevalLinearForm_M28710
import P.TowerMonotone_M62399
import P.TowerMonotone_M51828
import P.TowerMonotone_M06132
import P.SquarefreeSpanOfNotDvdDiscr_M57222
import P.ValuationLeOneOfIsIntegral_M14501
import P.EffectiveFormBoundMono_M28820
import P.AevalDualNumbers_M06777
import P.SmallLinearCombinationIndices_M74668
import P.EffectiveFormBoundMono_M73501
import P.AevalCompAlgHom_M97179
import P.CoeffSumBinaryMonomials_M85780
import P.TangentFinrankEqTrdegOfAdjoinEqTop_M85506
import P.LevelLeOfParameterSubset_M57857
import P.ZeroSumPerturbationBound_M98781
import P.ArchimedeanPolynomialBound_M02770
import P.IntegralPolynomialNormBound_M93423
import P.FgAdjoinAndIsTranscendenceBasis_M89874
import P.BoundOfDisjointPrimeSupports_M07320
import P.PrimrecPow_M50609
import P.RationalPlaceNormSome_M49411
import P.IntegralIntermediateFieldCondition_M80599
import P.MinpolyCoeffLeExp_M62358
import P.FiniteSupportLogRationalPlaceNorm_M46433
import P.AbsoluteValueExtensionLaws_M90637
import P.PlaceNatCastEqPadicPow_M27356
import P.StalkResidueOfSubMemMaximalIdeal_M13302

namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
open w_arith w_arith.V w_arith.V.EffectiveForm_1

def towerConst_1 (g : ℕ) : ℕ := AbcStatement_1.tower_1 6 ((g + 2) ^ 27)

theorem primrec_tower_1 (h : ℕ) : Primrec (AbcStatement_1.tower_1 h) := by
  induction h with
  | zero => exact Primrec.id
  | succ h ih => exact four_term_bounds.primrec_pow.comp (Primrec.const 2) ih

theorem computable_tower_constant : Computable towerConst_1 :=
  ((primrec_tower_1 6).comp (four_term_bounds.primrec_pow.comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 27))).to_comp

theorem rational_matrix_bound_antitone : NumberFieldPolynomials_7.dedekind_domain_field_condition_2.s_integer_polynomial_condition := by
  rintro σ ι ι' _ _ f x V G G' hG ⟨S, o, o', h₀, h₁, h₂⟩
  refine ⟨S, o, o', h₀, hG.trans h₁, fun C hC => ⟨fun q hq => (h₂ C hC).1 q fun a => ?_,
    fun h => (h₂ C hC).2 fun a l => h a (f l)⟩⟩
  obtain ⟨c, hc, hl⟩ := hq a
  exact ⟨c, hc, fun l => hl (f l)⟩

open PolynomialNorms in
theorem bound_index (exists_bihomogeneous_coordinates : bombieri_lang_height_conjecture_1) : WittHomogeneityHypotheses :=
  ⟨exists_bihomogeneous_coordinates, LocalArithmetic_1.directional_derivative_nonneg_criterion.intermediate_field_iteration_condition_holds, LocalArithmetic_1.Moc_101.finite_places_above,
    NumberFieldIdeals_1.dedekind_prime_estimate, NumberFieldIdeals_1.number_field_prime_condition_51,
    CountingFieldsBounds_1.integral_intermediate_field_condition_5, CountingFieldsBounds_1.minpoly_coefficient_bound_holds,
    CountingFieldsBounds_1.number_field_subfield_condition_5 LocalArithmetic_1.directional_derivative_nonneg_criterion.intermediate_field_iteration_condition_holds LocalArithmetic_1.is_surjective_mod_prime.absolute_value_extension_laws
      CountingFieldsBounds_1.intermediate_extension_condition_2,
    ⟨bounded_sum_absolute_values_holds, global_absolute_value_bound_2, dual_number_eval_1, arithmetic_growth_condition_18, invariant_set_functional, absolute_value_equivalence_1,
      strict_coordinate_bound, archimedean_polynomial_bound, integral_polynomial_norm_bound, absolute_value_lift_1, absolute_value_lift_estimate, absolute_value_estimate_11,
      archimedean_bound_9, absolute_height_bound_2⟩,
    rational_matrix_bound_antitone⟩

theorem model_lifting_principles_1 : ModelLiftingPrinciples :=
  ⟨polynomial_elimination_step_holds, polynomial_coefficient_condition_holds_1, field_point_reduction, weighted_polynomial_height_1, explicit_polynomial_bound_holds, polynomial_specialization_11, polynomial_conversion_condition_holds,
    polynomial_support_condition_holds, nonarchimedean_bound_for_lifted_family, place_absolute_value_condition_1, field_tower_constant_bound_1, archimedean_estimate_2, nonarchimedean_estimate,
    place_bound_estimate, absolute_value_comparison_20, local_absolute_value_estimate_3, local_absolute_value_bound_9, number_field_absolute_value_estimate_2,
    absolute_value_criterion_2, absolute_value_implication_holds⟩

theorem abs_val_finset_of_dedekind_field (witt_transform_of_linear_independent : NumberFieldPolynomials_7.dedekind_domain_field_condition_2.arithmetic_polynomial_condition_107) : polynomial_transfer_valuation_bounds :=
  polynomial_specialization_11 polynomial_elimination_step_holds (explicit_polynomial_bound_holds polynomial_coefficient_condition_holds_1
    (field_point_reduction LocalArithmetic_1.directional_derivative_nonneg_criterion.intermediate_field_iteration_condition_holds) rational_matrix_bound_antitone weighted_polynomial_height_1 witt_transform_of_linear_independent)

theorem all_counts_of_field_condition (exists_bihomogeneous_coordinates : bombieri_lang_height_conjecture_1) (witt_transform_of_linear_independent : NumberFieldPolynomials_7.dedekind_domain_field_condition_2.arithmetic_polynomial_condition_107) :
    CountingFieldsBounds_1.AllCountsWith_1 towerConst_1 :=
  absolute_value_condition_of_field_bound (bound_index exists_bihomogeneous_coordinates) model_lifting_principles_1 witt_transform_of_linear_independent

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
