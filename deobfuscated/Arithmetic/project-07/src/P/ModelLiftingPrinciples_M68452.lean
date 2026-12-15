import P.AevalEqSmulOfMapEq_M93887
import P.EffectiveFormOfLift_M02982
import P.ContDiffClmApplyOfContDiff_M33586
import P.ValuationBaseChangeOfOrderOne_M24049
import P.MemOfIntegralFraction_M14382
import P.EvaluationAtInjectivePlaces_M64780
import P.BoundedResidueCoordinatesUnique_M36559
import P.CyclotomicSizeBound_M57219
import P.ValueMapOfDerivationCompatibility_M42832
import P.FgAdjoinAndIsTranscendenceBasis_M33646
import P.FgAdjoinAndIsTranscendenceBasis_M81227
import P.CoeffSumBinaryMonomials_M83540
import P.ExistsNormalizedGenericPoint_M51899
import P.EliminationBoundOfIterateBound_M15057
import P.PolynomialParameterBoundOfPowLe_M88029
import P.CombineIterateBounds_M35121
import P.CardExceptionalIntegralPointsLe_M83727
import P.ExistsUpperTriangularFactor_M33141
import P.FinitePolynomialSystemEstimate_M80788
import P.AevalCompAlgHom_M31091
import P.PolynomialDimensionCorollary_M57193
import P.PolynomialMatrixRingSpec_M12120
import P.FinitePolynomialMatrixSpec_M15780
import P.PolynomialHomOfConstantsAndVariables_M31164
import P.MonicRelationAtTranscendental_M41821
import P.BivariateEvaluationHolds_M87926
import P.BivariateDegreeEstimate_M72836
import P.KrullDimBinaryPolynomial_M15593
import P.TorusApproximationOfLinearMaps_M31155
import P.EvalTwoEqEvalEval_M33835
import P.RescaledConstantEstimate_M34392
import P.TendstoInnerCompletionZero_M51103
import P.CurveIntegralityCondition_M17617
import P.NumberFieldCondition_M41091
import P.DedekindNumberFieldCondition_M30591
import P.FinitePlaceOrderPow_M54229
import P.FinitePlaceOrderPow_M46884
import P.IntegerMatrixHeightBound_M40332
import P.BoundedDegreeIffValuationBound_M66760
import P.UnitDiscriminantOfBoundedRepresentatio_M84479
import P.AdaptedFamilyOfLift_M31307
import P.UniformDedekindEstimate_M11800
import P.PolynomialConditionOfLift_M48531
import P.ExpLePowMulExp_M14625
import P.ExistsBoundedLocalIdealExpansion_M36067

namespace w_arith.IntegerIntegral
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.quadratic_field_conjugate_height_bound Corollaries_1 Corollaries_1.Curves_1 Corollaries_1.DifferentialMatrixModel Corollaries_1.PolynomialAdjoin

def weight_factor : ℕ → ℕ := jump_1^[22] fun b => ack (4 * b + 21) (b + 5)

theorem weight_factor_eq_iterated_jump : weight_factor = jump_1^[7] (jump_1^[6] iterated_degree_bound_2) := by
  rw [weight_factor, iterated_degree_bound_2, ← Function.iterate_add_apply, ← Function.iterate_add_apply]

theorem computable_weight_factor : Computable weight_factor := by
  rw [weight_factor_eq_iterated_jump]
  exact IntegralityAndDegreeGrowthBounds.computable_parametric_iterate effective_form_bombieri_lang_height
    (IntegralityAndDegreeGrowthBounds.computable_parametric_iterate effective_form_bombieri_lang_height (computable_iterated_degree_bound effective_form_bombieri_lang_height) 6) 7

theorem model_lifting_principles_1 : ModelLiftingPrinciples :=
  ⟨integral_polynomial_criterion_11, effective_form_of_lift, absolute_value_bound_of_theta_locus, ideal_factorization, dedekind_extension_of_curve_condition, rational_or_cubic_laurent_presentation, bounded_representation_of_absolute_compatibility, valuation_field_criterion_4,
    fractional_ideal_estimate, lift_polynomial_bound, effective_lift_polynomial_bound, ideal_bound_of_bombieri_lang, uniform_dedekind_estimate, exceptional_place_estimate_of_degree_bound, eli_100, finset_bound_of_exceptional_place_estimate,
    exponent_pair_of_line_bound, exponent_pair_of_lift, lifted_bound_of_factorization, polynomial_bound_of_lift, dedekind_growth_of_lift⟩

theorem model_lifting_principles_2 : is_adapted_family.ModelLiftingPrinciples :=
  ⟨is_adapted_family.field_criterion_of_local_sections, is_adapted_family.unit_discriminant_of_bounded_representation, is_adapted_family.adapted_family_of_lift, is_adapted_family.uniform_dedekind_estimate, is_adapted_family.polynomial_condition_of_lift,
    is_adapted_family.monic_condition_of_exponent_pair, is_adapted_family.intermediate_field_bound_of_monic⟩

theorem le_iterate_jump {G : ℕ → ℕ} (h : Num_100 G) (i b : ℕ) : G b ≤ jump_1^[i] G b := by simpa using h.iterate_jump_le_add 0 i b

section
variable {G : ℕ → ℕ} (h : Num_100 G) (frames : degree_height_bound_condition G G)
include h frames

theorem stable_lift_degree_bound : StableLiftFamily (jump_1^[6] G) degree_bound_condition_1 := fun _ hG =>
  (degree_and_growth_conditions ⟨h, fun b => (h.iterate_jump_le_add 1 5 b).trans (hG b)⟩).2 frames

theorem stable_lift_growth : StableLiftFamily (jump_1^[6] G) nat_function_growth_condition_2 := fun _ hG =>
  ((IntegralityAndDegreeGrowthBounds.curve_integrality_condition _ _ ⟨h.prime_power_window_iterate_jump_1 1, fun b => by rw [← Function.iterate_add_apply]; exact hG b⟩).2
    ((degree_and_growth_conditions ⟨h, fun _ => le_rfl⟩).2 frames)).2

theorem stable_lift_dedekind_growth : StableLiftFamily (jump_1^[6] (jump_1^[6] G)) nat_sequence_growth_condition :=
  model_lifting_principles_1.stable_lift_of_fibre_and_high curve_absolute_value_compatibility IntegralIntegers.algebraic_and_valuation_conditions.2 number_field_condition_31
    (dedekind_number_field_condition_45 finite_place_property height_one_place_property) lift_bound (h.prime_power_window_iterate_jump_1 6) (stable_lift_degree_bound h frames) (stable_lift_growth h frames)

theorem stable_lift_iterate_jump_2 : StableLiftFamily (jump_1^[3] (jump_1^[2] (jump_1^[6] G))) is_adapted_family.intermediate_field_bound_condition_4 := by
  have g := h.prime_power_window_iterate_jump_1 6
  have fibre := stable_lift_degree_bound h frames
  have energy_gap_le_perturbed_norm_sq := stable_lift_growth h frames
  generalize jump_1^[6] G = H at g fibre energy_gap_le_perturbed_norm_sq
  have j₀ : theta_locus_at 1 H (jump_1^[1] H) := ⟨g, fun _ => le_rfl⟩
  have j₁ : theta_locus_at 1 (jump_1^[1] H) (jump_1^[2] H) := IntegralityAndDegreeGrowthBounds.lift_iterated_jump g 1 1 0
  have facts := lift_bound _ _ j₀.lift
  exact model_lifting_principles_2.stable_lift_count_estimate IntegralIntegers.algebraic_and_valuation_conditions.2 ideal_factorization
    (dedekind_extension_of_curve_condition curve_absolute_value_compatibility IntegralIntegers.algebraic_and_valuation_conditions.2) rational_or_cubic_laurent_presentation (bounded_representation_of_absolute_compatibility curve_absolute_value_compatibility)
    (dedekind_number_field_condition_45 finite_place_property height_one_place_property) (g.prime_power_window_iterate_jump_1 2) (absolute_value_bound_of_theta_locus _ _ j₁ facts (effective_form_of_lift _ _ j₀.lift))
    (finset_bound_of_exceptional_place_estimate eli_100 _ _ j₁.lift facts (exceptional_place_estimate_of_degree_bound number_field_condition_31 _ (fibre _ (le_iterate_jump g 1))))
    fun _ hG => energy_gap_le_perturbed_norm_sq _ fun b => (le_iterate_jump g 2 b).trans (hG b)

theorem dedekind_growth_iterate_jump : nat_sequence_growth_condition (jump_1^[7] (jump_1^[6] G)) := stable_lift_dedekind_growth h frames _ ((h.prime_power_window_iterate_jump_1 6).iterate_jump_le_add 6 1)

theorem intermediate_field_bound_iterate_jump : is_adapted_family.intermediate_field_bound_condition_4 (jump_1^[7] (jump_1^[6] G)) :=
  stable_lift_iterate_jump_2 h frames _ fun b => by
    rw [← Function.iterate_add_apply jump_1 3 2]
    exact (h.prime_power_window_iterate_jump_1 6).iterate_jump_le_add 5 2 b

theorem exists_growth_lift_to_jump {W : ℕ → ℕ} (fibre : linear_ideal_degree_growth_condition W) (hW : ∀ b, W b ≤ G b) :
    ∃ G', Lift G' (jump_1^[7] (jump_1^[6] G)) ∧ linear_ideal_degree_growth_condition G' ∧ nat_sequence_growth_condition G' :=
  ⟨jump_1^[6] (jump_1^[6] G), theta_locus_at.lift (i := 0) (IntegralityAndDegreeGrowthBounds.lift_iterated_jump (h.prime_power_window_iterate_jump_1 6) 6 1 0),
    Integral.growth_condition_mono_2 fibre fun b => (hW b).trans ((le_iterate_jump h 6 b).trans (le_iterate_jump (h.prime_power_window_iterate_jump_1 6) 6 b)),
    stable_lift_dedekind_growth h frames _ fun _ => le_rfl⟩
end

theorem computable_bound_le_iterated_degree (b : ℕ) : computable_growth b ≤ iterated_degree_bound_2 b := by
  have w := IntegralIntegers.theta_locus_at_one
  have v : ∀ b, VojtaEffective_1.vojtaConst_1 b ≤ ack 12 (b + 5) := fun b => by rw [VojtaEffective_1.vojtaConst_1]; exact vojta_bound_le_ack b
  have d : Num_100 fun b => ack (4 * b + 21) (b + 5) := ⟨fun _ _ h => ack_le_ack (by omega) (by omega), fun b =>
    ((prime_power_window_vojta_const.2 b).trans (v b)).trans (ack_le_ack (by omega) le_rfl)⟩
  refine ((le_iterate_jump w.1 1 b).trans (w.2 b)).trans ?_
  rw [IntegralIntegers.genus_integral_bound, iterated_degree_bound_2]
  exact le_trans (ack_le_ack (by omega) le_rfl) (le_iterate_jump d 9 b)

theorem stable_lift_of_fibre_and_high : nat_sequence_growth_condition weight_factor := by
  rw [weight_factor_eq_iterated_jump]
  exact dedekind_growth_iterate_jump IntegralIntegers.prime_power_window_iterated_degree BasicFacts.effective_iterated_degree_bound.1

theorem stable_lift_count_estimate : is_adapted_family.intermediate_field_bound_condition_4 weight_factor := by
  rw [weight_factor_eq_iterated_jump]
  exact intermediate_field_bound_iterate_jump IntegralIntegers.prime_power_window_iterated_degree BasicFacts.effective_iterated_degree_bound.1

open PolynomialMeasure_10.FixedPairDecomposition in
theorem weight_factor_condition : polynomial_degree_growth_1 weight_factor :=
  polynomial_dimension_corollary _ stable_lift_of_fibre_and_high polynomial_matrix_ring_spec finite_polynomial_matrix_spec polynomial_matrix_estimate_1 matrix_polynomial_spec bivariate_evaluation_holds
    bivariate_degree_estimate plane_curve_dimension_bound_1 polynomial_solutions_are_constant polynomial_krull_dimension_estimate

theorem stable_lift_resolution_of_section_frames : ∃ G, Lift G weight_factor ∧ linear_ideal_degree_growth_condition G ∧ nat_sequence_growth_condition G := by
  rw [weight_factor_eq_iterated_jump]
  exact exists_growth_lift_to_jump IntegralIntegers.prime_power_window_iterated_degree BasicFacts.effective_iterated_degree_bound.1 computable_growth_spec computable_bound_le_iterated_degree

theorem weight_factor_subspace_bound : PolynomialMeasure_10.subspace_bound_condition.integer_triple_cardinality_bound weight_factor :=
  have ⟨G, lift, fibre, has_100⟩ := stable_lift_resolution_of_section_frames
  PolynomialMeasure_10.ResidueIdeals.subspace_bound_of_lift G _ lift fibre has_100

end w_arith.IntegerIntegral
