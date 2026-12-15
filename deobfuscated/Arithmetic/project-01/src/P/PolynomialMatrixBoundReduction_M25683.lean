module
public import P.PolynomialIndexBound_M78378
public import P.ComplementaryMinorMatrixIdentity_M86339
public import P.ThetaPeriodShift_M55672
public import P.ThetaPhaseTransformation_M05238
public import P.EvalSmulOfHomogeneousTernary_M96922
public import P.DifferentiableAtThetaValue_M63567
public import P.SiegelTransformOne_M27185
public import P.ContinuousPolynomialEval_M80478
public import P.MultivariateCoordinateCondition_M84937
public import P.PolynomialCoordinateCondition_M45637
public import P.CommonLevelPos_M93092
public import P.ContinuousPolynomialCoordinates_M63425
public import P.FrobeniusSubstitutionBound_M67807
public import P.PairedLocusSubsetZeroLocus_M80941
public import P.DeformationZero_M70212
public import P.ContinuousPolynomialCoordinateCriterio_M38217
public import P.MatrixFilterCoordinateCondition_M40859
public import P.RealCoordinateContinuity_M94641
public import P.RealCoordinatePolynomialCriterion_M45239
public import P.SmallRangeSpecialization_M48812
public import P.ExistsBoundedIntegerLift_M73924
public import P.NaturalBoundOfPolynomialCoordinates_M77976
public import P.ProductCoordinateBound_M66674

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.RealPolynomialCoordinates

open w_arith.AbelianHeights_1

theorem polynomial_matrix_bound_reduction
    (hBD : polynomial_relation_condition_28) (h_arg_4149 : exists_double_period_translation_1) (h_arg_6093 : multivariate_polynomial_condition_2)
    (h_le_3177 : uniformization_differentiability_condition) (h_arg_14186 : smooth_extension_condition)
    {k : ℕ → ℕ} (hk : degree_growth_condition_4 k) {m : ℕ → ℕ → ℕ → ℕ}
    (hm : polynomial_bound_condition_6 m) {AffineLieMorphism : ℕ → ℕ}
    (h_finite_79 : ∀ g, 0 < AffineLieMorphism g ∧ ∀ M : ℕ, 0 < M → AffineLieMorphism g ∣ M → continuous_level_condition g M)
    {c : ℕ → ℝ} (hc : continuous_polynomial_bound_1 c) {B B' : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → exists_nonzero_period_frame_value g (c g) M)
    (hB' : ∀ g M : ℕ, B' g ≤ M → rank_polynomial_exponential_decay g (c g) M) {endomorphism_condition : ℕ → ℕ}
    (polynomial_height_condition_holds_8 : ∀ g, 0 < endomorphism_condition g ∧ uniform_coordinate_condition_1 g 2 (endomorphism_condition g)) {parity_subring : ℕ → ℕ}
    (hKs : ∀ g, 0 < parity_subring g ∧ coordinate_bound_condition g (parity_subring g)) {Moc_103 : ℕ → ℕ}
    (h_loc_6854 : ∀ g, 0 < Moc_103 g ∧ ∀ M : ℕ, 0 < M → Moc_103 g ∣ M → genus_measure_bound g M)
    {h_le_3440 : ℕ → ℕ} {D : ℕ → ℕ → ℕ} (h_loc_4113 : uniform_length_degree_bounds h_le_3440 D) :
    scale_growth_condition_1 (composite_parameter_bound k m AffineLieMorphism B B' endomorphism_condition parity_subring Moc_103 h_le_3440) D :=
  natural_bound_of_polynomial_coordinates polynomial_index_bound
    differential_index_bound matrix_index_bound
    real_polynomial_coordinate_bound_1 polynomial_coordinate_criterion_2
    differentiable_polynomial_coordinates real_polynomial_coordinate_condition real_polynomial_coordinate_criterion
    multivariate_coordinate_condition polynomial_coordinate_condition_16 polynomial_coordinate_index_bound
    continuous_polynomial_coordinates_2 polynomial_continuity_criterion_2 continuous_coordinate_condition_1
    differentiable_coordinate_condition_1 continuous_polynomial_coordinate_criterion
    matrix_filter_coordinate_condition real_coordinate_continuity
    real_coordinate_polynomial_criterion real_coordinate_differential_criterion
    real_coordinate_polynomial_condition
    hBD h_arg_4149 h_arg_6093 h_le_3177 h_arg_14186 hk hm h_finite_79 hc hB hB' polynomial_height_condition_holds_8 hKs h_loc_6854 h_loc_4113

theorem polynomial_bounds_of_matrix_estimates {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hθ : uniform_polynomial_bounds_1 M₁ C₁)
    (hBD : polynomial_relation_condition_28) (h_arg_4149 : exists_double_period_translation_1) (h_arg_6093 : multivariate_polynomial_condition_2)
    (h_le_3177 : uniformization_differentiability_condition) (h_arg_14186 : smooth_extension_condition)
    {k : ℕ → ℕ} (hk : degree_growth_condition_4 k) {m : ℕ → ℕ → ℕ → ℕ}
    (hm : polynomial_bound_condition_6 m) {AffineLieMorphism : ℕ → ℕ}
    (h_finite_79 : ∀ g, 0 < AffineLieMorphism g ∧ ∀ M : ℕ, 0 < M → AffineLieMorphism g ∣ M → continuous_level_condition g M)
    {c : ℕ → ℝ} (hc : continuous_polynomial_bound_1 c) {B B' : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → exists_nonzero_period_frame_value g (c g) M)
    (hB' : ∀ g M : ℕ, B' g ≤ M → rank_polynomial_exponential_decay g (c g) M) {endomorphism_condition : ℕ → ℕ}
    (polynomial_height_condition_holds_8 : ∀ g, 0 < endomorphism_condition g ∧ uniform_coordinate_condition_1 g 2 (endomorphism_condition g)) {parity_subring : ℕ → ℕ}
    (hKs : ∀ g, 0 < parity_subring g ∧ coordinate_bound_condition g (parity_subring g)) {Moc_103 : ℕ → ℕ}
    (h_loc_6854 : ∀ g, 0 < Moc_103 g ∧ ∀ M : ℕ, 0 < M → Moc_103 g ∣ M → genus_measure_bound g M)
    {h_le_3440 : ℕ → ℕ} {IsRelativeDerivation_1 : ℕ → ℕ → ℕ} (h_loc_4113 : uniform_length_degree_bounds h_le_3440 IsRelativeDerivation_1)
    {L₂ R : ℕ → ℕ} {δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hT : real_growth_condition L₂ δ b)
    (hR : ∀ g, 0 < R g) (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → uniform_degree_condition_1 g M hM)
    {HasBoundedRelationComplexity : ℕ → ℕ → ℕ → ℕ} (hD : bounded_extension_unramified_away_from_factorial HasBoundedRelationComplexity) (hb : period_point_number_field_extension_condition)
    (hgen : intermediate_field_condition_98) (h_loc_4235 : period_point_open_set_condition) :
    uniform_log_discriminant_norm_bound (dedekind_degree_bound_of_functions
      (fun g n => M₁ g n * ((composite_parameter_bound k m AffineLieMorphism B B' endomorphism_condition parity_subring Moc_103 h_le_3440 g * L₂ g * R g) *
        (composite_parameter_bound k m AffineLieMorphism B B' endomorphism_condition parity_subring Moc_103 h_le_3440 g * L₂ g * R g)))
      (fun g n M d => C₁ g n M d + ⌈auxiliary_size_bound_1 IsRelativeDerivation_1 δ b g M d⌉₊) HasBoundedRelationComplexity arithmetic_degree_constant) :=
  arithmetic_parameter_bound_transfer hθ
    (polynomial_matrix_bound_reduction hBD h_arg_4149 h_arg_6093 h_le_3177 h_arg_14186 hk hm h_finite_79 hc hB hB' polynomial_height_condition_holds_8 hKs h_loc_6854
      h_loc_4113)
    hT hR hC hD hb hgen h_loc_4235

end w_arith.AbelianHeights_1.RealPolynomialCoordinates
