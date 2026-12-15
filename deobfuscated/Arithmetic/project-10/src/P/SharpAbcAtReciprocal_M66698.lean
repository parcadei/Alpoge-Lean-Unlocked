module
public import P.UniformSectionFrameBounds_M98159
public import P.ArithmeticPointMono_M09577
public import P.IntegralAndNormBoundProdCoeff_M89428
public import P.CoeffMonicCompletion_M37546
public import P.ArithmeticPointConditionOne_M65691
public import P.ExistsAevalCompatibleSpecialization_M45630
public import P.ArithmeticPointMono_M34003
public import P.EmbeddingMatrixMulLeftMul_M18106
public import P.PolynomialFinsetBound_M86174
public import P.IntegralSpecializationOfSurjective_M16132
public import P.ExistsExpOfNeZero_M84592
public import P.IntegralModelGaloisCondition_M98699
public import P.ValuationLeOneOfPreservesSubring_M46869
public import P.SumRootUnitySmul_M41791
public import P.ValuationFactorPosOfFinite_M21749
public import P.NumberFieldMatrixEstimate_M15265
public import P.LocalWeightEqZero_M17363
public import P.ThetaBoundOfReducedPeriods_M42075
public import P.MaxNegSubMax_M71231
public import P.LocalWeightProd_M75727
public import P.CardSmulMemEqCardMulStabilizer_M59724
public import P.SumPlacesEqSumEmbeddings_M93574
public import P.FiniteValuationNeOne_M13789
public import P.BoundedAdjointLattice_M17193
public import P.PlaceExtensionRelation_M89336

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.four_term_bounds
open w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

def cubic_place_bound : ℕ → ℕ :=
  iteration_cutoff (combined_coordinate_bound (IntegralExtension_6.integral_extension_bound_4 integrality_bound) GeneratedField.adjoin_degree_square_add_bound
    IntermediateFieldAdjunction.matrix_norm_scale)

def arithmetic_comparison_bound (exists_integral_lift_of_integer : ℕ → ℕ) (intertwining_operator_comparison : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  iterated_degree_bound_2 (symplectic_reduction_bound polynomial_relation_condition_1.integral_extension_bound_5 log_height_coord_le_of_first_eq_one.twice_square_add_three_mul cubic_place_bound fun b => exists_integral_lift_of_integer (diagonal_growth_bound_2 b))
    (fun b m => 2 * comparison_size_bound diagonal_growth_bound_2 intertwining_operator_comparison b m) d n

theorem adelic_height_sum : complement_jacobian_log_estimate :=
  integral_polynomial_model_estimate number_field_galois_condition DifferentialExactness.number_field_galois_property_2 integral_model_galois_condition_1 (dedekind_invariant_condition integral_polynomial_model_condition finite_field_index_condition integral_model_galois_condition number_field_matrix_estimate_5 number_field_local_estimate_1)
    absolute_value_matrix_condition number_field_galois_property_1 integral_field_condition_holds number_field_galois_property_3 ideal_norm_condition_holds_2

theorem uniform_number_ring_bounds : UniformSectionFrameBounds polynomial_relation_condition_1.integral_extension_bound_5 is_number_ring_bound := fun _ hG _ _ _ _ _ _ S hd hX hdb hrel =>
  polynomial_relation_condition_1.rational_shadow_step polynomial_growth_principle_1 integral_extension_condition_holds_2 integral_polynomial_model polynomial_finset_bound local_taylor_congruence_1 integral_extension_condition_holds_4 hG S hd hX
    hdb hrel

theorem uniform_integral_field_bounds : UniformSectionFrameBounds (IntegralExtension_6.integral_extension_bound_4 integrality_bound) is_field_bound := fun _ hG =>
  IntegralExtension_6.is_field_bound_of_dominates arithmetic_extension_condition_holds_1 integral_polynomial_model integral_extension_condition_holds_2 polynomial_finset_bound integral_polynomial_model_criterion_1
    (fun G _ h => minpoly_bound_of_pointwise_bound G h) hG

theorem uniform_adjoin_minpoly_bounds : UniformSectionFrameBounds GeneratedField.adjoin_degree_square_add_bound fraction_field_image_integral_growth_condition := by
  intro G hG X b s Θ 𝒟 v j hX qua_113 hΘ exists_weighted_homogeneous_monic_relation wed_100 h₁ h₂
  obtain ⟨P₀, hP₀, hs, h_mem_1051⟩ :=
    GeneratedField.minpoly_degree_bound integral_extension_condition_holds_2 integral_extension_log_bound integral_extension_condition_holds_4 v hX qua_113 hΘ exists_weighted_homogeneous_monic_relation wed_100
  obtain ⟨P, hPs, h_loc_14282, hn, hj⟩ := GeneratedField.derivation_det_comparison intermediate_integrality_condition_holds 𝒟.D v j h₁ h₂ hX P₀ hP₀ hs h_mem_1051
  exact ⟨P, GeneratedField.projective_point_field_condition_mono_1 hX hPs (hG b), h_loc_14282, hn, hj⟩

theorem sharp_abc_at_reciprocal {exists_integral_lift_of_integer : ℕ → ℕ} {intertwining_operator_comparison : ℕ → ℕ → ℕ} (hV : effective_height_condition_1 exists_integral_lift_of_integer intertwining_operator_comparison) (d n : ℕ) :
    AbcStatement_1.SharpInequalityAt_1 d (1 / (n + 1)) (arithmetic_comparison_bound exists_integral_lift_of_integer intertwining_operator_comparison d n) :=
  abc_of_uniform_bounds hV uniform_number_ring_bounds (fun _ hG => log_height_coord_le_of_first_eq_one.log_bound_of_integral_bound arithmetic_extension_condition_holds_1 hG)
    (uniform_galois_bounds_of_coordinates uniform_integral_field_bounds uniform_adjoin_minpoly_bounds
      (IntermediateFieldAdjunction.minpoly_bound_of_matrix_norm_bound integral_extension_condition_holds_2 integral_extension_log_bound integral_extension_condition_holds_4 fun _ => le_rfl))
    adelic_height_sum d n

end w_arith.exists_symplectic_action_with_shift.four_term_bounds
