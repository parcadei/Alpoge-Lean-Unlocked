import P.ModelLiftingPrinciples_M74246
import P.FiniteListCondition_M08194
import P.UniformBoxBounds_M41443
import P.ProjectiveImageCriterion_M17294
import P.ResidueDerivationIndependentSum_M37072

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

theorem finite_prime_of_descent (h_arg_13737 : scaled_rounding_of_valuative_rank_one_bounds) (ref : finite_prime_family_condition_2) (good : prime_cardinality_condition) (exists_kernel_vector_or_bounded_multiplier : prime_family_finiteness_condition) (top : finite_type_prime_condition_1)
    (local_exponent_sum_sub_correction : prime_counting_hypothesis) (small : finite_prime_family_estimate_1) (difference_eq_sum_self_pairings : prime_family_condition) (finite_polynomial_system_estimate : prime_average_bound) (mat_109 : prime_density_hypothesis) :
    finite_prime_condition_2 := by
  intro A d n ι _ _ K dep τ hK sh nonneg_of_nonneg_on_cuts M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, padic_norm_le_of_dvd, clean⟩ := good K dep τ hK sh R nonneg_of_nonneg_on_cuts M hc hM hM'
  obtain ⟨homogeneous_relation_matrix, mv, embedding_weights_of_nonreal_conjugates, off⟩ := mat_109 K dep τ hK.num sh R q m hq
  have r := h_arg_13737 K dep τ hK.num sh
  have field_tower_derivation_property_of_uniformity : ∀ β, (hom_100 K dep ∘ exists_valuation_adapted_coordinates K dep τ) (β, true) + K.prime_parameter_2 ≤ (hom_100 K dep ∘ exists_valuation_adapted_coordinates K dep τ) (β, false) := fun β => by
    have e := r.vanishing_order_eq_affine β _ (r.generators_mem_ker_of_span_eq (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).2.1
    have blo_104 : 0 ≤ K.J := le_trans (by positivity) hK.num.scale_power_mul_succ_le
    have h₁ : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := by positivity
    have h₂ : 0 ≤ (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℝ) * K.L := by unfold BlockMatrixModel.L; positivity
    change K.prime_parameter_2 + K.prime_parameter_2 ≤ hom_100 K dep (scaled_filtration_equivariant_le K dep β (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)))
    linarith [hK.num.bounded_complexity_polynomial_locus.2.2.2.1]
  refine ⟨⟨q, R.field_range_le_of_ratios_generate q m, R.F, hom_100 K dep ∘ exists_valuation_adapted_coordinates K dep τ, fun l => m * commute_or_bounded_common_multiple K τ l, mv, hq.mem,
    ((A.pl q).filtration_projection_properties _ 0).2.1, R.adapted_coordinate_data, fun α => r.size _, field_tower_derivation_property_of_uniformity, homogeneous_relation_matrix, embedding_weights_of_nonreal_conjugates, fun z hz => (off z hz).2,
    (exists_kernel_vector_or_bounded_multiplier K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq, local_exponent_sum_sub_correction K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, padic_norm_le_of_dvd, fun ω hω hτ => ⟨R.theta_subobject q m ω, ((A.pl q).filtration_projection_properties _ 0).2.1,
    difference_eq_sum_self_pairings K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp =>
      finite_polynomial_system_estimate K dep τ hK.num sh R q m hq ω z _ supp (off z hz).1⟩⟩

theorem cubic_splitting_height_bound (logarithmic_bound_data : SubmoduleLimitHypotheses) (st : ModelLiftingPrinciples) {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {T : FiniteVariableData} {S : ThresholdIndexedPath d T.n} {b C m Q' : ℕ}
    {J t : ℝ} {s : Pri_101.RationalUltrascale} (pre : FermionicVacuumRelations S b C J t (100 * m ^ 3)) (hyp : PrimeListAlgorithms.CubicSplittingHeightData T s m)
    (tol : (100 * m ^ 3) ^ 12 ≤ Q') : PrimeListAlgorithms.ultrascale_prime_bound T s m Q' J := by
  have log_exp_identity : block_model_weight_bound := st.log_exp_identity logarithmic_bound_data
  have log_condition_1 : scale_separation_for_quotient_block := st.log_condition_1 logarithmic_bound_data log_exp_identity
  have log_condition : block_model_prime_distribution_condition := st.log_condition logarithmic_bound_data log_exp_identity log_condition_1
  have log_comparison : block_model_finite_weight_condition := st.log_comparison logarithmic_bound_data log_exp_identity log_condition_1
  have log_estimate_3 : block_model_nonnegative_weight_bound := st.log_estimate_3 logarithmic_bound_data log_exp_identity log_condition_1
  have nnreal_estimate : prime_index_condition := st.nnreal_estimate logarithmic_bound_data
  have measure_independence_eq : finite_prime_condition_6 := st.measure_independence_eq logarithmic_bound_data nnreal_estimate
  have log_scale_condition : prime_finite_family_condition_1 := st.log_scale_condition logarithmic_bound_data
  have real_identity : lie_representation_approximation_bounds := st.real_identity logarithmic_bound_data nnreal_estimate
  have logarithmic_bound : finite_prime_family_condition_1 := st.logarithmic_bound logarithmic_bound_data
  have log_estimate_4 : finite_prime_index_condition := st.log_estimate_4 logarithmic_bound_data
  have finite_set_identity : finite_prime_condition_1 := st.finite_set_identity logarithmic_bound_data log_estimate_4
  have finite_norm_bound_7 : finite_prime_projector_condition := st.finite_norm_bound_7 logarithmic_bound_data
  have prime_weight_estimate_2 : finite_type_prime_condition := st.prime_weight_estimate_2 logarithmic_bound_data measure_independence_eq log_scale_condition real_identity
  have upperBound : polynomial_parameter_bound := st.upperBound logarithmic_bound_data
  have matrix_norm_cutoff : projector_finite_prime_condition := st.matrix_norm_cutoff logarithmic_bound_data
  have finite_family_eq : scaled_rounding_of_valuative_rank_one_bounds := st.finite_family_eq logarithmic_bound_data
  have finite_index_identity : valuation_adapted_coordinate_condition := st.finite_index_identity logarithmic_bound_data finite_family_eq
  have finset_card_eq : finite_prime_family_condition_3 := st.finset_card_eq logarithmic_bound_data finite_family_eq
  have fin_spec : prime_avoidance_and_weight_condition := st.fin_spec logarithmic_bound_data finite_family_eq finset_card_eq
  have finset_identity_1 : finite_prime_family_condition_2 := st.finset_identity_1 logarithmic_bound_data finite_family_eq measure_independence_eq
  have number_field_valuation_spec_1 : prime_cardinality_condition := st.number_field_valuation_spec_1 logarithmic_bound_data finite_family_eq nnreal_estimate prime_weight_estimate_2
  have finset_spec_1 : finite_prime_bound := st.finset_spec_1 logarithmic_bound_data finite_family_eq finite_norm_bound_7
  have number_field_prime_criterion_3 : prime_family_finiteness_condition := st.number_field_prime_criterion_3 logarithmic_bound_data finite_family_eq finset_card_eq measure_independence_eq log_scale_condition real_identity finite_norm_bound_7 finset_spec_1
  have prime_measure_spec : finite_nilpotence_condition := st.prime_measure_spec logarithmic_bound_data finite_family_eq finite_index_identity log_scale_condition
  have nnreal_log_spec : finite_prime_condition_11 := st.nnreal_log_spec logarithmic_bound_data number_field_prime_criterion_3
  have nnreal_log_bound : finite_type_prime_condition_1 := st.nnreal_log_bound logarithmic_bound_data nnreal_estimate number_field_prime_criterion_3 prime_measure_spec nnreal_log_spec
  have real_log_identity_1 : prime_counting_hypothesis := st.real_log_identity_1 logarithmic_bound_data finite_family_eq finset_card_eq fin_spec measure_independence_eq log_scale_condition real_identity
  have number_field_norm_bound_2 : finite_prime_family_estimate_1 := st.number_field_norm_bound_2 logarithmic_bound_data finite_family_eq finite_index_identity logarithmic_bound number_field_prime_criterion_3
  have nnreal_log_estimate : prime_family_condition := st.nnreal_log_estimate logarithmic_bound_data finite_family_eq finset_card_eq measure_independence_eq log_scale_condition real_identity
  have finite_family_bound_11 : prime_average_bound := st.finite_family_bound_11 logarithmic_bound_data finite_family_eq measure_independence_eq log_scale_condition real_identity log_estimate_4
  have prime_cardinality_bound_1 : prime_density_hypothesis := st.prime_cardinality_bound_1 logarithmic_bound_data finite_family_eq finite_index_identity logarithmic_bound
  have logarithmic_comparison : nonempty_weighted_representative_family := st.logarithmic_comparison logarithmic_bound_data
  have residue_identity_1 : arithmetic_matrix_specialization_condition := st.residue_identity_1 logarithmic_bound_data
  have prime_residue_identity : place_system_condition_under_eval := st.prime_residue_identity logarithmic_bound_data residue_identity_1
  have nnreal_real_spec : arithmetic_matrix_rank_condition := st.nnreal_real_spec logarithmic_bound_data finite_family_eq finset_card_eq nnreal_estimate measure_independence_eq log_scale_condition real_identity
  have nnreal_coe_relation : arithmetic_matrix_lifting_condition := st.nnreal_coe_relation logarithmic_bound_data nnreal_estimate measure_independence_eq
  have finite_nnreal_bound : arithmetic_matrix_periodicity := st.finite_nnreal_bound logarithmic_bound_data finite_family_eq finset_card_eq measure_independence_eq log_scale_condition real_identity nnreal_estimate nnreal_coe_relation
  have residue_finset_identity : arithmetic_matrix_condition_7 := st.residue_finset_identity logarithmic_bound_data finset_card_eq nnreal_estimate residue_identity_1
  have prime_finset_spec : number_field_matrix_specialization_condition := st.prime_finset_spec logarithmic_bound_data
  have nat_bound_1 : specialization_number_field_matrix_condition := st.nat_bound_1 logarithmic_bound_data finite_family_eq log_scale_condition prime_finset_spec
  have number_field_card_bound_1 : arithmetic_matrix_condition_2 := st.number_field_card_bound_1 logarithmic_bound_data measure_independence_eq finite_set_identity residue_finset_identity prime_finset_spec
  have real_bound_identity : arithmetic_matrix_condition_1 := st.real_bound_identity logarithmic_bound_data prime_residue_identity nat_bound_1 number_field_card_bound_1
  have log_bound_spec : arithmetic_matrix_reduction := st.log_bound_spec logarithmic_bound_data nnreal_estimate measure_independence_eq real_bound_identity upperBound
  have corner : residue_specialization_field_condition := st.corner logarithmic_bound_data finite_family_eq measure_independence_eq log_scale_condition real_identity
  have finite_nnreal_condition : arithmetic_matrix_bound_2 := st.finite_nnreal_condition logarithmic_bound_data nnreal_estimate logarithmic_comparison real_bound_identity
  have prime_fintype_spec : arithmetic_matrix_comparison := st.prime_fintype_spec logarithmic_bound_data nat_bound_1 number_field_card_bound_1
  have congruence : matrix_subgroup_condition := st.congruence logarithmic_bound_data finite_family_eq finset_card_eq nnreal_estimate measure_independence_eq finite_set_identity nnreal_real_spec residue_finset_identity nat_bound_1 number_field_card_bound_1
  have liouville : Liouville := st.liouville logarithmic_bound_data finite_family_eq measure_independence_eq finite_set_identity log_scale_condition real_identity matrix_norm_cutoff real_bound_identity log_bound_spec corner
  have reduction : ResidueFieldSpecialization := st.reduction logarithmic_bound_data finite_family_eq log_scale_condition nat_bound_1 number_field_card_bound_1
  have natural_number_estimate_2 : number_field_matrix_condition_9 := st.natural_number_estimate_2 logarithmic_bound_data
  have polynomial_parts : masked_coefficient_condition := st.polynomial_parts logarithmic_bound_data
  have number_field_finset_spec : prime_bound_of_matrix_estimate := st.number_field_finset_spec logarithmic_bound_data natural_number_estimate_2 polynomial_parts
  have h_loc_15081 : finite_prime_condition_2 := finite_prime_of_descent finite_family_eq finset_identity_1 number_field_valuation_spec_1 number_field_prime_criterion_3 nnreal_log_bound real_log_identity_1
    number_field_norm_bound_2 nnreal_log_estimate finite_family_bound_11 prime_cardinality_bound_1
  have nat_bound : matrix_scale_transfer := st.nat_bound logarithmic_bound_data natural_number_estimate_2 polynomial_parts residue_identity_1 h_loc_15081 finite_nnreal_bound finite_nnreal_condition prime_fintype_spec congruence liouville reduction number_field_finset_spec
  exact nat_bound T (block_model_of_quotient S b J t (100 * m ^ 3)) s m Q' ⟨log_condition_1 _ _ _ _ _ _ pre, log_condition _ _ _ _ _ _ pre,
    log_comparison _ _ _ _ _ _ pre, log_estimate_3 _ _ _ _ _ _ pre⟩ hyp rfl tol

theorem cubic_splitting_size_bounds {T : FiniteVariableData} {s : Pri_101.RationalUltrascale} {m : ℕ} (hyp : PrimeListAlgorithms.CubicSplittingHeightData T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have nm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have m1 : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have n0 : 0 < T.n := let ⟨l⟩ := hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have ad_cube_apply_eq_ad_apply : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨nm, n0, by omega, by omega⟩

theorem prime_list_of_model_lifting (model : exponent_growth_condition) (logarithmic_bound_data : SubmoduleLimitHypotheses) (st : ModelLiftingPrinciples) : PrimeListAlgorithms.finite_list_growth_bound auxiliaryConstant_1 := by
  obtain ⟨local_congruence_of_intertwining⟩ := model
  obtain ⟨A⟩ := nonempty_dense_rational_places local_congruence_of_intertwining
  obtain ⟨d⟩ := nonempty_subspace_degree A
  intro T s m wf tau hk hA he hN hmN J blo_104
  have hyp : PrimeListAlgorithms.CubicSplittingHeightData T s m := ⟨wf, tau, hk, hA, he, hN, hmN⟩
  obtain ⟨nm, n0, hQ, h_loc_20795⟩ := cubic_splitting_size_bounds hyp
  obtain ⟨t₁, t₂, t₃⟩ := st.auxiliary_constant_log_bounds logarithmic_bound_data T.n m J nm blo_104
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, effective_form_of_parameter_identities, norm_kronecker_eq_mul, -⟩ := logarithmic_bound_data.exists_uniform_growth_constants
  obtain ⟨W, rfl, -⟩ := effective_form_of_parameter_identities d 2000 2000 (RealEstimates_1.uniform_box_bounds d) (by norm_num) T.n J t₁
  obtain ⟨s₁, s₂⟩ := st.finite_set_bound_5 logarithmic_bound_data T.n W.b W.C _ W.c₀ W.J W.t W.contains_special_linear_2 hQ h_loc_20795 t₂
  obtain ⟨S, num, sizes, c₀, -⟩ := norm_kronecker_eq_mul W _ s₁ s₂
  exact cubic_splitting_height_bound logarithmic_bound_data st ⟨num, c₀ ▸ W.contains_special_linear_2, hQ, n0, h_loc_20795, t₂, sizes⟩ hyp t₃

end w_arith.E.RationalUltrascale
