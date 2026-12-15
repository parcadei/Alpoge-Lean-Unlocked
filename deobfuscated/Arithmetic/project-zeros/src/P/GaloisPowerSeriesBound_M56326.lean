module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.GaloisFieldMeasureCondition_M09036
public import P.WeightBoundOfPointwiseLe_M11702
public import P.SizeSumLeSumSize_M22994
public import P.RestrictPolynomialBoundsLe_M02394
public import P.RelativeDifferentialPointDataOfBounds_M23127
public import P.GaloisWeightBoundOfChain_M80671
public import P.PowerSeriesWeightEstimate_M48712
public import P.OneLeLowerScale_M82776
public import P.DistFinsetSumCharacterLe_M33631
public import P.ExistsUniformWittBound_M69127
public import P.ReductionPairingError_M12450
public import P.TransformedFrameVanishes_M75663
public import P.BilinearFormLowerBound_M42036
public import P.BilinearDifferenceLeNormMulDist_M33987
public import P.DistNormalizeLeOfZero_M88122
public import P.SkewPairingOfTendsto_M19991
public import P.LocalSizeAddLe_M12783
public import P.ExistsUniformEncodingBounds_M40757
public import P.ResidueAlgebraMapMul_M37888
public import P.ConeSumLeAdd_M07095
public import P.EventFunctionalMono_M01722

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field LocalFieldMeasure_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_power_series_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r₀ : ℕ) (v : PrimeSumParameters_1 L) (f : PolynomialListBounds L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r₀ : ℝ) ≤ E.Z ^ 3 →
      (∀ τ j, f τ j ≤ m) → galois_weight_type.power_series_evaluation_condition E.g m (E.frame_vanishing_and_independence v) → (∀ τ j μ, E.frame_vanishing_and_independence v τ j μ ≤ E.exists_multiple_of_eigenvalue_mem f τ j μ) →
      (∀ V, E.conjugate_index_1 f V ≤ r₀) → E.galois_weight_bound_1 m r₀ (E.Z ^ k)⁻¹ (E.frame_vanishing_and_independence v) := by
  intro k
  obtain ⟨k₁, c₁, hA⟩ := galois_weight_bound_of_power (L := L) k
  obtain ⟨c₂, hS⟩ := NumberFieldMeasure_10.bounded_coordinate_family_estimate_1 hH (k₁ + 3)
  obtain ⟨k₄, c₄, hL⟩ := power_series_weight_estimate (L := L) (k₁ + 3)
  obtain ⟨h_loc_8047, hC⟩ := galois_weight_bound_of_chain hH k₄
  obtain ⟨c₆, valuation_test_element⟩ := AdelicMeasure_10.small_range_of_differential_data (L := L)
  refine ⟨c₁ + c₂ + c₄ + h_loc_8047 + c₆, fun E hE m r₀ v f hm1 h_loc_17113 hmn hr hf wed_100 hvf polynomial_criterion_of_level_bounds => ?_⟩
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : 0 < E.Z := by linarith
  have h_loc_23581 : E.Z ^ 3 / 4 ≤ E.Z ^ 3 := by have := pow_pos h_diff 3; linarith
  have shear_error_le_max : ∀ V, E.galois_weight_bound_1 m r₀ (E.Z ^ (k₁ + 3))⁻¹ (E.frame_vanishing_and_independence (E.transform_prime_data v V)) := by
    intro V
    have commute_adjoin_of_commute_pow : ∀ τ j, NumberFieldMeasure_10.transform_polynomial_list E f V τ j ≤ m := fun τ j => (restrict_polynomial_bounds_le E f {V} τ j).trans (hf τ j)
    have hc0 : ∀ τ j, E.preserves_product_and_polynomial ≤ j → NumberFieldMeasure_10.transform_polynomial_list E f V τ j = 0 := fun τ j hj => restrict_polynomial_bounds_eq_zero E f {V} τ hj
    have h_le_3987 : (E.lie_word_functional_of_graph_condition (NumberFieldMeasure_10.transform_polynomial_list E f V) : ℝ) ≤ E.Z ^ 3 :=
      (NumberFieldMeasure_10.lifting_degree_decomposition E h_loc_17113 commute_adjoin_of_commute_pow).trans h_loc_23581
    have hch := hC E (hE.mono (by omega)) m _ _ hm1 h_loc_17113 hmn h_le_3987 (NumberFieldMeasure_10.projective_chain_of_finite_support E commute_adjoin_of_commute_pow hc0)
    have hr' : E.galois_weight_bound_1 m r₀ (E.Z ^ k₄)⁻¹ (E.exists_multiple_of_eigenvalue_mem (NumberFieldMeasure_10.transform_polynomial_list E f V)) :=
      hch.mono le_rfl (by rw [NumberFieldMeasure_10.complexity_eq_conjugate_index]; exact polynomial_criterion_of_level_bounds V) le_rfl
    have hon : galois_weight_type.power_series_evaluation_condition E.g m (E.frame_vanishing_and_independence (E.transform_prime_data v V)) := by
      rw [← NumberFieldMeasure_10.restrict_singleton_1]
      exact NumberFieldMeasure_10.series_condition_restrict E wed_100 _
    have hle : ∀ τ j μ, E.frame_vanishing_and_independence (E.transform_prime_data v V) τ j μ ≤ E.exists_multiple_of_eigenvalue_mem (NumberFieldMeasure_10.transform_polynomial_list E f V) τ j μ := by
      intro τ j μ
      rw [← NumberFieldMeasure_10.restrict_singleton_1]
      exact NumberFieldMeasure_10.restricted_polynomial_bound E hvf _ τ j μ
    exact hL E (hE.mono (by omega)) m r₀ _ _ hm1 h_loc_17113 hmn hon (NumberFieldMeasure_10.weight_bound_of_pointwise_le E commute_adjoin_of_commute_pow) hr hle hr'
  refine hA E (hE.mono (by omega)) m r₀ (E.frame_vanishing_and_independence v) hm1 h_loc_17113 hmn wed_100 hr ?_
  intro h_loc_23479 X H h_ne_zero_374
  obtain ⟨hX, -, -⟩ := uniform_pair_iff.1 (show siegel_uniformization_1 (exi_114 X H) from h_ne_zero_374)
  have hX' := NumberFieldMeasure_10.residue_observable_decomposition E hr X H h_ne_zero_374
  have htf : (E.lie_word_functional_of_graph_condition f : ℝ) ≤ E.Z ^ 3 := (NumberFieldMeasure_10.lifting_degree_decomposition E h_loc_17113 hf).trans h_loc_23581
  have hSt := NumberFieldMeasure_10.relative_differential_point_data_of_bounds E htf h_loc_23479.1
  have h_loc_5708 := valuation_test_element E (hE.mono (by omega)) m (E.lie_word_functional_of_graph_condition f) E.top hm1 h_loc_17113 hmn htf hSt
  have h1 := hS E (hE.mono (by omega)) m E.top v f X hm1 h_loc_17113 hmn hf wed_100 hvf h_loc_5708 hSt hX
  have h2 := hS E (hE.mono (by omega)) m E.top v f (E.exists_uniform_affine_relation_bound_1 r₀ X H) hm1 h_loc_17113 hmn hf wed_100 hvf h_loc_5708 hSt hX'
  have hres := NumberFieldMeasure_10.specialization_affine_invariant E hr X H
  have h3 : dist (prime_power_fiber_scaling_finset_sum E.configuration_weight_sum fun V => E.commute_or_bounded_common_multiple (E.frame_vanishing_and_independence (E.transform_prime_data v V)) E.top X)
      (prime_power_fiber_scaling_finset_sum E.configuration_weight_sum fun V => E.commute_or_bounded_common_multiple (E.frame_vanishing_and_independence (E.transform_prime_data v V)) E.top (E.exists_uniform_affine_relation_bound_1 r₀ X H)) ≤
        E.configuration_weight_sum.card * (E.Z ^ (k₁ + 3))⁻¹ := by
    refine (ExtendedRiemannHypothesis_1.PrimeLogarithm.dist_finset_sum_character_le _ _ _).trans ?_
    calc ∑ V ∈ E.configuration_weight_sum, dist (E.commute_or_bounded_common_multiple (E.frame_vanishing_and_independence (E.transform_prime_data v V)) E.top X)
          (E.commute_or_bounded_common_multiple (E.frame_vanishing_and_independence (E.transform_prime_data v V)) E.top (E.exists_uniform_affine_relation_bound_1 r₀ X H))
        ≤ ∑ _V ∈ E.configuration_weight_sum, (E.Z ^ (k₁ + 3))⁻¹ := by
          refine Finset.sum_le_sum fun V _ => shear_error_le_max V E.top E.top X (E.exists_uniform_affine_relation_bound_1 r₀ X H) h_loc_23479 h_loc_23479 hX hX' ?_
          rw [FiniteMeasureModels.measure_eq_zero_of_forall_not (fun o ho => ho (by rw [hres]))]
          have := E.sc.tau_pos
          positivity
      _ = E.configuration_weight_sum.card * (E.Z ^ (k₁ + 3))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := NumberFieldMeasure_10.configuration_card_le_sq E
  have he : (E.Z ^ (k₁ + 3))⁻¹ = (E.Z ^ k₁)⁻¹ / E.Z ^ 3 := by
    rw [pow_add, mul_inv, div_eq_mul_inv]
  have hk : 0 < (E.Z ^ k₁)⁻¹ := by positivity
  have h_lt_1341 : 0 < E.Z ^ 3 := by positivity
  have hsum : (2 + (E.configuration_weight_sum.card : ℝ)) * (E.Z ^ (k₁ + 3))⁻¹ ≤ (E.Z ^ k₁)⁻¹ := by
    rw [he, ← mul_div_assoc, div_le_iff₀ h_lt_1341]
    have hZ2 : 2 + (E.configuration_weight_sum.card : ℝ) ≤ E.Z ^ 3 := by nlinarith
    nlinarith
  calc dist (E.commute_or_bounded_common_multiple (E.frame_vanishing_and_independence v) E.top X) (E.commute_or_bounded_common_multiple (E.frame_vanishing_and_independence v) E.top (E.exists_uniform_affine_relation_bound_1 r₀ X H))
      ≤ dist (E.commute_or_bounded_common_multiple (E.frame_vanishing_and_independence v) E.top X) (prime_power_fiber_scaling_finset_sum E.configuration_weight_sum fun V => E.commute_or_bounded_common_multiple (E.frame_vanishing_and_independence (E.transform_prime_data v V)) E.top X) +
          dist (prime_power_fiber_scaling_finset_sum E.configuration_weight_sum fun V => E.commute_or_bounded_common_multiple (E.frame_vanishing_and_independence (E.transform_prime_data v V)) E.top X)
            (prime_power_fiber_scaling_finset_sum E.configuration_weight_sum fun V => E.commute_or_bounded_common_multiple (E.frame_vanishing_and_independence (E.transform_prime_data v V)) E.top (E.exists_uniform_affine_relation_bound_1 r₀ X H)) +
          dist (prime_power_fiber_scaling_finset_sum E.configuration_weight_sum fun V => E.commute_or_bounded_common_multiple (E.frame_vanishing_and_independence (E.transform_prime_data v V)) E.top (E.exists_uniform_affine_relation_bound_1 r₀ X H))
            (E.commute_or_bounded_common_multiple (E.frame_vanishing_and_independence v) E.top (E.exists_uniform_affine_relation_bound_1 r₀ X H)) := dist_triangle4 _ _ _ _
    _ ≤ (E.Z ^ (k₁ + 3))⁻¹ + E.configuration_weight_sum.card * (E.Z ^ (k₁ + 3))⁻¹ + (E.Z ^ (k₁ + 3))⁻¹ := by
        rw [dist_comm _ (E.commute_or_bounded_common_multiple (E.frame_vanishing_and_independence v) E.top (E.exists_uniform_affine_relation_bound_1 r₀ X H))]
        gcongr
    _ = (2 + (E.configuration_weight_sum.card : ℝ)) * (E.Z ^ (k₁ + 3))⁻¹ := by ring
    _ ≤ (E.Z ^ k₁)⁻¹ := hsum

theorem uniform_coordinate_family (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₀ : ℕ) (f f' : PolynomialListBounds L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z →
      m ≤ E.sc.n → (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.compatible_polynomial_bounds f f' →
      ((E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ V, E.conjugate_index_1 f V ≤ r₀) → (∀ V, E.conjugate_index_1 f' V ≤ r₀) →
      (∀ i, SmallRangeSequence E.w E.sc m (q i)) → (∀ i, E.RelativeDifferentialPointData m r₀ (q i)) → E.coordinate_extension_condition X →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => E.exists_multiple_of_eigenvalue_mem f) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => E.exists_multiple_of_eigenvalue_mem f') q X)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₂, c₁, hM⟩ := exists_uniform_affine_relation_bounds (L := L) κ (k + κ + 4)
  obtain ⟨c₂, hR⟩ := galois_power_series_bound hH k₂
  obtain ⟨c₃, hO⟩ := ske_100 hH κ (k + κ + 4)
  obtain ⟨c₄, h_le_8207⟩ := NumberFieldMeasure_10.exists_uniform_witt_bound (L := L)
  obtain ⟨h_loc_8047, valuation_test_element⟩ := AdelicMeasure_10.small_range_of_differential_data (L := L)
  obtain ⟨c₆, hN⟩ := encoding_size_family_bound (L := L)
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_loc_8047 + c₆, fun E hE ι _ _ m r₀ f f' q _ X hι hm1 h_loc_17113 hmn hf hf' hap h_le_3987 polynomial_criterion_of_level_bounds hts'
    hadm h_le_8100 hX => ?_⟩
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_le_4256 : ((E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f' : ℕ) : ℝ) ≤ E.Z ^ 3 := h_le_3987
  set r₁ := min r₀ (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') with h_arg_11904
  have hr₁ : (r₁ : ℝ) ≤ E.Z ^ 3 := le_trans (by exact_mod_cast min_le_right _ _) h_le_4256
  have h_loc_9526 : ∀ i, E.RelativeDifferentialPointData m r₁ (q i) := fun i => relative_differential_point_data E (h_le_8100 i) (min_le_left _ _)
  have h_le_8631 : ∀ V, E.conjugate_index_1 f V ≤ r₁ := fun V =>
    le_min (polynomial_criterion_of_level_bounds V) ((conjugate_index_le_complexity E f V).trans (Nat.le_add_right _ _))
  have h_le_6196 : ∀ V, E.conjugate_index_1 f' V ≤ r₁ := fun V =>
    le_min (hts' V) ((conjugate_index_le_complexity E f' V).trans (Nat.le_add_left _ _))
  have h_mem_1440 : ∀ g : PolynomialListBounds L, (∀ τ j, g τ j ≤ m) → (∀ V, E.conjugate_index_1 g V ≤ r₁) →
      E.galois_weight_bound_1 m r₁ (E.Z ^ k₂)⁻¹ (E.exists_multiple_of_eigenvalue_mem g) := by
    intro g hg hgs
    have h := hR E (hE.mono (by omega)) m r₁ (prime_parameters_of_polynomial_bounds g) g hm1 h_loc_17113 hmn hr₁ hg
      (by rw [frame_vanishing_transform_eq]; exact NumberFieldMeasure_10.weight_bound_of_pointwise_le E hg) (by rw [frame_vanishing_transform_eq]; exact fun _ _ _ => le_rfl) hgs
    rwa [frame_vanishing_transform_eq] at h
  obtain ⟨sequence_index_bound, hXs, h_le_4758⟩ := h_le_8207 E (hE.mono (by omega)) m r₁ q X hr₁ h_loc_9526 hX
  have h_loc_15161 : ∀ i, siegel_uniformization_1 (X i) := (joint_iff_marginals_and_independence.1 hX).1
  have h_loc_22942 : ∀ i, siegel_uniformization_1 (sequence_index_bound i) := (joint_iff_marginals_and_independence.1 hXs).1
  have hY : ∀ i, E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.top := fun i => (h_le_8100 i).1.trans (relative_differential_parameter_le_top E (h_le_8100 i))
  have h_ne_159 : ∀ i : ι, E.RelativeDifferentialPointData m r₁ E.top := fun i => NumberFieldMeasure_10.relative_differential_point_data_of_bounds E hr₁ (hY i)
  have h_loc_17902 : ∀ i : ι, E.RelativeDifferentialPointData m (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') E.top := fun i => NumberFieldMeasure_10.relative_differential_point_data_of_bounds E h_le_4256 (hY i)
  have h_ne_13 : ∀ i : ι, SmallRangeSequence E.w E.sc m E.top := fun i =>
    valuation_test_element E (hE.mono (by omega)) m r₁ E.top hm1 h_loc_17113 hmn hr₁ (h_ne_159 i)
  have hpr : ∀ i, thi_100 (fun o => E.exists_residue_specialization r₁ (X i) o ≠ E.exists_residue_specialization r₁ (sequence_index_bound i) o) ≤ E.sc.τ / 8 := by
    intro i
    have := E.sc.tau_pos
    refine le_trans (le_of_eq ?_) ((h_le_4758 i).trans (by linarith))
    exact FiniteMeasureModels.frame_matrix_congr fun o => ne_comm
  have homogeneous_component_mem_move : ∀ g : PolynomialListBounds L, (∀ τ j, g τ j ≤ m) → (∀ V, E.conjugate_index_1 g V ≤ r₁) →
      dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => E.exists_multiple_of_eigenvalue_mem g) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ => E.exists_multiple_of_eigenvalue_mem g) (fun _ => E.top) sequence_index_bound)) ≤
        (E.Z ^ (k + κ + 4))⁻¹ := fun g hg hgs =>
    hM E (hE.mono (by omega)) m r₁ (fun _ => E.exists_multiple_of_eigenvalue_mem g) q (fun _ => E.top) X sequence_index_bound hι
      (fun i => ⟨hm1, hmn, h_loc_17113, NumberFieldMeasure_10.weight_bound_of_pointwise_le E hg, hadm i⟩)
      (fun i => ⟨hm1, hmn, h_loc_17113, NumberFieldMeasure_10.weight_bound_of_pointwise_le E hg, h_ne_13 i⟩) (fun _ => h_mem_1440 g hg hgs) h_loc_9526 h_ne_159 hX hXs hpr
  have exists_normalized_moment_derivative := homogeneous_component_mem_move f hf h_le_8631
  have has_deriv_at_linear_mul_difference := homogeneous_component_mem_move f' hf' h_le_6196
  have ho := hO E (hE.mono (by omega)) m f f' (fun _ => E.top) sequence_index_bound hι hm1 h_loc_17113 hmn hf hf' hap h_le_3987 h_ne_13 h_loc_17902 hXs
  have hn1 := hN E (hE.mono (by omega)) m (fun _ => E.exists_multiple_of_eigenvalue_mem f) q X
    (fun i => ⟨hm1, hmn, h_loc_17113, NumberFieldMeasure_10.weight_bound_of_pointwise_le E hf, hadm i⟩) h_loc_15161
  have hn2 := hN E (hE.mono (by omega)) m (fun _ => E.exists_multiple_of_eigenvalue_mem f') (fun _ => E.top) sequence_index_bound
    (fun i => ⟨hm1, hmn, h_loc_17113, NumberFieldMeasure_10.weight_bound_of_pointwise_le E hf', h_ne_13 i⟩) h_loc_22942
  exact integral_height_comparison E hι _ _ _ _ exists_normalized_moment_derivative has_deriv_at_linear_mul_difference hn1 hn2 ho

theorem galois_weight_matrix_estimate (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r₀ : ℕ) (f f' : PolynomialListBounds L) (a c : Option μ → galois_weight_type L)
      (G : Matrix (Option μ) (Option μ) ℤ) (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (W : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q' i)), G = 1 ∨ G = augmented_integer_matrix_1 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.compatible_polynomial_bounds f f' →
      ((E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ V, E.conjugate_index_1 f V ≤ r₀) → (∀ V, E.conjugate_index_1 f' V ≤ r₀) →
      (∀ i, E.EncodingSizeBounds m (a i) (q i)) → (∀ i, E.EncodingSizeBounds m (c i) (q' i)) →
      (∀ i τ j μ', a i τ j μ' ≤ E.exists_multiple_of_eigenvalue_mem f τ j μ') → (∀ i τ j μ', c i τ j μ' ≤ E.exists_multiple_of_eigenvalue_mem f' τ j μ') →
      (∀ i, E.RelativeDifferentialPointData m r₀ (q i)) → (∀ i, E.RelativeDifferentialPointData m r₀ (q' i)) → E.coordinate_extension_condition X → E.coordinate_extension_condition W →
      (∀ i, thi_100 (fun ω => E.exists_residue_specialization r₀ (W i) ω ≠ E.matrix_prime_power_coordinates G r₀ X i ω) ≤ E.sc.τ / 16) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q' W)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₂, c₁, hM⟩ := exists_uniform_affine_relation_bounds (L := L) κ (k + κ + 4)
  obtain ⟨k₃, c₂, h_loc_16413⟩ := power_series_weight_estimate (L := L) k₂
  obtain ⟨c₃, hR⟩ := galois_power_series_bound hH k₃
  obtain ⟨c₄, hO⟩ := galois_weight_matrix_bound hH κ (k + κ + 4)
  obtain ⟨h_loc_8047, h_le_8207⟩ := NumberFieldMeasure_10.exists_uniform_witt_bound (L := L)
  obtain ⟨c₆, valuation_test_element⟩ := AdelicMeasure_10.small_range_of_differential_data (L := L)
  obtain ⟨h_loc_2858, hN⟩ := encoding_size_family_bound (L := L)
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_loc_8047 + c₆ + h_loc_2858, fun E hE μ _ _ m r₀ f f' a c G q q' _ _ X W hG hι hm1 h_loc_17113 hmn hf hf'
    hap h_le_3987 polynomial_criterion_of_level_bounds hts' hFa hFc hale hcle h_le_8100 h_loc_18761 hX hW hres => ?_⟩
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_le_4256 : ((E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f' : ℕ) : ℝ) ≤ E.Z ^ 3 := h_le_3987
  set r₁ := min r₀ (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') with h_arg_11904
  have hr₁ : (r₁ : ℝ) ≤ E.Z ^ 3 := le_trans (by exact_mod_cast min_le_right _ _) h_le_4256
  have h_loc_9526 : ∀ i, E.RelativeDifferentialPointData m r₁ (q i) := fun i => relative_differential_point_data E (h_le_8100 i) (min_le_left _ _)
  have h_loc_3808 : ∀ i, E.RelativeDifferentialPointData m r₁ (q' i) := fun i => relative_differential_point_data E (h_loc_18761 i) (min_le_left _ _)
  have h_le_8631 : ∀ V, E.conjugate_index_1 f V ≤ r₁ := fun V =>
    le_min (polynomial_criterion_of_level_bounds V) ((conjugate_index_le_complexity E f V).trans (Nat.le_add_right _ _))
  have h_le_6196 : ∀ V, E.conjugate_index_1 f' V ≤ r₁ := fun V =>
    le_min (hts' V) ((conjugate_index_le_complexity E f' V).trans (Nat.le_add_left _ _))
  have h_mem_1440 : ∀ g : PolynomialListBounds L, (∀ τ j, g τ j ≤ m) → (∀ V, E.conjugate_index_1 g V ≤ r₁) →
      ∀ b : galois_weight_type L, galois_weight_type.power_series_evaluation_condition E.g m b → (∀ τ j μ', b τ j μ' ≤ E.exists_multiple_of_eigenvalue_mem g τ j μ') → E.galois_weight_bound_1 m r₁ (E.Z ^ k₂)⁻¹ b := by
    intro g hg hgs b hb hbg
    have h := hR E (hE.mono (by omega)) m r₁ (prime_parameters_of_polynomial_bounds g) g hm1 h_loc_17113 hmn hr₁ hg
      (by rw [frame_vanishing_transform_eq]; exact NumberFieldMeasure_10.weight_bound_of_pointwise_le E hg) (by rw [frame_vanishing_transform_eq]; exact fun _ _ _ => le_rfl) hgs
    rw [frame_vanishing_transform_eq] at h
    exact h_loc_16413 E (hE.mono (by omega)) m r₁ b (E.exists_multiple_of_eigenvalue_mem g) hm1 h_loc_17113 hmn hb (NumberFieldMeasure_10.weight_bound_of_pointwise_le E hg) hr₁ hbg h
  obtain ⟨sequence_index_bound, hXs, h_le_4758⟩ := h_le_8207 E (hE.mono (by omega)) m r₁ q X hr₁ h_loc_9526 hX
  obtain ⟨hWs, h_loc_15565⟩ := NumberFieldMeasure_10.coordinate_extension_condition_map E G sequence_index_bound hG hXs
  set PositiveCartanMatrix : Option μ → characteristic_locus → mem_of_coordinate_extension E.w.D E.top := fun i ω => ∑ j, G i j • sequence_index_bound j ω with h_arg_3893
  have h_loc_15161 : ∀ i, siegel_uniformization_1 (X i) := (joint_iff_marginals_and_independence.1 hX).1
  have h_loc_20337 : ∀ i, siegel_uniformization_1 (PositiveCartanMatrix i) := (joint_iff_marginals_and_independence.1 hWs).1
  have hY : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.top := (h_le_8100 none).1.trans (relative_differential_parameter_le_top E (h_le_8100 none))
  have h_ne_159 : E.RelativeDifferentialPointData m r₁ E.top := NumberFieldMeasure_10.relative_differential_point_data_of_bounds E hr₁ hY
  have h_loc_17902 : E.RelativeDifferentialPointData m (E.lie_word_functional_of_graph_condition f + E.lie_word_functional_of_graph_condition f') E.top := NumberFieldMeasure_10.relative_differential_point_data_of_bounds E h_le_4256 hY
  have h_ne_13 : SmallRangeSequence E.w E.sc m E.top := valuation_test_element E (hE.mono (by omega)) m r₁ E.top hm1 h_loc_17113 hmn hr₁ h_ne_159
  have hτ := E.sc.tau_pos
  have h_loc_14888 : ∀ i, thi_100 (fun o => E.exists_residue_specialization r₁ (X i) o ≠ E.exists_residue_specialization r₁ (sequence_index_bound i) o) ≤ E.sc.τ / 32 := fun i =>
    le_trans (le_of_eq (FiniteMeasureModels.frame_matrix_congr fun o => ne_comm)) (h_le_4758 i)
  have h_loc_22131 : ∀ i, thi_100 (fun o => E.exists_residue_specialization r₁ (W i) o ≠ E.exists_residue_specialization r₁ (PositiveCartanMatrix i) o) ≤ E.sc.τ / 8 := by
    intro i
    have hei_109 : thi_100 (fun o => E.exists_residue_specialization r₁ (W i) o ≠ E.matrix_prime_power_coordinates G r₁ X i o) ≤ E.sc.τ / 16 :=
      le_trans (Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono fun o ho h' =>
        ho (residue_specialization_coordinate E G (r := r₀) (r' := r₁) (min_le_left _ _) (W i) X i o h')) (hres i)
    have h_loc_21243 : thi_100 (fun o => E.matrix_prime_power_coordinates G r₁ X i o ≠ E.matrix_prime_power_coordinates G r₁ sequence_index_bound i o) ≤ E.sc.τ / 16 := by
      refine le_trans (Ari_102.PrimeLocalAnalysis.ResidueSums.measure_le_add_of_cover (B := fun o => E.exists_residue_specialization r₁ (X i) o ≠ E.exists_residue_specialization r₁ (sequence_index_bound i) o)
        (C := fun o => E.exists_residue_specialization r₁ (X none) o ≠ E.exists_residue_specialization r₁ (sequence_index_bound none) o) fun o h1 h2 => ?_) ?_
      · push_neg at h1 h2
        refine not_not.2 (residue_specialization_matrix E G r₁ X sequence_index_bound i o fun j hj => ?_)
        rcases nonzero_entry_index hG i j hj with rfl | rfl
        · exact h1
        · exact h2
      · linarith [h_loc_14888 i, h_loc_14888 none]
    have hWr : ∀ o, E.exists_residue_specialization r₁ (PositiveCartanMatrix i) o = E.matrix_prime_power_coordinates G r₁ sequence_index_bound i o := fun o => by rw [h_loc_15565 r₁ hr₁ i]
    refine le_trans (Ari_102.PrimeLocalAnalysis.ResidueSums.measure_le_add_of_cover
      (B := fun o => E.exists_residue_specialization r₁ (W i) o ≠ E.matrix_prime_power_coordinates G r₁ X i o)
      (C := fun o => E.matrix_prime_power_coordinates G r₁ X i o ≠ E.matrix_prime_power_coordinates G r₁ sequence_index_bound i o) fun o h1 h2 => ?_) ?_
    · push_neg at h1 h2
      push_neg
      rw [hWr o, h1, h2]
    · linarith
  have h_loc_12686 : ∀ i, E.EncodingSizeBounds m (a i) E.top := fun i => ⟨hm1, hmn, h_loc_17113, (hFa i).2.2.2.1, h_ne_13⟩
  have h_loc_23283 : ∀ i, E.EncodingSizeBounds m (c i) E.top := fun i => ⟨hm1, hmn, h_loc_17113, (hFc i).2.2.2.1, h_ne_13⟩
  have exists_normalized_moment_derivative := hM E (hE.mono (by omega)) m r₁ a q (fun _ => E.top) X sequence_index_bound hι hFa h_loc_12686
    (fun i => h_mem_1440 f hf h_le_8631 (a i) (hFa i).2.2.2.1 (hale i)) h_loc_9526 (fun _ => h_ne_159) hX hXs
    (fun i => le_trans (le_of_eq (FiniteMeasureModels.frame_matrix_congr fun o => Iff.rfl)) ((h_loc_14888 i).trans (by linarith)))
  have has_deriv_at_linear_mul_difference := hM E (hE.mono (by omega)) m r₁ c q' (fun _ => E.top) W PositiveCartanMatrix hι hFc h_loc_23283
    (fun i => h_mem_1440 f' hf' h_le_6196 (c i) (hFc i).2.2.2.1 (hcle i)) h_loc_3808 (fun _ => h_ne_159) hW hWs h_loc_22131
  have ho := hO E (hE.mono (by omega)) m f f' a c G (fun _ => E.top) (fun _ => E.top) sequence_index_bound PositiveCartanMatrix hG hι hm1 h_loc_17113 hmn hf hf'
    hap h_le_3987 h_loc_12686 h_loc_23283 hale hcle (fun _ => h_loc_17902) (fun _ => h_loc_17902) hXs hWs (fun i => by
      rw [FiniteMeasureModels.measure_eq_zero_of_forall_not fun o h' => h' (by rw [h_loc_15565 _ h_le_4256 i])]
      positivity)
  have hn1 := hN E (hE.mono (by omega)) m a q X hFa h_loc_15161
  have hn2 := hN E (hE.mono (by omega)) m c (fun _ => E.top) PositiveCartanMatrix h_loc_23283 h_loc_20337
  exact integral_height_comparison E hι _ _ _ _ exists_normalized_moment_derivative has_deriv_at_linear_mul_difference hn1 hn2 ho

theorem arithmetic_parameter_bound_2 (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r₀ q : ℕ) [NeZero q] (v : PrimeSumParameters_1 L) (f : PolynomialListBounds L) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (n : E.S.X), 1 ≤ m →
      (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r₀ : ℝ) ≤ E.Z ^ 3 → (∀ τ j, f τ j ≤ m) → galois_weight_type.power_series_evaluation_condition E.g m (E.frame_vanishing_and_independence v) →
      (∀ τ j μ, E.frame_vanishing_and_independence v τ j μ ≤ E.exists_multiple_of_eigenvalue_mem f τ j μ) → (∀ V, E.conjugate_index_1 f V ≤ r₀) → SmallRangeSequence E.w E.sc m q →
      E.RelativeDifferentialPointData m r₀ q → siegel_uniformization_1 X → E.S.compact_chart_density_gluing n = 0 → dist n ProjectiveKobayashiChain.o ≤ E.A * E.Z ^ 2 →
      ∑ V ∈ E.configuration_weight_sum, E.S.b (E.ℛ.pow_100 (E.frame_vanishing_and_independence (E.transform_prime_data v V)) q X) n - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.pow_100 (E.frame_vanishing_and_independence v) q X) n := by
  classical
  intro k
  obtain ⟨k', c₁, hG⟩ := NumberFieldMeasure_10.bilinear_vanishes_of_weight_pairing_zero (L := L) (k + 3)
  obtain ⟨c₂, hO⟩ := galois_weight_matrix_estimate hH 0 k'
  refine ⟨c₁ + c₂ + k + 8, fun E hE m r₀ q _ v f X n hm1 h_loc_17113 hmn hr hf wed_100 hvf polynomial_criterion_of_level_bounds hadm h_le_8100 hX hn hdn => ?_⟩
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : 0 < E.Z := by linarith
  have hcR : k + 8 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega : c₁ + c₂ + k + 8 ≠ 0)) hE.2.1
  have hβ : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := E.log_terms_le_fractional_powers.1.2.2.2.1
  have h_le_1699 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) hβ
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  set δ := E.g.β * (E.Z ^ (k + 3))⁻¹ with hδ
  have analytic_polynomial_condition_of_special_linear : E.S.b 0 n = 0 := by
    have h := E.S.exists_alg_closed_valuation_extension.bound_smul (0 : ℝ≥0) 0 (0 : E.w.W.M.F) n
    rw [Mri_100.scalar_action_zero, MetricCone.nnreal_zero_smul] at h
    simpa using h
  have h_loc_23581 : E.Z ^ 3 / 4 ≤ E.Z ^ 3 / 2 := by have := pow_pos h_diff 3; linarith
  have step : ∀ (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (V : (L ≃ₐ[ℚ] L) × ℕ), V ∉ A →
      E.S.b (E.ℛ.pow_100 (E.frame_vanishing_and_independence (NumberFieldMeasure_10.restrict_galois_prime_data E v A)) q X) n +
          E.S.b (E.ℛ.pow_100 (E.frame_vanishing_and_independence (E.transform_prime_data v V)) q X) n - 2 * δ ≤
        E.S.b (E.ℛ.pow_100 (E.frame_vanishing_and_independence (NumberFieldMeasure_10.restrict_galois_prime_data E v (insert V A))) q X) n := by
    intro A V hV
    have h_loc_10289 : galois_weight_type.power_series_evaluation_condition E.g m (E.frame_vanishing_and_independence (E.transform_prime_data v V)) := by
      rw [← NumberFieldMeasure_10.restrict_singleton_1]; exact NumberFieldMeasure_10.series_condition_restrict E wed_100 _
    have h_le_3908 : ∀ τ j μ', E.frame_vanishing_and_independence (E.transform_prime_data v V) τ j μ' ≤ E.exists_multiple_of_eigenvalue_mem (NumberFieldMeasure_10.transform_polynomial_list E f V) τ j μ' :=
      fun τ j μ' => by
        rw [← NumberFieldMeasure_10.restrict_singleton_1]; exact NumberFieldMeasure_10.restricted_polynomial_bound E hvf {V} τ j μ'
    have h_loc_22234 : galois_weight_type.power_series_evaluation_condition E.g m (E.frame_vanishing_and_independence (NumberFieldMeasure_10.restrict_galois_prime_data E v A) + E.frame_vanishing_and_independence (E.transform_prime_data v V)) := by
      rw [← NumberFieldMeasure_10.galois_prime_data_add_bound E v hV]; exact NumberFieldMeasure_10.series_condition_restrict E wed_100 _
    rw [NumberFieldMeasure_10.galois_prime_data_add_bound E v hV]
    set a := E.frame_vanishing_and_independence (NumberFieldMeasure_10.restrict_galois_prime_data E v A)
    set b := E.frame_vanishing_and_independence (E.transform_prime_data v V)
    have h_loc_13717 : galois_weight_type.power_series_evaluation_condition E.g m a := NumberFieldMeasure_10.series_condition_restrict E wed_100 A
    have h_loc_17878 : galois_weight_type.power_series_evaluation_condition E.g m b := h_loc_10289
    have hFa : E.EncodingSizeBounds m a q := ⟨hm1, hmn, h_loc_17113, h_loc_13717, hadm⟩
    have h_ne_zero_193 : E.EncodingSizeBounds m b q := ⟨hm1, hmn, h_loc_17113, h_loc_17878, hadm⟩
    have h_le_8298 : ∀ τ j, NumberFieldMeasure_10.restrict_polynomial_bounds E f A τ j ≤ m := fun τ j => (restrict_polynomial_bounds_le E f A τ j).trans (hf τ j)
    have h_subset_68 : ∀ τ j, NumberFieldMeasure_10.transform_polynomial_list E f V τ j ≤ m := fun τ j => (restrict_polynomial_bounds_le E f {V} τ j).trans (hf τ j)
    have htA := NumberFieldMeasure_10.lifting_degree_decomposition E h_loc_17113 h_le_8298
    have htV := NumberFieldMeasure_10.lifting_degree_decomposition E h_loc_17113 h_subset_68
    have h_le_3987 : ((E.lie_word_functional_of_graph_condition (NumberFieldMeasure_10.restrict_polynomial_bounds E f A) + E.lie_word_functional_of_graph_condition (NumberFieldMeasure_10.transform_polynomial_list E f V) : ℕ) : ℝ) ≤ E.Z ^ 3 := by
      push_cast; linarith
    have h_le_5597 : ∀ W, E.conjugate_index_1 (NumberFieldMeasure_10.restrict_polynomial_bounds E f A) W ≤ r₀ := fun W =>
      le_trans (Finset.sum_le_sum fun x _ => restrict_polynomial_bounds_le E f A x.1 x.2) (polynomial_criterion_of_level_bounds W)
    have h_le_520 : ∀ W, E.conjugate_index_1 (NumberFieldMeasure_10.transform_polynomial_list E f V) W ≤ r₀ := fun W =>
      le_trans (Finset.sum_le_sum fun x _ => restrict_polynomial_bounds_le E f {V} x.1 x.2) (polynomial_criterion_of_level_bounds W)
    have blo_104 : E.coordinate_extension_condition (fun _ : Option Empty => X) := by
      let e : mem_of_coordinate_extension E.w.D q ≃ (Option Empty → mem_of_coordinate_extension E.w.D q) :=
        { toFun := fun x _ => x, invFun := fun g => g none, left_inv := fun _ => rfl,
          right_inv := fun g => funext fun i => by cases i with | none => rfl | some e => exact e.elim }
      exact FiniteMeasureModels.siegel_uniformization_comp_equiv hX e
    have hs : ∀ c : galois_weight_type L, E.residue_family_element (fun _ : Option Empty => c) (fun _ => q) (fun _ => X) = E.ℛ.pow_100 c q X := by
      intro c
      simp [residue_family_element, prime_power_fiber_scaling_finset_sum]
    have h_loc_14558 := hO E (hE.mono (by omega)) (μ := Empty) m r₀ (NumberFieldMeasure_10.restrict_polynomial_bounds E f A) (NumberFieldMeasure_10.transform_polynomial_list E f V)
      (fun _ => a) (fun _ => b) 1 (fun _ => q) (fun _ => q) (fun _ => X) (fun _ => X) (Or.inl rfl) (by simp)
      hm1 h_loc_17113 hmn h_le_8298 h_subset_68 (NumberFieldMeasure_10.restrict_polynomial_bounds_compatible E f f hV) h_le_3987 h_le_5597 h_le_520 (fun _ => hFa) (fun _ => h_ne_zero_193)
      (fun _ => NumberFieldMeasure_10.restricted_polynomial_bound E hvf A)
      (fun _ => h_le_3908)
      (fun _ => h_le_8100) (fun _ => h_le_8100) blo_104 blo_104 (fun i => by
        rw [FiniteMeasureModels.measure_eq_zero_of_forall_not fun ω h' => h' (residue_specialization_singleton E r₀ X i ω).symm]
        have := E.sc.tau_pos
        positivity)
    rw [hs, hs] at h_loc_14558
    have h_loc_4271 := hG E (hE.mono (by omega)) m q a b X n hFa h_ne_zero_193 hX
      (NumberFieldMeasure_10.transformed_frame_vanishes E m v hV) h_loc_14558 hn hdn
    have h_mem_922 : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a := ⟨hm1, hmn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_loc_13717⟩
    have h_loc_10791 : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m b := ⟨hm1, hmn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_loc_17878⟩
    have h_loc_12870 : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (a + b) := by
      exact ⟨hm1, hmn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_loc_22234⟩
    have hd := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.coordinate_extension_uniformization_2 E.ℛ (by omega) h_mem_922 h_loc_10791 h_loc_12870 hadm hX
    have hlip := com_125.PrimeBoundParameters.valuation_distance_product_bound E.S.exists_alg_closed_valuation_extension (E.ℛ.pow_100 (a + b) q X)
      (E.ℛ.pow_100 a q X ⊞₂ E.ℛ.pow_100 b q X) hn
    have h_mem_2130 : dist (E.ℛ.pow_100 (a + b) q X).exists_maximal_ideal_of_valuation (E.ℛ.pow_100 a q X ⊞₂ E.ℛ.pow_100 b q X).exists_maximal_ideal_of_valuation ≤ E.sc.e * E.sc.T ^ 2 :=
      le_trans (Ari_102.Mri_100.dist_normalize_le_of_zero E.S.exists_alg_closed_valuation_extension.pairing_singleton_eq_integral _ _) hd
    have h_le_6431 : dist n ProjectiveKobayashiChain.o ≤ E.g.β * E.Z ^ 3 := by
      rw [hA] at hdn; calc dist n ProjectiveKobayashiChain.o ≤ E.g.β * E.Z * E.Z ^ 2 := hdn
        _ = E.g.β * E.Z ^ 3 := by ring
    have h_loc_18716 : E.sc.e * E.sc.T ^ 2 * (E.g.β * E.Z ^ 3) ≤ δ := scale_error_le_inverse_power E k hcR hZT
    have h_loc_19254 : |E.S.b (E.ℛ.pow_100 (a + b) q X) n - E.S.b (E.ℛ.pow_100 a q X ⊞₂ E.ℛ.pow_100 b q X) n| ≤
        dist (E.ℛ.pow_100 (a + b) q X).exists_maximal_ideal_of_valuation (E.ℛ.pow_100 a q X ⊞₂ E.ℛ.pow_100 b q X).exists_maximal_ideal_of_valuation * dist n ProjectiveKobayashiChain.o := hlip
    have exc_100 : E.S.b (E.ℛ.pow_100 a q X ⊞₂ E.ℛ.pow_100 b q X) n - δ ≤ E.S.b (E.ℛ.pow_100 (a + b) q X) n := by
      have h1 := (abs_le.1 h_loc_19254).1
      have h2 : dist (E.ℛ.pow_100 (a + b) q X).exists_maximal_ideal_of_valuation (E.ℛ.pow_100 a q X ⊞₂ E.ℛ.pow_100 b q X).exists_maximal_ideal_of_valuation * dist n ProjectiveKobayashiChain.o ≤ δ :=
        le_trans (mul_le_mul h_mem_2130 h_le_6431 dist_nonneg (mul_nonneg E.sc.ramification_index_pos.le (by positivity))) h_loc_18716
      linarith
    linarith
  have key : ∀ A : Finset ((L ≃ₐ[ℚ] L) × ℕ),
      ∑ V ∈ A, E.S.b (E.ℛ.pow_100 (E.frame_vanishing_and_independence (E.transform_prime_data v V)) q X) n - A.card * (2 * δ) ≤
        E.S.b (E.ℛ.pow_100 (E.frame_vanishing_and_independence (NumberFieldMeasure_10.restrict_galois_prime_data E v A)) q X) n := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      have h0 : E.frame_vanishing_and_independence (NumberFieldMeasure_10.restrict_galois_prime_data E v ∅) = 0 := by
        funext τ k μ
        simp [frame_vanishing_and_independence, NumberFieldMeasure_10.restrict_galois_prime_data]
      rw [h0, E.ℛ.zero, analytic_polynomial_condition_of_special_linear]
      simp
    | insert V A hV ih =>
      rw [Finset.sum_insert hV, Finset.card_insert_of_notMem hV]
      have := step A V hV
      push_cast
      linarith
  have hk := key E.configuration_weight_sum
  rw [NumberFieldMeasure_10.frame_data_eq_vanishing] at hk
  have hfin : (E.configuration_weight_sum.card : ℝ) * (2 * δ) ≤ E.g.β * (E.Z ^ k)⁻¹ := card_weighted_error_le E k h_le_1699
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
