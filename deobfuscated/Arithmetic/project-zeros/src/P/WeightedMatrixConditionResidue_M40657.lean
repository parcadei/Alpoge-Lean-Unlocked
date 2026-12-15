module

public import P.DistLeOfRareResidueError_M97387
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.NormalizeEqSelfOfZero_M27767
public import P.LocalDefectBound_M63302
public import P.ConePairingEq_M89077
public import P.AverageDistanceRelativeBound_M14894
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
public import P.PreservedUnderNonnegShift_M98724
public import P.WeightedMatrixConditionResidue_M82141
public import P.FractionRingProductCriterion_M90821
public import P.WeightedMatrixCompatibility_M28692
public import P.DisjointFiltrationList_M94274
public import P.BoundedParameterSetOfLoc_M68071
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantResidueModel
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} {p : PadicComplexValuation L}
  (S : EquivariantResidueModel h c p)

theorem local_derivation_defect_eq_zero {u u' y : h.W.M.F} (hu : Quantitative_1.satisfies_masked_bounds h u) (hu' : Quantitative_1.satisfies_masked_bounds h u') (h_loc_8599 : Mri_100.compatible_ring_filtrations u u')
    (hk : Mri_100.weighted_witt_matrix_condition u u' y) (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) : com_125.local_derivation_defect S.exists_alg_closed_valuation_extension u y = 0 := by
  have hu0 := Quantitative_1.satisfies_masked_bounds.projection_eq_zero_of_galois hu
  have h_ne_zero_415 := Quantitative_1.satisfies_masked_bounds.projection_eq_zero_of_galois hu'
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨x', hx', rfl⟩ := hu'
  have hl := S.line x x' hx hx' h_loc_8599 (S.exists_fixed_tripotent_of_idempotent y) (S.exists_alg_closed_valuation_extension.filtration_projection_properties y y).2.1
  have evr_100 := (S.exists_alg_closed_valuation_extension.pairing_le_and_dist_sq_le (h.W.F x) y).1
  have blm_100 := (S.exists_alg_closed_valuation_extension.pairing_le_and_dist_sq_le (h.W.F x') y).1
  rw [com_125.normalize_eq_self_of_zero hu0, com_125.normalize_eq_self_of_zero hy] at evr_100
  rw [com_125.normalize_eq_self_of_zero h_ne_zero_415, com_125.normalize_eq_self_of_zero hy] at blm_100
  have matrix_comparison_of_local_data := (h_loc_8599.filtration_split_iff y).1 hk
  rw [matrix_family_pairing_comm y, matrix_family_pairing_comm y] at matrix_comparison_of_local_data
  unfold com_125.local_derivation_defect
  linarith

theorem masked_pair_compatibility {u u' : h.W.M.F} (hu : Quantitative_1.satisfies_masked_bounds h u) (hu' : Quantitative_1.satisfies_masked_bounds h u') (h_loc_8599 : Mri_100.compatible_ring_filtrations u u') :
    Mri_100.compatible_ring_filtrations (S.dist_le_of_rare_residue_error u) (S.dist_le_of_rare_residue_error u') := by
  exact GlobalMeasure_1.masked_pair_compatibility S hu hu' h_loc_8599

theorem weighted_matrix_condition_residue_1 {u u' y : h.W.M.F} (hu : Quantitative_1.satisfies_masked_bounds h u) (hu' : Quantitative_1.satisfies_masked_bounds h u') (h_loc_8599 : Mri_100.compatible_ring_filtrations u u')
    (hk : Mri_100.weighted_witt_matrix_condition u u' y) :
    Mri_100.weighted_witt_matrix_condition (S.dist_le_of_rare_residue_error u) (S.dist_le_of_rare_residue_error u') (S.dist_le_of_rare_residue_error y) ∧ matrix_family_bilinear_form (S.dist_le_of_rare_residue_error y) (S.dist_le_of_rare_residue_error u) = matrix_family_bilinear_form y u ∧
      S.dist_le_of_rare_residue_error (y ⊞₂ u) = S.dist_le_of_rare_residue_error y ⊞₂ S.dist_le_of_rare_residue_error u := by
  exact GlobalMeasure_1.weighted_matrix_condition_residue_1 S hu hu' h_loc_8599 hk

theorem compatible_pair_smul_generators (matrix_reindex_condition : FilteredNilpotentGenerators) (t : ℝ≥0) : Mri_100.compatible_ring_filtrations (S.dist_le_of_rare_residue_error (t • matrix_reindex_condition.top h.W)) (S.dist_le_of_rare_residue_error (t • matrix_reindex_condition.exi_106 h.W)) := by
  have hg : admissible_permutation matrix_reindex_condition.g.1 := matrix_reindex_condition.g.2
  have hT : Quantitative_1.satisfies_masked_bounds h (matrix_reindex_condition.top h.W) := by
    rw [FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement (W := h.W)]
    have hp := eventual_residue_model_of_local (FiniteMeasureModels.loc_finite_coordinate_projection matrix_reindex_condition.I)
    exact ⟨(configuration_space.F (Setoid.ker (fin_110 matrix_reindex_condition.I))).move matrix_reindex_condition.g.1, hp.move hg, (h.W.configuration_map_equivariant matrix_reindex_condition.g hp).symm⟩
  exact GlobalMeasure_1.masked_pair_compatibility S (Quantitative_1.satisfies_masked_bounds.smul hT t) (Quantitative_1.satisfies_masked_bounds.smul (Quantitative_1.filtered_generators_condition matrix_reindex_condition) t)
    ((FilteredNilpotentGenerators.adj_100 (W := h.W) matrix_reindex_condition).smul t)

theorem filtered_generator_character_sum {κ : Type} (s : Finset κ) (g : configuration_permutation_subgroup prime_measure_index) (I : κ → Finset prime_measure_index)
    (hI : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j)) (t : κ → ℝ≥0) :
    Mri_100.compatible_ring_filtrations (S.dist_le_of_rare_residue_error (prime_power_fiber_scaling_finset_sum s fun i => t i • (FilteredNilpotentGenerators.mk g (I i)).top h.W))
      (S.dist_le_of_rare_residue_error (prime_power_fiber_scaling_finset_sum s fun i => t i • (FilteredNilpotentGenerators.mk g (I i)).exi_106 h.W)) := by
  classical
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have hdis : ∀ i ∈ s.toList, ∀ j ∈ s.toList, i ≠ j → Disjoint (I i) (I j) := fun i hi j hj hij =>
    hI i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj) hij
  have h_loc_17082 : ∀ J : Finset prime_measure_index, (configuration_space.F (exists_integral_tuple_of_valuation_bound J)).EventualResidueModel := fun J => by
    have := eventual_residue_model_of_local (FiniteMeasureModels.loc_finite_coordinate_projection J)
    rwa [ker_finite_coordinate_projection] at this
  have hT : ∀ i ∈ s.toList, (com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolumes_1.NumberFieldMeasureBounds.rescale_prime_configuration (t i) (configuration_space.F (exists_integral_tuple_of_valuation_bound (I i)))).EventualResidueModel ∧
      (com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolumes_1.NumberFieldMeasureBounds.rescale_prime_configuration (t i) (configuration_space.F (exists_integral_tuple_of_valuation_bound (I i)))).FiniteLeftContinuousFiltration (I i) := fun i _ =>
    com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolumes_1.NumberFieldMeasureBounds.rescale_prime_configuration_spec (t i) (h_loc_17082 (I i)) (configuration_space.filtration_of_evaluation_condition le_rfl)
  have hN : ∀ i ∈ s.toList, (com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolumes_1.NumberFieldMeasureBounds.rescale_prime_configuration (t i) (configuration_space.finite_family_element ⊤ (I i))).EventualResidueModel ∧
      (com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolumes_1.NumberFieldMeasureBounds.rescale_prime_configuration (t i) (configuration_space.finite_family_element ⊤ (I i))).FiniteLeftContinuousFiltration (I i) := fun i _ =>
    com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolumes_1.NumberFieldMeasureBounds.rescale_prime_configuration_spec (t i) (eventual_residue_model_top (I i)) (configuration_space.finite_filtration_of_relation le_top)
  have h_loc_15320 := com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolumes_1.NumberFieldMeasureBounds.disjoint_filtration_list h.W I s.toList _ hnd hdis hT
  have finite_sequence_average := com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolumes_1.NumberFieldMeasureBounds.disjoint_filtration_list h.W I s.toList _ hnd hdis hN
  have eT : (prime_power_fiber_scaling_finset_sum s fun i => t i • (FilteredNilpotentGenerators.mk g (I i)).top h.W) =
      g • h.W.F (configuration_space.combine_configurations (s.toList.map fun i => com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolumes_1.NumberFieldMeasureBounds.rescale_prime_configuration (t i) (configuration_space.F (exists_integral_tuple_of_valuation_bound (I i))))) := by
    unfold prime_power_fiber_scaling_finset_sum
    rw [show (fun i => t i • (FilteredNilpotentGenerators.mk g (I i)).top h.W) =
        fun i => g • h.W.F (com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolumes_1.NumberFieldMeasureBounds.rescale_prime_configuration (t i) (configuration_space.F (exists_integral_tuple_of_valuation_bound (I i)))) from
        funext fun i => com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolumes_1.NumberFieldMeasureBounds.smul_top_configuration h.W (t i) g (I i), com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolumes_1.NumberFieldMeasureBounds.foldr_box_add_smul, h_loc_15320.2.2]
  have lie_adjoint_matrix : (prime_power_fiber_scaling_finset_sum s fun i => t i • (FilteredNilpotentGenerators.mk g (I i)).exi_106 h.W) =
      g • h.W.F (configuration_space.combine_configurations (s.toList.map fun i => com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolumes_1.NumberFieldMeasureBounds.rescale_prime_configuration (t i) (configuration_space.finite_family_element ⊤ (I i)))) := by
    unfold prime_power_fiber_scaling_finset_sum
    rw [show (fun i => t i • (FilteredNilpotentGenerators.mk g (I i)).exi_106 h.W) =
        fun i => g • h.W.F (com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolumes_1.NumberFieldMeasureBounds.rescale_prime_configuration (t i) (configuration_space.finite_family_element ⊤ (I i))) from
        funext fun i => com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolumes_1.NumberFieldMeasureBounds.smul_bottom_configuration h.W (t i) g (I i), com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolumes_1.NumberFieldMeasureBounds.foldr_box_add_smul, finite_sequence_average.2.2]
  have hg : admissible_permutation g.1 := g.2
  have matrix_tuple_value : Quantitative_1.satisfies_masked_bounds h (prime_power_fiber_scaling_finset_sum s fun i => t i • (FilteredNilpotentGenerators.mk g (I i)).top h.W) := by
    rw [eT]
    exact ⟨_, h_loc_15320.1.move hg, (h.W.configuration_map_equivariant g h_loc_15320.1).symm⟩
  have residue_comparison_coordinate_transform : Quantitative_1.satisfies_masked_bounds h (prime_power_fiber_scaling_finset_sum s fun i => t i • (FilteredNilpotentGenerators.mk g (I i)).exi_106 h.W) := by
    rw [lie_adjoint_matrix]
    exact ⟨_, finite_sequence_average.1.move hg, (h.W.configuration_map_equivariant g finite_sequence_average.1).symm⟩
  have hO : Mri_100.compatible_ring_filtrations (prime_power_fiber_scaling_finset_sum s fun i => t i • (FilteredNilpotentGenerators.mk g (I i)).top h.W)
      (prime_power_fiber_scaling_finset_sum s fun i => t i • (FilteredNilpotentGenerators.mk g (I i)).exi_106 h.W) := by
    rw [eT, lie_adjoint_matrix]
    unfold Mri_100.compatible_ring_filtrations
    simp only [NormalizedMeasureAction.smul_eq_left_mul_matrix]
    rw [← NormalizedMeasureAction.action_map_add, com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolumes_1.NumberFieldMeasureBounds.disjoint_support_list_sum h.W I s.toList _ _ hnd hdis hT hN
      (fun i _ => com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolumes_1.NumberFieldMeasureBounds.rescaled_configurations_cancel h.W (t i) (I i)), NormalizedMeasureAction.eventually_bounded_scaled_displacement]
  exact GlobalMeasure_1.masked_pair_compatibility S matrix_tuple_value residue_comparison_coordinate_transform hO

theorem controlled_fiber_orthogonal {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : siegel_uniformization_1 (exi_114 Z Z')) :
    S.ControlledFiberMap (exi_114 Z Z') = S.ControlledFiberMap Z ⊞₂ S.ControlledFiberMap Z' ∧ matrix_family_bilinear_form (S.ControlledFiberMap Z) (S.ControlledFiberMap Z') = 0 := by
  obtain ⟨hU, hU', hI⟩ := uniform_pair_iff.mp int_109
  have hL : Loc Z := hU.1
  have hL' : Loc Z' := hU'.1
  obtain ⟨h_loc_15404, h_loc_19530⟩ := independent_sum_and_orthogonality (W := h.W) hI
  obtain ⟨u', hu', h_loc_8599, -, h_loc_21313⟩ := EquivariantResidueDensity.fraction_ring_product_criterion (h := h) int_109 1
  rw [one_smul] at h_loc_8599 h_loc_21313
  have hy : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition h.W Z) u' (witt_lift_matrix_condition h.W Z') :=
    h_loc_21313 _ (Quantitative_1.satisfies_masked_bounds.preserved_under_nonneg_shift (Quantitative_1.valuation_condition_of_local_1 hL')) (bounded_parameter_set_of_loc hL')
  obtain ⟨-, hip, height_bound_scaled_monomial⟩ := GlobalMeasure_1.weighted_matrix_condition_residue_1 S (Quantitative_1.valuation_condition_of_local_1 hL) hu' h_loc_8599 hy
  refine ⟨?_, ?_⟩
  · show S.dist_le_of_rare_residue_error (witt_lift_matrix_condition h.W (exi_114 Z Z')) = S.dist_le_of_rare_residue_error (witt_lift_matrix_condition h.W Z) ⊞₂ S.dist_le_of_rare_residue_error (witt_lift_matrix_condition h.W Z')
    rw [h_loc_15404, binary_sum_comm, height_bound_scaled_monomial, binary_sum_comm]
  · show matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (witt_lift_matrix_condition h.W Z)) (S.dist_le_of_rare_residue_error (witt_lift_matrix_condition h.W Z')) = 0
    rw [matrix_family_pairing_comm, hip, matrix_family_pairing_comm, h_loc_19530]

theorem controlled_bilinear_eq_entropy {Γ Δ : Type} [Fintype Γ] {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : siegel_uniformization_1 Z) (hZ' : observable_relation Z' Z) :
    matrix_family_bilinear_form (S.ControlledFiberMap Z) (S.ControlledFiberMap Z') = H Z' := by
  have hL : Loc Z := int_109.1
  have hL' : Loc Z' := hL.smooth_curve_pair_function hZ'
  have h_loc_19390 : padic_coefficient_condition (fun g : Γ => (g, ())) := by
    intro q
    rw [Fintype.card_prod, Fintype.card_unit, mul_one]
    have : Nat.card {a : Γ // (a, ()) = q} = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨q.1, Prod.ext rfl rfl⟩, fun x => Subtype.ext (congrArg Prod.fst x.2)⟩
    rw [this, one_mul]
  have hP : siegel_uniformization_1 (exi_114 Z fun _ => ()) := siegel_uniformization_1.comp int_109 h_loc_19390
  obtain ⟨u', hu', h_loc_8599, h_loc_19227, -⟩ := EquivariantResidueDensity.fraction_ring_product_criterion (h := h) hP 1
  rw [one_smul] at h_loc_8599 h_loc_19227
  have hy : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition h.W Z) u' (witt_lift_matrix_condition h.W Z') := h_loc_19227 _ ((bounded_parameter_set_of_loc hL').mono hZ')
  obtain ⟨-, hip, -⟩ := GlobalMeasure_1.weighted_matrix_condition_residue_1 S (Quantitative_1.valuation_condition_of_local_1 hL) hu' h_loc_8599 hy
  show matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (witt_lift_matrix_condition h.W Z)) (S.dist_le_of_rare_residue_error (witt_lift_matrix_condition h.W Z')) = H Z'
  rw [matrix_family_pairing_comm, hip, matrix_family_pairing_comm, pairing_eq_entropy_of_observable hL hZ']

theorem residue_pairing_le_neg {u u' : h.W.M.F} (hu : Quantitative_1.satisfies_masked_bounds h u) (hu' : Quantitative_1.satisfies_masked_bounds h u') (h_loc_8599 : Mri_100.compatible_ring_filtrations u u')
    (y : h.W.M.F) : matrix_family_bilinear_form (S.dist_le_of_rare_residue_error u) (S.dist_le_of_rare_residue_error y) ≤ -matrix_family_bilinear_form u' y := by
  exact GlobalMeasure_1.residue_pairing_le_neg S hu hu' h_loc_8599 y

theorem scaled_distance_comparison {u u' x y : h.W.M.F} (hu : Quantitative_1.satisfies_masked_bounds h u) (hu' : Quantitative_1.satisfies_masked_bounds h u') (h_loc_8599 : Mri_100.compatible_ring_filtrations u u')
    (hkx : Mri_100.weighted_witt_matrix_condition u u' x) (h_loc_646 : Mri_100.weighted_witt_matrix_condition u u' y) (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) :
    S.b y (S.exists_fixed_tripotent_of_idempotent (x ⊞₂ u)) = S.b y (S.exists_fixed_tripotent_of_idempotent x) + matrix_family_bilinear_form y u := by
  have hu0 := Quantitative_1.satisfies_masked_bounds.projection_eq_zero_of_galois hu
  have h_ne_zero_415 := Quantitative_1.satisfies_masked_bounds.projection_eq_zero_of_galois hu'
  have swap : ∀ {z : h.W.M.F}, Mri_100.weighted_witt_matrix_condition u u' z → Mri_100.weighted_witt_matrix_condition u' u z := fun hz a => by
    have := hz a
    unfold Mri_100.filtration_pair_compatible_1 at this ⊢
    linarith
  have hd : com_125.local_derivation_defect S.exists_alg_closed_valuation_extension u x = 0 := local_derivation_defect_eq_zero S hu hu' h_loc_8599 hkx hx
  have h1 := com_125.local_defect_bound S.exists_alg_closed_valuation_extension hy hx hu0
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h1
  have hk : Mri_100.weighted_witt_matrix_condition u u' (x ⊞₂ u) := h_loc_8599.weighted_matrix_condition_add_2 hkx h_loc_8599.weighted_matrix_condition_self
  have hm : (x ⊞₂ u).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.filtration_sum_projection, hx, hu0, add_zero]
  have hd' : com_125.local_derivation_defect S.exists_alg_closed_valuation_extension u' (x ⊞₂ u) = 0 := local_derivation_defect_eq_zero S hu' hu h_loc_8599.symm (swap hk) hm
  have h2 := com_125.local_defect_bound S.exists_alg_closed_valuation_extension hy hm h_ne_zero_415
  rw [hd', mul_zero, Real.sqrt_zero, mul_zero, sub_zero, h_loc_8599.double_translate_eq_self hkx] at h2
  have h_ne_zero_163 := (h_loc_8599.filtration_split_iff y).1 h_loc_646
  linarith

theorem boundary_sum_le_of_density_zero {u u' y : h.W.M.F} (hu : Quantitative_1.satisfies_masked_bounds h u) (hu' : Quantitative_1.satisfies_masked_bounds h u') (h_loc_8599 : Mri_100.compatible_ring_filtrations u u')
    (h_loc_646 : Mri_100.weighted_witt_matrix_condition u u' y) (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (n : S.X) (hn : S.compact_chart_density_gluing n = 0) :
    S.b y n + S.b u n ≤ S.b (y ⊞₂ u) n := by
  have hu0 := Quantitative_1.satisfies_masked_bounds.projection_eq_zero_of_galois hu
  have hsy : ∀ r : ℝ≥0, (r • y).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun r => by rw [Mri_100.residue_weight_eq_succ, hy, mul_zero]
  have finite_family_of_valuation_bound : ∀ r : ℝ≥0, (r • u).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun r => by rw [Mri_100.residue_weight_eq_succ, hu0, mul_zero]
  have h_ne_zero_163 := (h_loc_8599.filtration_split_iff y).1 h_loc_646
  have h_le_3296 : ∀ r : ℝ≥0, Mri_100.weighted_witt_matrix_condition u u' (r • y) := fun r =>
    (h_loc_8599.filtration_split_iff _).2 (by rw [bilinear_form_smul_left, bilinear_form_smul_left, ← mul_add, h_ne_zero_163, mul_zero])
  have d1 : ∀ r : ℝ≥0, com_125.local_derivation_defect S.exists_alg_closed_valuation_extension u (r • y) = 0 := fun r =>
    local_derivation_defect_eq_zero S hu hu' h_loc_8599 (h_le_3296 r) (hsy r)
  have homogeneous_directional_derivative_smul : ∀ (a : ℝ≥0) (w z : h.W.M.F), com_125.local_derivation_defect S.exists_alg_closed_valuation_extension (a • w) z = a * com_125.local_derivation_defect S.exists_alg_closed_valuation_extension w z := by
    intro a w z
    unfold com_125.local_derivation_defect
    have e := S.exists_alg_closed_valuation_extension.bound_smul a 0 w (S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z)
    rw [Mri_100.scalar_action_zero] at e
    rw [e, bilinear_form_smul_left]
    ring
  have d2 : ∀ r : ℝ≥0, com_125.local_derivation_defect S.exists_alg_closed_valuation_extension y (r • u) = 0 := by
    intro r
    refine le_antisymm ?_ (com_125.local_derivation_defect_nonneg S.exists_alg_closed_valuation_extension hy (finite_family_of_valuation_bound r))
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hq : 0 < ε / (isi_100 y ^ 2 + 1) := by positivity
    set r' : ℝ≥0 := ⟨ε / (isi_100 y ^ 2 + 1), hq.le⟩ with h_arg_1324
    have hr' : 0 < r' := hq
    have he : com_125.local_derivation_defect S.exists_alg_closed_valuation_extension (r • u) (r' • y) ≤ 0 := by rw [homogeneous_directional_derivative_smul, d1, mul_zero]
    have hlo_119 := local_derivation_defect_le_1 S.exists_alg_closed_valuation_extension (finite_family_of_valuation_bound r) hy hr' he
    have h_loc_8835 : (r' : ℝ) = ε / (isi_100 y ^ 2 + 1) := rfl
    have hb : (r' : ℝ) * isi_100 y ^ 2 / 2 ≤ ε := by
      rw [h_loc_8835, div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (isi_100 y)]
    rw [zero_mul, zero_add] at hlo_119
    linarith
  show S.exists_alg_closed_valuation_extension.b y n + S.exists_alg_closed_valuation_extension.b u n ≤ S.exists_alg_closed_valuation_extension.b (y ⊞₂ u) n
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hD := sq_nonneg (dist n ProjectiveKobayashiChain.o)
  have hq : 0 < dist n ProjectiveKobayashiChain.o ^ 2 / (2 * ε) + 1 := by positivity
  set t : ℝ≥0 := ⟨dist n ProjectiveKobayashiChain.o ^ 2 / (2 * ε) + 1, hq.le⟩ with h_arg_10601
  have ht : 0 < t := hq
  have htv : (t : ℝ) = dist n ProjectiveKobayashiChain.o ^ 2 / (2 * ε) + 1 := rfl
  have hs := sector_1 S.exists_alg_closed_valuation_extension hy hu0 n hn ht
  simp only [homogeneous_directional_derivative_smul, d1, d2, mul_zero, add_zero, zero_div, Real.sqrt_zero, sub_zero] at hs
  have hb : dist n ProjectiveKobayashiChain.o ^ 2 / (2 * (t : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity), htv]
    have : dist n ProjectiveKobayashiChain.o ^ 2 / (2 * ε) * (2 * ε) = dist n ProjectiveKobayashiChain.o ^ 2 := by field_simp
    nlinarith
  exact le_trans (sub_le_iff_le_add.mp hs) (add_le_add le_rfl hb)

theorem weighted_matrix_compatibility_2 {u u' u'' α β β' : h.W.M.F} (hu : Quantitative_1.satisfies_masked_bounds h u) (hu' : Quantitative_1.satisfies_masked_bounds h u')
    (hu'' : Quantitative_1.satisfies_masked_bounds h u'') (h_loc_339 : Mri_100.compatible_ring_filtrations u u') (h_arg_14102 : Mri_100.compatible_ring_filtrations u u'') (hα : Mri_100.weighted_witt_matrix_condition u u' α)
    (hβ' : Mri_100.weighted_witt_matrix_condition u u' β') (hβ : Mri_100.weighted_witt_matrix_condition u u'' β) {o : ℝ} (hd : dist (β ⊞₂ u) (β' ⊞₂ u) ≤ o) :
    matrix_family_bilinear_form (S.dist_le_of_rare_residue_error α) (S.dist_le_of_rare_residue_error β) ≤ matrix_family_bilinear_form (S.dist_le_of_rare_residue_error α) (S.dist_le_of_rare_residue_error β') + isi_100 α * o := by
  exact GaloisExtensionBounds.weighted_matrix_compatibility_2 S hu hu' hu'' h_loc_339 h_arg_14102 hα hβ' hβ hd

theorem fraction_ring_product_criterion {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : siegel_uniformization_1 (exi_114 Z Z'))
    (t : ℝ≥0) : ∃ u' : h.W.M.F, Quantitative_1.satisfies_masked_bounds h u' ∧ Mri_100.compatible_ring_filtrations (t • witt_lift_matrix_condition h.W Z) u' ∧
      (∀ y : h.W.M.F, bou_100 Z y → Mri_100.weighted_witt_matrix_condition (t • witt_lift_matrix_condition h.W Z) u' y) ∧
      ∀ y : h.W.M.F, mem_polar_cone_1 y → bou_100 Z' y → Mri_100.weighted_witt_matrix_condition (t • witt_lift_matrix_condition h.W Z) u' y := by
  exact EquivariantResidueDensity.fraction_ring_product_criterion int_109 t

end ExtendedRiemannHypothesis_1.EquivariantResidueModel
