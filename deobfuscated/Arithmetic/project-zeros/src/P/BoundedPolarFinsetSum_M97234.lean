module

public import P.WeightSequenceData_M83083
public import P.WeightedMatrixConditionResidue_M40657
public import P.ZeroBoundedAndMemPolar_M79256
public import P.EqZeroOfDerivationRelation_M34779
public import P.PreservedUnderNonnegShift_M98724
public import P.PolarConeSmulAdd_M19620
public import P.NormalizeEqSelfOfZero_M27767
public import P.FlatConditionTranspose_M03472
public import P.BoundedParameterSetOfLoc_M68071
public import P.DisjointAverageNormDistBounds_M28661
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.ObservableRelationPrimePowerZeroOne_M72875
public import P.PrimePowerLiftConditionReindex_M74183
public import P.EntropyLeOfObservable_M67268
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_6
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace WittIndexSets

theorem bounded_polar_finset_sum (E : BlowupSequenceOpenCover L) {Γ σ : Type} (Z : characteristic_locus → Γ) (s : Finset σ) (u : σ → E.w.W.M.F)
    (hu : ∀ i, Ari_102.PrimeLocalAnalysis.bou_100 Z (u i) ∧ mem_polar_cone_1 (u i)) :
    Ari_102.PrimeLocalAnalysis.bou_100 Z (prime_power_fiber_scaling_finset_sum s u) ∧ mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum s u) := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [Ari_102.PrimeLocalAnalysis.smul_finset_sum_character_1]
    exact congrArg (prime_power_fiber_scaling_finset_sum s) (funext fun i => (hu i).1 g hg)
  · unfold prime_power_fiber_scaling_finset_sum
    generalize s.toList = l
    induction l with
    | nil => exact (com_125.Field.Quantitative_1.NumberFieldMeasure_1.zero_bounded_and_mem_polar E.w.toMaskedCoefficientBounds Z).2
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact (com_125.Field.Ext.polar_cone_smul_add E.w.toMaskedCoefficientBounds.toExt).2.1 _ _ (hu i).2 ih

theorem scaled_coordinate_measure_bounded (E : BlowupSequenceOpenCover L) (σ : ℕ → ℝ) (r : ℕ) {q : ℕ} (X : characteristic_locus → mem_of_coordinate_extension E.w.D q)
    (hres : ∀ j, Loc (E.exists_residue_specialization (j + 1) X) ∧ observable_relation (E.exists_residue_specialization (j + 1) X) X) :
    (E.scaled_coordinate_measure σ r X).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ Ari_102.PrimeLocalAnalysis.bou_100 X (E.scaled_coordinate_measure σ r X) ∧ mem_polar_cone_1 (E.scaled_coordinate_measure σ r X) := by
  have hpp : ∀ j, com_125.Field.Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds ((σ j - σ (j + 1)).toNNReal • witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (j + 1) X)) :=
    fun j => (com_125.Field.Quantitative_1.valuation_condition_of_local_1 (hres j).1).smul _
  refine ⟨?_, bounded_polar_finset_sum E X _ _ fun j => ⟨?_, (hpp j).preserved_under_nonneg_shift⟩⟩
  · unfold BlowupSequenceOpenCover.scaled_coordinate_measure
    rw [com_125.Field.Quantitative_1.projection_weighted_sum_eq_zero]
    exact Finset.sum_eq_zero fun j _ => (hpp j).projection_eq_zero_of_galois
  · intro g hg
    rw [smul_comm g, ((Ari_102.PrimeLocalAnalysis.bounded_parameter_set_of_loc (hres j).1).mono (hres j).2) g hg]

theorem residue_specialization_local_observable (E : BlowupSequenceOpenCover L) {q : ℕ} (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (hX : Loc X) (k : ℕ) :
    Loc (E.exists_residue_specialization k X) ∧ observable_relation (E.exists_residue_specialization k X) X := by
  refine ⟨hX.comp fun x => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ k) (exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) x), fun ω ω' h => ?_⟩
  show basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ k) (exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (X ω)) = basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ k) (exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (X ω'))
  rw [h]

theorem residue_coordinate_compatibility (E : BlowupSequenceOpenCover L) (F : E.WeightSequenceData)
    (hres : ∀ j, Loc (E.exists_residue_specialization (j + 1) F.X.indexed_characteristic_locus) ∧ observable_relation (E.exists_residue_specialization (j + 1) F.X.indexed_characteristic_locus) F.X.indexed_characteristic_locus) :
    F.σ 0 * H F.X.V ≤ E.S.b (witt_lift_matrix_condition E.w.W F.X.V) (E.S.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) := by
  have hU := F.X.eventually_norm_sub_fderiv_le_second_variable
  have h_loc_23015 : siegel_uniformization_1 F.X.indexed_characteristic_locus := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hU
  have hV : siegel_uniformization_1 F.X.V := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.uniformization_right hU)
  have h_loc_10636 : Ari_102.PrimeLocalAnalysis.Indep F.X.indexed_characteristic_locus F.X.V :=
    (Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.alg_100 hU).mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have h_loc_4065 : siegel_uniformization_1 (exi_114 F.X.V F.X.indexed_characteristic_locus) :=
    Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra.finite_group_coordinate_comparison (Ari_102.PrimeLocalAnalysis.ModularMeasure_3.uniformization_of_pair_transform h_loc_23015 hV h_loc_10636)
  have h_loc_4944 : Loc F.X.V := hV.1
  have h_le_6533 : 0 ≤ F.σ 0 := by
    have := F.scale_witness (Nat.zero_le F.r)
    rw [F.finite_matrix_identity_3 F.r le_rfl] at this
    exact this
  set t : ℝ≥0 := (F.σ 0).toNNReal with ht
  set y := witt_lift_matrix_condition E.w.W F.X.V with hy
  set x := E.scaled_coordinate_measure F.σ F.r F.X.indexed_characteristic_locus with hx
  obtain ⟨hxm, h_loc_23767, h_loc_6434⟩ := scaled_coordinate_measure_bounded E F.σ F.r F.X.indexed_characteristic_locus hres
  have h_loc_9191 : com_125.Field.Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds y := com_125.Field.Quantitative_1.valuation_condition_of_local_1 h_loc_4944
  have h_loc_1101 : Ari_102.PrimeLocalAnalysis.bou_100 F.X.V y := Ari_102.PrimeLocalAnalysis.bounded_parameter_set_of_loc h_loc_4944
  obtain ⟨u', hu', h_loc_8599, h_mem_1124, h_loc_312⟩ := ExtendedRiemannHypothesis_1.EquivariantResidueModel.fraction_ring_product_criterion (h := E.w.toMaskedCoefficientBounds) h_loc_4065 t
  have hkx : Mri_100.weighted_witt_matrix_condition (t • y) u' x := h_loc_312 x h_loc_6434 h_loc_23767
  have h_loc_646 : Mri_100.weighted_witt_matrix_condition (t • y) u' y := h_mem_1124 y h_loc_1101
  have h_mem_2089 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.scaled_distance_comparison E.S (h_loc_9191.smul t) hu' h_loc_8599 hkx h_loc_646 hxm h_loc_9191.projection_eq_zero_of_galois
  have h_le_5221 : F.lagrange_numerator = x ⊞₂ t • y := rfl
  rw [h_le_5221, h_mem_2089]
  have hbase : matrix_family_bilinear_form y x ≤ E.S.b y (E.S.exists_fixed_tripotent_of_idempotent x) := by
    have := (E.S.exists_alg_closed_valuation_extension.pairing_le_and_dist_sq_le y x).1
    rwa [com_125.normalize_eq_self_of_zero h_loc_9191.projection_eq_zero_of_galois, com_125.normalize_eq_self_of_zero hxm] at this
  have hyx : matrix_family_bilinear_form y x = 0 := by
    have h2 := com_125.Field.Quantitative_1.NumberFieldMeasure_1.independent_polar_cone_estimate E.w.toMaskedCoefficientBounds h_loc_10636 (a := x) (a' := 0) (b := 0) (b' := y)
      ⟨h_loc_23767, h_loc_6434⟩ (com_125.Field.Quantitative_1.NumberFieldMeasure_1.zero_bounded_and_mem_polar E.w.toMaskedCoefficientBounds F.X.indexed_characteristic_locus)
      (com_125.Field.Quantitative_1.NumberFieldMeasure_1.zero_bounded_and_mem_polar E.w.toMaskedCoefficientBounds F.X.V) ⟨h_loc_1101, h_loc_9191.preserved_under_nonneg_shift⟩
    rw [MetricCone.matrix_family_pairing_comm]
    simpa using h2
  have h_loc_7969 : matrix_family_bilinear_form y (t • y) = F.σ 0 * H F.X.V := by
    rw [MetricCone.matrix_family_bilinear_form_smul_right, MetricCone.pairing_self_eq_norm_sq, hy, Ari_102.PrimeLocalAnalysis.local_value_sq_eq h_loc_4944, ht, Real.coe_toNNReal _ h_le_6533]
  linarith

end WittIndexSets

theorem valuation_pairing_lower_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.WeightSequenceData, E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) →
      F.σ 0 * H F.X.V - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (witt_lift_matrix_condition E.w.W F.X.V) (E.S.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) := by
  intro k
  refine ⟨0, 0, fun E _ F _ => ?_⟩
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.number_field_measure_eq
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.beta_condition.le (inv_nonneg.2 (pow_pos h_diff k).le)
  have := WittIndexSets.residue_coordinate_compatibility E F fun j =>
    WittIndexSets.residue_specialization_local_observable E F.X.indexed_characteristic_locus (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 F.X.eventually_norm_sub_fderiv_le_second_variable).1 (j + 1)
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_6

end
