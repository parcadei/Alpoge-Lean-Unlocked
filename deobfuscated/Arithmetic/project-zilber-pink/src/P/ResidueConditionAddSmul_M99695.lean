module
public import P.UltrascaleValuationFamily_M97227
public import P.ResidueMapValuationMatrix_M34458
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.WeightedFiberEstimate_M51880
public import P.ResidueMapPreservesInvariants_M93060
public import P.MapToResidueFieldSmul_M56492
public import P.ResidueConditionAddSmul_M34394

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.GlobalFieldMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem reduction_smul (w : FlatUltrafilterModel L) (p : PadicComplexValuation L) (g : residue_coordinate_space) (y : w.W.M.F) :
    w.map_105 p (g • y) = g • w.map_105 p y := by
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix w.W, NormalizedMeasureAction.smul_eq_left_mul_matrix (w.A.res p.1.P)]
  exact MaskedCoefficientBounds.residue_map_permute w.toMaskedCoefficientBounds p g y

theorem bilinear_form_eq_zero_of_disjoint (w : FlatUltrafilterModel L) {I I' : Finset prime_measure_index} {y : w.W.M.F} {x : configuration_space prime_measure_index}
    (hy : supported_on_variables I y) (hx : x.FiniteLeftContinuousFiltration I') (hxp : x.EventualResidueModel) (hd : Disjoint I I') : matrix_family_bilinear_form y (w.W.F x) = 0 := by
  haveI := w.toExt.is_dense_of_hypotheses
  rw [matrix_family_pairing_comm]
  exact bilinear_eq_zero_of_disjoint_support (W := w.W) hd.symm (mem_polar_cone_of_eventual_residue_model hxp) (supported_of_left_continuous hx) hy

theorem residue_bilinear_form_le (w : FlatUltrafilterModel L) (p : PadicComplexValuation L) {I I' : Finset prime_measure_index} {y : w.W.M.F} {x : configuration_space prime_measure_index}
    (hy : supported_on_variables I y) (hx : x.FiniteLeftContinuousFiltration I') (hxp : x.EventualResidueModel) (hd : Disjoint I I') :
    matrix_family_bilinear_form ((w.A.res p.1.P).F x) (w.map_105 p y) ≤ 0 := by
  obtain ⟨σ, J, hc, -⟩ := exists_flat_measure_of_even_prime_power hd ∅
  have hfix : ∀ i, σ i • w.map_105 p y = w.map_105 p y := by
    intro i
    rw [← reduction_smul w p]
    congr 1
    refine hy (σ i) (I' ∪ J i) (residue_index_sets_compatible.renaming (hc.exists_coordinate_basis_extension i)).1 ?_
    refine Finset.disjoint_union_right.2 ⟨hd, ?_⟩
    exact (Finset.disjoint_of_subset_right Finset.subset_union_left (hc.scaled_box_comparison i)).symm
  have hip : ∀ i, matrix_family_bilinear_form (σ i • (w.A.res p.1.P).F x) (w.map_105 p y) = matrix_family_bilinear_form ((w.A.res p.1.P).F x) (w.map_105 p y) := by
    intro i
    conv_lhs => rw [← hfix i]
    simp only [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.pairing_permutation_invariant]
  have hc' : DisjointIndexBlocks ∅ I' σ J :=
    { disjoint_left_1 := Finset.disjoint_empty_left _
      exists_coordinate_basis_extension := hc.exists_coordinate_basis_extension
      scaled_box_comparison := fun k => by
        rw [Finset.empty_union]
        exact Finset.disjoint_of_subset_right Finset.subset_union_right (hc.scaled_box_comparison k)
      disjoint_span_image_1 := hc.disjoint_span_image_1 }
  refine nonpos_of_linear_le_sqrt (D := isi_100 ((w.A.res p.1.P).F x) * isi_100 (w.map_105 p y)) fun N hN => ?_
  have hsum := sum_form_le_partial_sum_form (fun i => σ i • (w.A.res p.1.P).F x) N (w.map_105 p y)
  simp only [hip, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [partial_sum_eq_add_bound] at hsum
  have hn := partial_sum_norm_le_mul_sqrt (X := (w.A.res p.1.P).M.F) hc' (mem_polar_cone_of_eventual_residue_model (W := w.A.res p.1.P) hxp)
    (supported_of_left_continuous (W := w.A.res p.1.P) hx) hN
  calc (N : ℝ) * matrix_family_bilinear_form ((w.A.res p.1.P).F x) (w.map_105 p y)
      ≤ matrix_family_bilinear_form (MetricCone.large_parameter_bound_add (fun i => σ i • (w.A.res p.1.P).F x) N) (w.map_105 p y) := hsum
    _ ≤ isi_100 (MetricCone.large_parameter_bound_add (fun i => σ i • (w.A.res p.1.P).F x) N) * isi_100 (w.map_105 p y) :=
        (le_abs_self _).trans (abs_bilinear_form_le_1 _ _)
    _ ≤ isi_100 ((w.A.res p.1.P).F x) * √N * isi_100 (w.map_105 p y) := by
      rw [← metric_cone_partial_sum_bound]
      exact mul_le_mul_of_nonneg_right hn (by unfold isi_100; exact dist_nonneg)
    _ = isi_100 ((w.A.res p.1.P).F x) * isi_100 (w.map_105 p y) * √N := by ring

theorem map_residue_add_of_orthogonal (w : FlatUltrafilterModel L) (p : PadicComplexValuation L) {y z : w.W.M.F} (h0 : matrix_family_bilinear_form y z = 0)
    (h1 : matrix_family_bilinear_form (w.map_105 p y) (w.map_105 p z) = 0) : w.map_105 p (y ⊞₂ z) = w.map_105 p y ⊞₂ w.map_105 p z := by
  have hdist : dist (w.map_105 p y) (w.map_105 p z) = dist y z := by
    have h2 : dist (w.map_105 p y) (w.map_105 p z) ^ 2 = dist y z ^ 2 := by
      rw [dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, (MaskedCoefficientBounds.residue_map_preserves_invariants w.toMaskedCoefficientBounds p y).2, (MaskedCoefficientBounds.residue_map_preserves_invariants w.toMaskedCoefficientBounds p z).2, h0, h1]
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2
  have hlip : LipschitzWith 1 (w.map_105 p) :=
    LipschitzWith.of_dist_le_mul fun a b => by simpa using MaskedCoefficientBounds.dist_map_to_residue_field_le w.toMaskedCoefficientBounds p a b
  exact map_cone_add_of_dist_eq hlip (fun a u => (w.res p).map_to_residue_field_smul_2 a u) hdist

theorem residue_condition_add_smul_1 (w : FlatUltrafilterModel L) (p : PadicComplexValuation L) {Γ Δ : Type} {complex_vector_action : characteristic_locus → Γ} {Z : characteristic_locus → Δ} {y : w.W.M.F}
    (hy : PrimeLocalAnalysis.bou_100 complex_vector_action y) (hc : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hind : Indep complex_vector_action Z) (int_109 : Loc Z) :
    w.map_105 p (y ⊞₂ witt_lift_matrix_condition w.W Z) = w.map_105 p y ⊞₂ witt_lift_matrix_condition (w.A.res p.1.P) Z := by
  obtain ⟨g, I, I', hd, hX, hW'⟩ := FiniteWeights_9.exists_reindex_disjoint_dependencies hind
  have h_loc_12753 : Loc (prime_power_lift_condition_reindex g Z) := ⟨I', hW'⟩
  have hon : (configuration_space.F (Setoid.ker (prime_power_lift_condition_reindex g Z))).FiniteLeftContinuousFiltration I' := configuration_space.filtration_of_evaluation_condition (PrimeLocalAnalysis.depends_on_iff_kernel_condition.1 hW')
  have h_loc_6181 : (configuration_space.F (Setoid.ker (prime_power_lift_condition_reindex g Z))).EventualResidueModel := eventual_residue_model_of_local h_loc_12753
  have h_loc_9472 : supported_on_variables I (g • y) := by
    intro h I'' h_loc_25116 hdisj
    have h_loc_584 : prime_power_lift_condition_reindex (g⁻¹ * h * g) complex_vector_action = complex_vector_action := by
      rw [FiniteSetMeasure.reindex_mul, FiniteSetMeasure.reindex_mul, PrimeLocalAnalysis.Renaming.reindex_eq_self_of_depends_on h_loc_25116 hdisj.symm hX,
        FiniteSetMeasure.reindex_inv_reindex_1]
    have := hy (g⁻¹ * h * g) h_loc_584
    rw [mul_smul, mul_smul] at this
    have h2 := congrArg (g • ·) this
    simpa [smul_smul] using h2
  have hq : matrix_family_bilinear_form (g • y) (w.W.F (configuration_space.F (Setoid.ker (prime_power_lift_condition_reindex g Z)))) = 0 := bilinear_form_eq_zero_of_disjoint w h_loc_9472 hon h_loc_6181 hd
  have h0 : matrix_family_bilinear_form (w.map_105 p (g • y)) ((w.A.res p.1.P).F (configuration_space.F (Setoid.ker (prime_power_lift_condition_reindex g Z)))) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [matrix_family_pairing_comm]
      exact residue_bilinear_form_le w p h_loc_9472 hon h_loc_6181 hd
    · have := (w.res p).pairing_le_residue_pairing (g • y) (w.W.F (configuration_space.F (Setoid.ker (prime_power_lift_condition_reindex g Z))))
      change matrix_family_bilinear_form _ _ ≤ matrix_family_bilinear_form (w.map_105 p _) (w.map_105 p _) at this
      rwa [hq, MaskedCoefficientBounds.map_to_residue_field_apply_of_eventual_model w.toMaskedCoefficientBounds p _ h_loc_6181] at this
  have h_loc_10644 : w.map_105 p (witt_lift_matrix_condition w.W (prime_power_lift_condition_reindex g Z)) = witt_lift_matrix_condition (w.A.res p.1.P) (prime_power_lift_condition_reindex g Z) := residue_map_valuation_matrix w.toMaskedCoefficientBounds p h_loc_12753
  have key : w.map_105 p (g • y ⊞₂ witt_lift_matrix_condition w.W (prime_power_lift_condition_reindex g Z)) = w.map_105 p (g • y) ⊞₂ witt_lift_matrix_condition (w.A.res p.1.P) (prime_power_lift_condition_reindex g Z) := by
    rw [map_residue_add_of_orthogonal w p ?_ ?_, h_loc_10644]
    · simpa only [witt_lift_matrix_condition] using hq
    · rw [h_loc_10644]
      simpa only [witt_lift_matrix_condition] using h0
  have hlo_120 : ∀ {K : Type} [Field K] (V : NormalizedMeasureAction K) (u : V.M.F),
      g⁻¹ • (g • u ⊞₂ witt_lift_matrix_condition V (prime_power_lift_condition_reindex g Z)) = u ⊞₂ witt_lift_matrix_condition V Z := by
    intro K _ V u
    rw [← smul_local_observable g int_109, NormalizedMeasureAction.smul_eq_left_mul_matrix V g⁻¹, NormalizedMeasureAction.action_map_add]
    simp only [← NormalizedMeasureAction.smul_eq_left_mul_matrix, inv_smul_smul]
  rw [← hlo_120 w.W y, reduction_smul w p, key, reduction_smul w p, hlo_120 (w.A.res p.1.P)]

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.GlobalFieldMeasure
