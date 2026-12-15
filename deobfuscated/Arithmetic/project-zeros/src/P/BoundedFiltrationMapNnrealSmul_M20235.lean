module
public import P.SquareCornerBounds_M08298
import P.BoundedMultiplierOfCellBounds_M26407
import P.AdjointRelationOfTraceSqEq_M88747
import P.DisjointAverageNormDistBounds_M28661
import P.BoundedParameterSetOfLoc_M68071
import P.ObservableRelationPrimePowerZeroOne_M31879
import P.ExistsUniformTraceBound_M30734
import P.FiniteCoordinateStabilizerFinite_M94947
import P.MatrixFamilyPairingComm_M10674
import P.MulVolumeBallLeLintegralOfCircleAverag_M17602

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.FiniteScaling

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

private theorem bounded_filtration_map_nnreal_smul {Γ : Type} (X : characteristic_locus → Γ) (K : ℝ≥0) (z : w.A.M.F) :
    filtration_level_condition_bounded_filtration_map X (K • z) = K • filtration_level_condition_bounded_filtration_map X z := by
  have hc := box_cone_and_is_closed_of_bounded_parameters (X := w.A.M.F) X
  have hp := closed_cone_projection_spec hc.1 hc.2 z
  refine FiniteWeights_9.projection_eq_of_optimality hc.1 hc.2 (hc.1.smul K _ hp.1) (fun y hy => ?_) ?_
  · rw [bilinear_form_smul_left, bilinear_form_smul_left]
    exact mul_le_mul_of_nonneg_left (hp.2.2.1 y hy) K.2
  · rw [gauss_valuation_smul, bilinear_form_smul_invariant, show filtration_level_condition_bounded_filtration_map X z = Had_100.proj {y | bou_100 X y} z from rfl, hp.2.1]
    apply le_of_eq
    ring

private theorem local_mean_square_smul_1 {Γ : Type} [Fintype Γ] {X : characteristic_locus → Γ} (hX : siegel_uniformization_1 X) {v : w.A.M.F}
    (wed_100 : bou_100 X v) (K : ℝ≥0) :
    mat_100 w.A.toNormalizedMeasureAction K (K • v) = K • mat_100 w.A.toNormalizedMeasureAction 1 v := by
  obtain ⟨B, hB⟩ := PrimeAverages.exists_filtered_generators hX
  have h_loc_7200 : bou_100 X (K • v) := (box_cone_and_is_closed_of_bounded_parameters X).1.smul K _ wed_100
  rw [signed_indicator_eq_and_abs hB h_loc_7200 K, signed_indicator_eq_and_abs hB wed_100 1, one_smul, ← smul_metric_cone_box, bounded_filtration_map_nnreal_smul]

private theorem valuation_bilinear_form_bound {Γ : Type} [Fintype Γ] {X : characteristic_locus → Γ} {B : FilteredNilpotentGenerators} (hB : B.Is X) {u : w.A.M.F}
    (hu : bou_100 X u) : matrix_family_bilinear_form u (B.exi_106 w.A.toNormalizedMeasureAction) = -matrix_family_bilinear_form u (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) := by
  have hk := FilteredNilpotentGenerators.weighted_condition_of_power_series (W := w.A.toNormalizedMeasureAction) (PrimeIndexedMeasures.evaluation_of_bounded_parameters hB hu)
  have h := (Mri_100.compatible_ring_filtrations.filtration_split_iff (FilteredNilpotentGenerators.adj_100 (W := w.A.toNormalizedMeasureAction) B) u).1 hk
  rw [FilteredNilpotentGenerators.Is.top hB] at h
  linarith

theorem valuation_bilinear_form_lower_bound {Γ : Type} [Fintype Γ] (u v : Inv_100 w Γ) (K : ℝ≥0) {δ₃ h_loc_230 : ℝ}
    (h₃ : FiniteIndexData.specialized_height_data (FiniteIndexData.global_bound_of_projective_image 1 v) ≤ δ₃)
    (h₄ : ∀ X : characteristic_locus → Γ, siegel_uniformization_1 X → matrix_family_bilinear_form (u.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) - h_loc_230 ≤ matrix_family_bilinear_form (u.Y X) (v.Y X)) :
    FiniteIndexData.SquareCornerBounds (FiniteIndexData.global_bound_of_projective_image K (FiniteIndexData.add (v.smul K) u)) u
      (√(2 * K * h_loc_230 + 2 * K * δ₃ * FiniteIndexData.specialized_height_data u + (K : ℝ) ^ 2 * δ₃ ^ 2)) := by
  intro X hX
  obtain ⟨B, hB⟩ := PrimeAverages.exists_filtered_generators hX
  have hu : bou_100 X (u.Y X) := u.fix X hX
  have wed_100 : bou_100 X (v.Y X) := v.fix X hX
  have h_loc_7200 : bou_100 X (K • v.Y X) := (box_cone_and_is_closed_of_bounded_parameters X).1.smul K _ wed_100
  have hy : bou_100 X (K • v.Y X ⊞₂ u.Y X) := (box_cone_and_is_closed_of_bounded_parameters X).1.box _ h_loc_7200 _ hu
  show dist (mat_100 w.A.toNormalizedMeasureAction K (K • v.Y X ⊞₂ u.Y X)) (u.Y X) ≤ _
  set c := mat_100 w.A.toNormalizedMeasureAction K (K • v.Y X ⊞₂ u.Y X)
  have h_loc_6260 : FiniteIndexData.specialized_height_data u = isi_100 (u.Y X) := FiniteIndexData.siegel_value_eq_of_uniformization u X hX
  have hn1 : FiniteIndexData.specialized_height_data (FiniteIndexData.global_bound_of_projective_image 1 v) = isi_100 (mat_100 w.A.toNormalizedMeasureAction 1 (v.Y X)) :=
    FiniteIndexData.siegel_value_eq_of_uniformization (FiniteIndexData.global_bound_of_projective_image 1 v) X hX
  have hd : dist c (mat_100 w.A.toNormalizedMeasureAction K (K • v.Y X)) ≤ isi_100 (u.Y X) := by
    refine (dist_local_mean_le (hy.parameter_condition_of_local hX.1) (h_loc_7200.parameter_condition_of_local hX.1) K).trans (le_of_eq ?_)
    rw [dist_comm, dist_add_right_1]
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hlo_169 : isi_100 (mat_100 w.A.toNormalizedMeasureAction K (K • v.Y X)) ≤ K * δ₃ := by
    rw [local_mean_square_smul_1 hX wed_100 K, gauss_valuation_smul]
    exact mul_le_mul_of_nonneg_left (hn1 ▸ h₃) hK0
  have hnc : isi_100 c ≤ isi_100 (u.Y X) + K * δ₃ := by
    have e : ∀ x : w.A.M.F, isi_100 x = dist 0 x := fun x => by
      rw [← dist_add_right_1 (0 : w.A.M.F) x, zero_box_add_1]
    rw [e, e] at *
    have := dist_triangle (0 : w.A.M.F) (mat_100 w.A.toNormalizedMeasureAction K (K • v.Y X)) c
    rw [dist_comm (mat_100 w.A.toNormalizedMeasureAction K (K • v.Y X)) c] at this
    linarith
  have hip : isi_100 (u.Y X) ^ 2 - K * h_loc_230 ≤ matrix_family_bilinear_form c (u.Y X) := by
    have h1 := (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters (X := w.A.M.F) X).1 (box_cone_and_is_closed_of_bounded_parameters X).2
      (K • v.Y X ⊞₂ u.Y X ⊞₂ K • B.exi_106 w.A.toNormalizedMeasureAction)).2.2.1 _ hu
    have hce : c = filtration_level_condition_bounded_filtration_map X (K • v.Y X ⊞₂ u.Y X ⊞₂ K • B.exi_106 w.A.toNormalizedMeasureAction) := signed_indicator_eq_and_abs hB hy K
    rw [hce]
    refine le_trans ?_ h1
    rw [matrix_family_pairing_comm]
    have h2 := pairing_box_add_of_opposite (u.Y X) (K • v.Y X ⊞₂ u.Y X) (K • B.exi_106 w.A.toNormalizedMeasureAction)
    have h3 := pairing_box_add_of_opposite (u.Y X) (K • v.Y X) (u.Y X)
    rw [matrix_family_bilinear_form_smul_right] at h2 h3
    rw [pairing_self_eq_norm_sq] at h3
    rw [valuation_bilinear_form_bound hB hu] at h2
    have h5 := h₄ X hX
    nlinarith [mul_le_mul_of_nonneg_left h5 hK0]
  have h_loc_23926 : 0 ≤ isi_100 c := matrix_norm_nonneg c
  have hsq : isi_100 c ^ 2 ≤ (isi_100 (u.Y X) + K * δ₃) ^ 2 := pow_le_pow_left₀ h_loc_23926 hnc 2
  have hds := dist_sq_eq_symm_integral c (u.Y X)
  have h_loc_3471 : dist c (u.Y X) ^ 2 ≤
      2 * K * h_loc_230 + 2 * K * δ₃ * FiniteIndexData.specialized_height_data u + (K : ℝ) ^ 2 * δ₃ ^ 2 := by
    rw [hds, h_loc_6260]
    nlinarith
  exact Real.le_sqrt_of_sq_le h_loc_3471

end ExtendedRiemannHypothesis_1.Filter.FiniteScaling
