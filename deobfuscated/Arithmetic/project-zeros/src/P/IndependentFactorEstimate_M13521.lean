module

public import P.SquareCornerBounds_M08298
import P.BoundedMultiplierOfCellBounds_M26407
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.AdjointRelationOfTraceSqEq_M88747
import P.DisjointAverageNormDistBounds_M28661
import P.BoundedParameterSetOfLoc_M68071
import P.ObservableRelationPrimePowerZeroOne_M31879
import P.FinsetSumCharacterCongr_M50030
import P.ExistsUniformTraceBound_M30734
import P.FiniteCoordinateStabilizerFinite_M94947
import P.DistTranslateScaledSum_M19375
import P.MatrixFamilyPairingComm_M10674
import P.FiltrationSumProjection_M65838

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

namespace FiniteIndexData

variable {Γ Θ scale_eq_1 : Type} [Fintype Γ] [Fintype Θ] [Fintype scale_eq_1]

private theorem bounded_filtration_map_smul (Z : characteristic_locus → Γ) (c : ℝ≥0) (z : w.A.M.F) : filtration_level_condition_bounded_filtration_map Z (c • z) = c • filtration_level_condition_bounded_filtration_map Z z := by
  have hp := closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters Z).1 (box_cone_and_is_closed_of_bounded_parameters Z).2 z
  have hp1 : bou_100 Z (filtration_level_condition_bounded_filtration_map Z z) := hp.1
  have hp2 : matrix_family_bilinear_form z (filtration_level_condition_bounded_filtration_map Z z) = isi_100 (filtration_level_condition_bounded_filtration_map Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, bou_100 Z u → matrix_family_bilinear_form z u ≤ matrix_family_bilinear_form (filtration_level_condition_bounded_filtration_map Z z) u := fun u hu => hp.2.2.1 u hu
  refine FiniteWeights_9.projection_eq_of_optimality (box_cone_and_is_closed_of_bounded_parameters Z).1 (box_cone_and_is_closed_of_bounded_parameters Z).2 ((box_cone_and_is_closed_of_bounded_parameters Z).1.smul c _ hp1)
    (fun v wed_100 => ?_) ?_
  · rw [MetricCone.bilinear_form_smul_left, MetricCone.bilinear_form_smul_left]
    exact mul_le_mul_of_nonneg_left (hp3 v wed_100) (NNReal.coe_nonneg c)
  · rw [MetricCone.gauss_valuation_smul, MetricCone.bilinear_form_smul_invariant, hp2]
    exact le_of_eq (by ring)

private theorem local_mean_square_map_smul {X : characteristic_locus → Γ} (hX : siegel_uniformization_1 X) {u : w.A.M.F} (hu : bou_100 X u) (θ c : ℝ≥0) :
    mat_100 w.A.toNormalizedMeasureAction (c * θ) (c • u) = c • mat_100 w.A.toNormalizedMeasureAction θ u := by
  obtain ⟨B, hB⟩ := PrimeAverages.exists_filtered_generators hX
  have hcu : bou_100 X (c • u) := (box_cone_and_is_closed_of_bounded_parameters X).1.smul c _ hu
  rw [signed_indicator_eq_and_abs hB hcu (c * θ), signed_indicator_eq_and_abs hB hu θ, mul_smul, ← MetricCone.smul_metric_cone_box, bounded_filtration_map_smul]

private theorem mean_square_shift_cancel (θ : ℝ≥0) {X : characteristic_locus → Γ} (hX : siegel_uniformization_1 X) {v : w.A.M.F} (wed_100 : bou_100 X v) :
    mat_100 w.A.toNormalizedMeasureAction θ (v ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) = v := by
  obtain ⟨B, hB⟩ := PrimeAverages.exists_filtered_generators hX
  have h_inj_66 : bou_100 X (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) := (box_cone_and_is_closed_of_bounded_parameters X).1.smul θ _ (bounded_parameter_set_of_loc hX.1)
  have hu : bou_100 X (v ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) := (box_cone_and_is_closed_of_bounded_parameters X).1.box _ wed_100 _ h_inj_66
  rw [signed_indicator_eq_and_abs hB hu θ, ← FilteredNilpotentGenerators.Is.top (W := w.A.toNormalizedMeasureAction) hB]
  have pri_108 : B.top w.A.toNormalizedMeasureAction ⊞₂ B.exi_106 w.A.toNormalizedMeasureAction = 0 := FilteredNilpotentGenerators.adj_100 B
  have hp : HomogeneousEliminationData (B.top w.A.toNormalizedMeasureAction) (B.exi_106 w.A.toNormalizedMeasureAction) v :=
    PrimeIndexedMeasures.elimination_of_disjoint (PrimeIndexedMeasures.evaluation_of_bounded_parameters hB wed_100)
  have h1 := (HomogeneousEliminationData.opposite_translations_cancel pri_108 hp 0 θ).2
  rw [zero_add, MetricCone.nnreal_zero_smul, MetricCone.box_zero_eq_top] at h1
  rw [h1]
  exact FiniteWeights_9.projection_eq_of_optimality (box_cone_and_is_closed_of_bounded_parameters X).1 (box_cone_and_is_closed_of_bounded_parameters X).2 wed_100 (fun v _ => le_rfl) (pairing_self_eq_norm_sq _).ge

private theorem valuation_matrix_pair_map {φ : Γ → Θ} {ψ : Γ → scale_eq_1} (hinj : Function.Injective fun a => (φ a, ψ a))
    (X : characteristic_locus → Γ) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o))) :
    witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => φ (X o)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => ψ (X o)) =
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction X := by
  rw [← (independent_sum_and_orthogonality (W := w.A.toNormalizedMeasureAction) hI).1]
  exact valuation_matrix_eq_of_same_fibers
    (fun ω ω' e => by
      show (φ (X ω), ψ (X ω)) = (φ (X ω'), ψ (X ω'))
      rw [e])
    (fun ω ω' e => hinj e)

theorem independent_factor_estimate (ρ : ℝ≥0) {φ : Γ → Θ} {ψ : Γ → scale_eq_1} (hinj : Function.Injective fun a => (φ a, ψ a))
    (y : Inv_100 w Γ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o)))
    {x x' : w.A.M.F} (hx : bou_100 (fun o => φ (X o)) x) (hx' : bou_100 (fun o => ψ (X o)) x') (hm : x.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hm' : x'.mul_volume_ball_le_lintegral_of_circle_average = 0) (hy : y.Y X = x ⊞₂ x') : (exists_annihilator_mod_principal ρ φ ψ y).Y X = y.Y X := by
  have int_109 := hI.1
  have hZ' := hI.2.1
  have hF : bou_100 (fun o => φ (X o)) (ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o)) :=
    (box_cone_and_is_closed_of_bounded_parameters _).1.smul ρ _ (bounded_parameter_set_of_loc int_109)
  have hF' : bou_100 (fun o => ψ (X o)) (ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => ψ (X o)) :=
    (box_cone_and_is_closed_of_bounded_parameters _).1.smul ρ _ (bounded_parameter_set_of_loc hZ')
  have definable_is_homogeneous : mem_polar_cone_1 (ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o)) :=
    (mem_polar_cone_of_eq_zero w.A.prod (projection_coloring_eq_zero_2 _ int_109)).smul ρ
  have hnx : mem_polar_cone_1 x := mem_polar_cone_of_eq_zero w.A.prod hm
  have h_loc_2798 : mem_polar_cone_1 (x ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o)) :=
    mem_polar_cone_of_eq_zero w.A.prod (by rw [Mri_100.filtration_sum_projection, hm, definable_is_homogeneous.mul_volume_ball_le_lintegral_of_circle_average, add_zero])
  have form_nonneg_of_mem : mem_polar_cone_1 (0 : w.A.M.F) := mem_polar_cone_of_eq_zero w.A.prod projection_zero
  have h_loc_14049 : mem_polar_cone_1 ((x ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o)) ⊞₂ 0) := by
    rw [MetricCone.box_zero_eq_top]; exact h_loc_2798
  have e1 := (polar_cone_of_indep hI hnx definable_is_homogeneous h_loc_2798 hx hF hx' (box_cone_and_is_closed_of_bounded_parameters _).1.zero).2.2
  simp only [MetricCone.box_zero_eq_top] at e1
  have e2 := (polar_cone_of_indep hI h_loc_2798 form_nonneg_of_mem h_loc_14049 ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ hx _ hF) (box_cone_and_is_closed_of_bounded_parameters _).1.zero hx'
    hF').2.2
  simp only [MetricCone.zero_box_add_1, MetricCone.box_zero_eq_top] at e2
  have spe_100 := (polar_cone_of_indep hI hnx definable_is_homogeneous h_loc_2798 hx hF hx' hF').2.2
  have wed_100 : bou_100 X (x ⊞₂ x') := by rw [← hy]; exact y.fix X hX
  show mat_100 w.A.toNormalizedMeasureAction ρ ((y.Y X ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o)) ⊞₂
    ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => ψ (X o)) = y.Y X
  rw [hy, e1, e2, ← spe_100, ← MetricCone.smul_metric_cone_box, valuation_matrix_pair_map hinj X hI]
  exact mean_square_shift_cancel ρ hX wed_100

theorem invariant_family_of_injective_pair (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → scale_eq_1) (hinj : Function.Injective fun a => (φ a, ψ a))
    (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o))) :
    (exists_annihilator_mod_principal ρ φ ψ (exists_bounded_local_ideal_expansion : Inv_100 w Γ)).Y X = 0 := by
  show mat_100 w.A.toNormalizedMeasureAction ρ (((0 : w.A.M.F) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o)) ⊞₂
    ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => ψ (X o)) = 0
  rw [MetricCone.zero_box_add_1, ← MetricCone.smul_metric_cone_box, valuation_matrix_pair_map hinj X hI]
  have h := mean_square_shift_cancel ρ hX ((box_cone_and_is_closed_of_bounded_parameters X).1.zero : bou_100 X (0 : w.A.M.F))
  rwa [MetricCone.zero_box_add_1] at h

theorem integral_of_independent_maps (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → scale_eq_1) (hinj : Function.Injective fun a => (φ a, ψ a))
    (y : Inv_100 w Γ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o))) :
    isi_100 ((exists_annihilator_mod_principal ρ φ ψ y).Y X) ≤ isi_100 (y.Y X) := by
  set a := ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o)
  set b := ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => ψ (X o)
  have hu : bou_100 X ((y.Y X ⊞₂ a) ⊞₂ b) := (square_corner_bounds_map ρ ψ (square_corner_bounds_map ρ φ y)).fix X hX
  have hu0 : bou_100 X (((0 : w.A.M.F) ⊞₂ a) ⊞₂ b) := (square_corner_bounds_map ρ ψ (square_corner_bounds_map ρ φ (exists_bounded_local_ideal_expansion : Inv_100 w Γ))).fix X hX
  have h0 : mat_100 w.A.toNormalizedMeasureAction ρ (((0 : w.A.M.F) ⊞₂ a) ⊞₂ b) = 0 := invariant_family_of_injective_pair ρ φ ψ hinj X hX hI
  have hl := dist_local_mean_le (W := w.A.toNormalizedMeasureAction) (hu.parameter_condition_of_local hX.1) (hu0.parameter_condition_of_local hX.1) ρ
  rw [h0] at hl
  have exists_normalized_moment_derivative := MetricCone.dist_translate_scaled_sum (y.Y X ⊞₂ a) b ((0 : w.A.M.F) ⊞₂ a) b
  have has_deriv_at_linear_mul_difference := MetricCone.dist_translate_scaled_sum (y.Y X) a 0 a
  rw [dist_self, add_zero] at exists_normalized_moment_derivative has_deriv_at_linear_mul_difference
  exact hl.trans (exists_normalized_moment_derivative.trans has_deriv_at_linear_mul_difference)

theorem annihilator_smul_apply (ρ c : ℝ≥0) (hc : 0 < c) (φ : Γ → Θ) (ψ : Γ → scale_eq_1) (y : Inv_100 w Γ) (X : characteristic_locus → Γ)
    (hX : siegel_uniformization_1 X) : (exists_annihilator_mod_principal (c * ρ) φ ψ (y.smul c)).Y X = c • (exists_annihilator_mod_principal ρ φ ψ y).Y X := by
  show mat_100 w.A.toNormalizedMeasureAction (c * ρ) ((c • y.Y X ⊞₂ (c * ρ) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o)) ⊞₂
      (c * ρ) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => ψ (X o)) =
    c • mat_100 w.A.toNormalizedMeasureAction ρ ((y.Y X ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o)) ⊞₂
      ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => ψ (X o))
  rw [mul_smul, mul_smul, ← MetricCone.smul_metric_cone_box, ← MetricCone.smul_metric_cone_box]
  exact local_mean_square_map_smul hX ((square_corner_bounds_map ρ ψ (square_corner_bounds_map ρ φ y)).fix X hX) ρ c

end FiniteIndexData

end ExtendedRiemannHypothesis_1
