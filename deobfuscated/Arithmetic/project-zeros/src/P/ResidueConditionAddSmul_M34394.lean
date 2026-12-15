module

public import P.CompactChartDensityGluing_M69642
public import P.DisjointAverageNormDistBounds_M28661
public import P.ExistsBoundedCounterexampleCondition_M79179
public import P.ExistsUniformTraceBound_M27058
public import P.AlgebraicIndependentOfAdjoinEqTop_M78089
public import P.MatrixFamilyPairingComm_M10674
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.LargeParameterBoundAdd_M25209
public import P.DisjointAverageNormDistBounds_M65106
public import P.ExistsLipschitzRemainder_M12605
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.EventuallyNormSubFderivLeSecondVariabl_M36795
public import P.UniformCriterionIffCongruent_M26108
public import P.ExistsUniformTraceBound_M17797
public import P.BoundedParameterSetOfLoc_M68071

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone PrimeLocalAnalysis

theorem metric_cone_partial_sum_bound {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (u : ℕ → X) :
    ∀ N, PrimeLocalAnalysis.large_parameter_bound_add u N = MetricCone.large_parameter_bound_add u N
  | 0 => rfl
  | N + 1 => by rw [PrimeLocalAnalysis.large_parameter_bound_add, MetricCone.large_parameter_bound_add, metric_cone_partial_sum_bound u N]

theorem pairing_eq_zero_of_disjoint {A : DenseRationalPlaceSystem} {I I' : Finset prime_measure_index} {y : A.M.F} {x : configuration_space prime_measure_index}
    (hy : supported_on_variables I y) (hx : x.FiniteLeftContinuousFiltration I') (hxp : x.EventualResidueModel) (hd : Disjoint I I') : matrix_family_bilinear_form y (A.F x) = 0 := by
  rw [matrix_family_pairing_comm]
  exact bilinear_eq_zero_of_disjoint_support (W := A.toNormalizedMeasureAction) hd.symm (mem_polar_cone_of_eventual_residue_model hxp) (supported_of_left_continuous hx) hy

theorem bilinear_residue_nonpos_of_disjoint {A : DenseRationalPlaceSystem} (P : Nat.Primes) {I I' : Finset prime_measure_index} {y : A.M.F} {x : configuration_space prime_measure_index}
    (hy : supported_on_variables I y) (hx : x.FiniteLeftContinuousFiltration I') (hxp : x.EventualResidueModel) (hd : Disjoint I I') :
    matrix_family_bilinear_form ((A.res P).F x) (A.map_105 P y) ≤ 0 := by
  obtain ⟨σ, J, hc, -⟩ := exists_flat_measure_of_even_prime_power hd ∅
  have hfix : ∀ i, σ i • A.map_105 P y = A.map_105 P y := by
    intro i
    rw [← map_to_residue_field_smul]
    congr 1
    refine hy (σ i) (I' ∪ J i) (residue_index_sets_compatible.renaming (hc.exists_coordinate_basis_extension i)).1 ?_
    refine Finset.disjoint_union_right.2 ⟨hd, ?_⟩
    exact (Finset.disjoint_of_subset_right Finset.subset_union_left (hc.scaled_box_comparison i)).symm
  have hip : ∀ i, matrix_family_bilinear_form (σ i • (A.res P).F x) (A.map_105 P y) = matrix_family_bilinear_form ((A.res P).F x) (A.map_105 P y) := by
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
  refine nonpos_of_linear_le_sqrt (D := isi_100 ((A.res P).F x) * isi_100 (A.map_105 P y)) fun N hN => ?_
  have hsum := sum_form_le_partial_sum_form (fun i => σ i • (A.res P).F x) N (A.map_105 P y)
  simp only [hip, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [partial_sum_eq_add_bound] at hsum
  have hn := partial_sum_norm_le_mul_sqrt (X := (A.res P).M.F) hc' (mem_polar_cone_of_eventual_residue_model (W := A.res P) hxp)
    (supported_of_left_continuous (W := A.res P) hx) hN
  calc (N : ℝ) * matrix_family_bilinear_form ((A.res P).F x) (A.map_105 P y)
      ≤ matrix_family_bilinear_form (MetricCone.large_parameter_bound_add (fun i => σ i • (A.res P).F x) N) (A.map_105 P y) := hsum
    _ ≤ isi_100 (MetricCone.large_parameter_bound_add (fun i => σ i • (A.res P).F x) N) * isi_100 (A.map_105 P y) := (le_abs_self _).trans (abs_bilinear_form_le_1 _ _)
    _ ≤ isi_100 ((A.res P).F x) * √N * isi_100 (A.map_105 P y) := by
      rw [← metric_cone_partial_sum_bound]
      exact mul_le_mul_of_nonneg_right hn (by unfold isi_100; exact dist_nonneg)
    _ = isi_100 ((A.res P).F x) * isi_100 (A.map_105 P y) * √N := by ring

theorem residue_map_add_1 {A : DenseRationalPlaceSystem} (P : Nat.Primes) {y z : A.M.F} (h0 : matrix_family_bilinear_form y z = 0)
    (h1 : matrix_family_bilinear_form (A.map_105 P y) (A.map_105 P z) = 0) : A.map_105 P (y ⊞₂ z) = A.map_105 P y ⊞₂ A.map_105 P z := by
  have hdist : dist (A.map_105 P y) (A.map_105 P z) = dist y z := by
    have h2 : dist (A.map_105 P y) (A.map_105 P z) ^ 2 = dist y z ^ 2 := by
      rw [dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, DenseRationalPlaceSystem.integrality_test_map_residue, DenseRationalPlaceSystem.integrality_test_map_residue, h0, h1]
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2
  exact map_cone_add_of_dist_eq (DenseRationalPlaceSystem.dist_map_to_residue_field_le P) (DenseRationalPlaceSystem.map_to_residue_field_smul_2 P) hdist

theorem bilinear_residue_swap_nonpos_of_disjoint {A : DenseRationalPlaceSystem} (P : Nat.Primes) {I I' : Finset prime_measure_index} {y : A.M.F} {x : configuration_space prime_measure_index}
    (hy : supported_on_variables I y) (hc : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hx : x.FiniteLeftContinuousFiltration I') (hxp : x.EventualResidueModel) (hd : Disjoint I I') :
    matrix_family_bilinear_form (A.map_105 P y) ((A.res P).F x) = 0 ∧ A.map_105 P (y ⊞₂ A.F x) = A.map_105 P y ⊞₂ (A.res P).F x := by
  have h0 : matrix_family_bilinear_form y (A.F x) = 0 := pairing_eq_zero_of_disjoint hy hx hxp hd
  have hip : matrix_family_bilinear_form (A.map_105 P y) ((A.res P).F x) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [matrix_family_pairing_comm]
      exact bilinear_residue_nonpos_of_disjoint P hy hx hxp hd
    · have := DenseRationalPlaceSystem.pairing_le_residue_pairing P y (A.F x)
      rwa [h0, DenseRationalPlaceSystem.residue_map_eval P hxp] at this
  refine ⟨hip, ?_⟩
  rw [residue_map_add_1 P h0 (by rwa [DenseRationalPlaceSystem.residue_map_eval P hxp]), DenseRationalPlaceSystem.residue_map_eval P hxp]

theorem residue_condition_add_smul_1 {A : DenseRationalPlaceSystem} (P : Nat.Primes) {Γ Δ : Type} {X : characteristic_locus → Γ} {W : characteristic_locus → Δ} {y : A.M.F}
    (hy : bou_100 X y) (hc : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hind : Indep X W) (hW : Loc W) (c : ℝ≥0) :
    A.map_105 P (y ⊞₂ c • witt_lift_matrix_condition A.toNormalizedMeasureAction W) = A.map_105 P y ⊞₂ c • witt_lift_matrix_condition (A.res P) W := by
  obtain ⟨g, I, I', hd, hX, hW'⟩ := FiniteWeights_9.exists_reindex_disjoint_dependencies hind
  have h_loc_12753 : Loc (prime_power_lift_condition_reindex g W) := ⟨I', hW'⟩
  have hon : (configuration_space.F (Setoid.ker (prime_power_lift_condition_reindex g W))).FiniteLeftContinuousFiltration I' := configuration_space.filtration_of_evaluation_condition (PrimeLocalAnalysis.depends_on_iff_kernel_condition.1 hW')
  have h_loc_6181 : (configuration_space.F (Setoid.ker (prime_power_lift_condition_reindex g W))).EventualResidueModel := eventual_residue_model_of_local h_loc_12753
  have h_loc_9472 : supported_on_variables I (g • y) := by
    intro h I'' h_loc_25116 hdisj
    have h_loc_584 : prime_power_lift_condition_reindex (g⁻¹ * h * g) X = X := by
      rw [FiniteSetMeasure.reindex_mul, FiniteSetMeasure.reindex_mul, PrimeLocalAnalysis.Renaming.reindex_eq_self_of_depends_on h_loc_25116 hdisj.symm hX,
        FiniteSetMeasure.reindex_inv_reindex_1]
    have := hy (g⁻¹ * h * g) h_loc_584
    rw [mul_smul, mul_smul] at this
    have h2 := congrArg (g • ·) this
    simpa [smul_smul] using h2
  have h_loc_21451 : (g • y).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.projection_coloring_invariant, hc]
  obtain ⟨h0, -⟩ := bilinear_residue_swap_nonpos_of_disjoint P h_loc_9472 h_loc_21451 hon h_loc_6181 hd
  have hq : matrix_family_bilinear_form (g • y) (A.F (configuration_space.F (Setoid.ker (prime_power_lift_condition_reindex g W)))) = 0 := pairing_eq_zero_of_disjoint h_loc_9472 hon h_loc_6181 hd
  have key : A.map_105 P (g • y ⊞₂ c • witt_lift_matrix_condition A.toNormalizedMeasureAction (prime_power_lift_condition_reindex g W)) =
      A.map_105 P (g • y) ⊞₂ c • witt_lift_matrix_condition (A.res P) (prime_power_lift_condition_reindex g W) := by
    have h_loc_10644 : A.map_105 P (c • witt_lift_matrix_condition A.toNormalizedMeasureAction (prime_power_lift_condition_reindex g W)) = c • witt_lift_matrix_condition (A.res P) (prime_power_lift_condition_reindex g W) := by
      rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, residue_map_valuation_matrix P h_loc_12753]
    rw [residue_map_add_1 P ?_ ?_, h_loc_10644]
    · simp only [witt_lift_matrix_condition, matrix_family_bilinear_form_smul_right]
      rw [hq, mul_zero]
    · rw [h_loc_10644]
      simp only [witt_lift_matrix_condition, matrix_family_bilinear_form_smul_right]
      rw [h0, mul_zero]
  have hlo_120 : ∀ {K : Type} [Field K] (V : NormalizedMeasureAction K) (u : V.M.F),
      g⁻¹ • (g • u ⊞₂ c • witt_lift_matrix_condition V (prime_power_lift_condition_reindex g W)) = u ⊞₂ c • witt_lift_matrix_condition V W := by
    intro K _ V u
    rw [← smul_local_observable g hW, NormalizedMeasureAction.smul_eq_left_mul_matrix V g⁻¹, NormalizedMeasureAction.action_map_add, NormalizedMeasureAction.permutation_smul]
    simp only [← NormalizedMeasureAction.smul_eq_left_mul_matrix, inv_smul_smul]
  rw [← hlo_120 A.toNormalizedMeasureAction y, map_to_residue_field_smul, key, map_to_residue_field_smul, hlo_120 (A.res P)]

end com_125
