module

public import P.SquareCornerBoundsMap_M16091
public import P.IndependentFactorEstimate_M13521
public import P.DistZeroEqLocalTestNorm_M42848
public import P.InvariantSiegelFamilyExt_M89178
public import P.BoundedMultiplierOfCellBounds_M26407
public import P.BoundedParameterSetOfLoc_M68071

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueRing_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem norm_le_dist_add_norm (x x' : w.A.M.F) : isi_100 x ≤ dist x x' + isi_100 x' := by
  rw [← prime_power_residue_family_condition.NumberFieldIntegration_1.dist_zero_eq_local_test_norm x, ← prime_power_residue_family_condition.NumberFieldIntegration_1.dist_zero_eq_local_test_norm x']
  exact dist_triangle _ _ _

theorem half_mean_square_nonpos {Γ : Type} [Fintype Γ] (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    isi_100 (mat_100 w.A.toNormalizedMeasureAction (1 / 2) ((1 / 2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X)) ≤ 0 := by
  have key := SignedPairingIdentities.FiniteMeasureSpaces_1.corner_map_shift_bound (w := w) (1 / 2) (1 / 2) (by norm_num) le_rfl
    (exists_bounded_local_ideal_expansion : Inv_100 w Γ) X hX
  have e1 : (global_bound_of_projective_image (1 / 2) (square_corner_bounds_map (1 / 2) id (exists_bounded_local_ideal_expansion : Inv_100 w Γ))).Y X =
      mat_100 w.A.toNormalizedMeasureAction (1 / 2) ((1 / 2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) := by
    show mat_100 w.A.toNormalizedMeasureAction (1 / 2) ((0 : w.A.M.F) ⊞₂ (1 / 2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => id (X o)) = _
    rw [Ari_102.MetricCone.zero_box_add_1]
    rfl
  have e2 : isi_100 ((square_corner_bounds_map (1 / 2 - 1 / 2) id (exists_bounded_local_ideal_expansion : Inv_100 w Γ)).Y X) ≤ 0 := by
    show isi_100 ((0 : w.A.M.F) ⊞₂ (1 / 2 - 1 / 2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => id (X o)) ≤ 0
    rw [Ari_102.MetricCone.zero_box_add_1, tsub_self, gauss_valuation_smul]
    simp
  rw [e1] at key
  have h3 := norm_le_dist_add_norm (mat_100 w.A.toNormalizedMeasureAction (1 / 2) ((1 / 2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X))
    ((square_corner_bounds_map (1 / 2 - 1 / 2) id (exists_bounded_local_ideal_expansion : Inv_100 w Γ)).Y X)
  linarith

theorem half_corner_evaluation_nonpos (V : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : siegel_uniformization_1 V) :
    isi_100 ((prime_power_residue_family_condition.square_corner_bounds_map_1 (1 / 2) q' (exists_bounded_local_ideal_expansion : Inv_100 w (∀ α, ZMod (q α)))).Y V) ≤ 0 := by
  have hP : siegel_uniformization_1 (exi_114 (fun o => (V o).1) (fun o => (V o).2)) := hV
  obtain ⟨int_109, hX', hI⟩ := uniform_pair_iff.1 hP
  set u : w.A.M.F := (1 / 2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2) with hu
  have hfix : bou_100 (fun o => (V o).2) u := by
    have h := bounded_parameter_set_shift (1 / 2) id (exists_bounded_local_ideal_expansion : Inv_100 w (∀ α, ZMod (q' α))) (fun o => (V o).2) hX'
    simpa only [exists_bounded_local_ideal_expansion, Ari_102.MetricCone.zero_box_add_1, id] using h
  have h_loc_21451 : u.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    have h := valuation_shift_projection_zero (1 / 2) id (exists_bounded_local_ideal_expansion : Inv_100 w (∀ α, ZMod (q' α))) (fun o => (V o).2) hX'
    simpa only [exists_bounded_local_ideal_expansion, Ari_102.MetricCone.zero_box_add_1, id] using h
  have hinj : Function.Injective fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => (a.1, a.2) :=
    fun a b h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have h_loc_6021 : (exists_annihilator_mod_principal 2 Prod.fst Prod.snd (extend_product_family (1 / 2) q' (exists_bounded_local_ideal_expansion : Inv_100 w (∀ α, ZMod (q α))))).Y V =
      (0 : w.A.M.F) ⊞₂ u :=
    independent_factor_estimate 2 hinj _ V hV hI (prime_power_residue_family_condition.FiniteMeasureSum_3.bounded_parameter_set_at_zero _) hfix projection_zero h_loc_21451 rfl
  have h_loc_11894 : (prime_power_residue_family_condition.square_corner_bounds_map_1 (1 / 2) q' (exists_bounded_local_ideal_expansion : Inv_100 w (∀ α, ZMod (q α)))).Y V =
      mat_100 w.A.toNormalizedMeasureAction (1 / 2) ((1 / 2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1) ⊞₂ u) := by
    show mat_100 w.A.toNormalizedMeasureAction (1 / 2) ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd
      (extend_product_family (1 / 2) q' (exists_bounded_local_ideal_expansion : Inv_100 w (∀ α, ZMod (q α))))).Y V ⊞₂
        (1 / 2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).1) = _
    rw [h_loc_6021, Ari_102.MetricCone.zero_box_add_1, Ari_102.MetricCone.binary_sum_comm]
  rw [h_loc_11894, scaled_projection_difference int_109 hI hfix le_rfl, tsub_self]
  refine (prime_power_residue_family_condition.FiniteMeasureSum_3.uniformization_weighted_bound _ _).trans ?_
  rw [gauss_valuation_smul]
  have := half_mean_square_nonpos (w := w) (fun o => (V o).2) hX'
  simp only [NNReal.coe_zero, zero_mul, zero_add]
  exact this

theorem height_half_corner_le (y : Inv_100 w (∀ α, ZMod (q α))) : specialized_height_data (prime_power_residue_family_condition.square_corner_bounds_map_1 (1 / 2) q' y) ≤ specialized_height_data y := by
  by_cases hex : ∃ V : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)), siegel_uniformization_1 V
  · obtain ⟨V, hV⟩ := hex
    have hN : SquareCornerBounds y (exists_bounded_local_ideal_expansion : Inv_100 w (∀ α, ZMod (q α))) (specialized_height_data y) := by
      intro X hX
      change dist (y.Y X) 0 ≤ specialized_height_data y
      rw [prime_power_residue_family_condition.NumberFieldIntegration_1.dist_zero_eq_local_test_norm, siegel_value_eq_of_uniformization y X hX]
    have hS := prime_power_residue_family_condition.SquareCornerBounds.square_corner_bounds_map_1 (1 / 2) (q' := q') hN V hV
    rw [siegel_value_eq_of_uniformization _ V hV]
    have h1 := norm_le_dist_add_norm ((prime_power_residue_family_condition.square_corner_bounds_map_1 (1 / 2) q' y).Y V)
      ((prime_power_residue_family_condition.square_corner_bounds_map_1 (1 / 2) q' (exists_bounded_local_ideal_expansion : Inv_100 w (∀ α, ZMod (q α)))).Y V)
    have h2 := half_corner_evaluation_nonpos (w := w) (q := q) (q' := q') V hV
    linarith
  · have h0 : specialized_height_data (prime_power_residue_family_condition.square_corner_bounds_map_1 (1 / 2) q' y) = 0 := by
      unfold specialized_height_data
      rw [dif_neg hex]
    have h1 : 0 ≤ specialized_height_data y := by
      unfold specialized_height_data
      split_ifs
      · exact matrix_norm_nonneg _
      · exact le_rfl
    rw [h0]
    exact h1

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueRing_1
