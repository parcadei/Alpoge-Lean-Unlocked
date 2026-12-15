module

public import P.SquareCornerBoundsMap_M16091
import P.IndependentFactorEstimate_M13521
import P.IndepCoordRestrict_M21759
import P.ResidueCellEstimateComparison_M73642
import P.HeightLeOfSumBounds_M10499
import P.InvariantSiegelFamilyExt_M89178
import P.DistMidSqLe_M89966
import P.SiegelUniformizationUnitShear_M51850
import P.ProductErrorEstimate_M22225

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.FiniteMetricWeights

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private def joint_residue_operator (V : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (x : w.A.M.F) : w.A.M.F :=
  mat_100 w.A.toNormalizedMeasureAction 2 ((x ⊞₂ (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1)) ⊞₂
    (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2))

private theorem bounded_parameter_set_smul {V : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : siegel_uniformization_1 V) (c : ℝ≥0) :
    bou_100 V (c • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1)) := by
  have hu := (PrimeIndexedMeasures.uniform_marginals_and_independence hV).1
  exact bou_100.mono ((Inv_100.differential_height_data_of_coordinates_2 (w := w) c).fix _ hu) fun ω ω' h => by simp only [h]

private theorem bounded_smul_second_valuation {V : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : siegel_uniformization_1 V) (c : ℝ≥0) :
    bou_100 V (c • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2)) := by
  have hu := (PrimeIndexedMeasures.uniform_marginals_and_independence hV).2.1
  exact bou_100.mono ((Inv_100.differential_height_data_of_coordinates_2 (w := w) c).fix _ hu) fun ω ω' h => by simp only [h]

private theorem dist_residue_map_le {V : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : siegel_uniformization_1 V) {x y : w.A.M.F}
    (hx : bou_100 V x) (hy : bou_100 V y) : dist (joint_residue_operator V x) (joint_residue_operator V y) ≤ dist x y := by
  have h1 := bounded_parameter_set_smul (w := w) hV 2
  have h2 := bounded_smul_second_valuation (w := w) hV 2
  have fx := ModularMeasures.exists_uniform_witt_bound_1 (ModularMeasures.exists_uniform_witt_bound_1 hx h1) h2
  have exists_map_of_commuting_action := ModularMeasures.exists_uniform_witt_bound_1 (ModularMeasures.exists_uniform_witt_bound_1 hy h1) h2
  refine (dist_local_mean_le (fx.parameter_condition_of_local hV.1) (exists_map_of_commuting_action.parameter_condition_of_local hV.1) 2).trans ?_
  refine (dist_translate_scaled_sum _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  refine (dist_translate_scaled_sum _ _ _ _).trans ?_
  rw [dist_self, add_zero]

private theorem dist_double_valuation_le {V : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : siegel_uniformization_1 V) {x y : w.A.M.F}
    (hx : bou_100 V x) (hy : bou_100 V y) :
    dist (joint_residue_operator V x) (joint_residue_operator V y) ≤
      dist (x ⊞₂ (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1))
        (y ⊞₂ (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1)) := by
  have h1 := bounded_parameter_set_smul (w := w) hV 2
  have h2 := bounded_smul_second_valuation (w := w) hV 2
  have fx := ModularMeasures.exists_uniform_witt_bound_1 (ModularMeasures.exists_uniform_witt_bound_1 hx h1) h2
  have exists_map_of_commuting_action := ModularMeasures.exists_uniform_witt_bound_1 (ModularMeasures.exists_uniform_witt_bound_1 hy h1) h2
  refine (dist_local_mean_le (fx.parameter_condition_of_local hV.1) (exists_map_of_commuting_action.parameter_condition_of_local hV.1) 2).trans ?_
  refine (dist_translate_scaled_sum _ _ _ _).trans ?_
  rw [dist_self, add_zero]

private theorem bounded_parameter_transform_1 {V : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : siegel_uniformization_1 V) {x : w.A.M.F}
    (hx : bou_100 V x) : bou_100 V (joint_residue_operator V x) :=
  bounded_parameter_transform hV.1 (ModularMeasures.exists_uniform_witt_bound_1 (ModularMeasures.exists_uniform_witt_bound_1 hx (bounded_parameter_set_smul (w := w) hV 2)) (bounded_smul_second_valuation (w := w) hV 2)) 2

private theorem valuation_interpolation_estimate {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (h_ne_zero_1249 : 0 < θ)
    (ζ' : ∀ α, ResidueCellEstimate w sc (q' α) (a α)) {V : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : siegel_uniformization_1 V) :
    mat_100 w.A.toNormalizedMeasureAction θ ((θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction V ⊞₂ (Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y (fun o => (V o).2)) ⊞₂
      θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1)) =
      θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1) ⊞₂ (Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y (fun o => (V o).2) := by
  have h_loc_11117 : Indep (fun o => (V o).1) (fun o => (V o).2) := (PrimeIndexedMeasures.uniform_marginals_and_independence hV).2.2
  have h_loc_8499 : siegel_uniformization_1 fun o => (V o).1 := (PrimeIndexedMeasures.uniform_marginals_and_independence hV).1
  have h_loc_20584 : siegel_uniformization_1 fun o => (V o).2 := (PrimeIndexedMeasures.uniform_marginals_and_independence hV).2.1
  have h_le_6571 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction V = witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2) :=
    (independent_sum_and_orthogonality h_loc_11117).1
  have h_loc_9371 : bou_100 (fun o => (V o).2) ((Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y (fun o => (V o).2)) :=
    (Inv_100.wei_100 fun α => (ζ' α).toInv_100).fix _ h_loc_20584
  have h_loc_2466 : bou_100 (fun o => (V o).2) (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2)) :=
    (Inv_100.differential_height_data_of_coordinates_2 (w := w) θ).fix _ h_loc_20584
  have h_loc_1101 := ModularMeasures.exists_uniform_witt_bound_1 h_loc_2466 h_loc_9371
  have ist_101 := (bilinear_pair_of_indep h_loc_11117.symm h_loc_1101).2
  have ite_101 := (bilinear_pair_of_indep h_loc_11117.symm h_loc_9371).2
  have ite_102 := (independent_sum_and_orthogonality (W := w.A.toNormalizedMeasureAction) h_loc_11117).2
  have e1 : θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction V ⊞₂ (Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y (fun o => (V o).2) =
      θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1) ⊞₂ (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2) ⊞₂
        (Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y (fun o => (V o).2)) := by
    rw [h_le_6571, smul_metric_cone_box]
    refine orthogonal_add_left_comm ?_
    rw [bilinear_form_smul_left, bilinear_form_smul_left, bilinear_form_smul_left, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm _ (_ ⊞₂ _), ist_101, ite_102, matrix_family_pairing_comm, ite_101]
    simp
  have e2 : (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1) ⊞₂ (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2) ⊞₂
        (Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y (fun o => (V o).2))) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1) =
      (θ + θ) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1) ⊞₂ (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2) ⊞₂
        (Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y (fun o => (V o).2)) := by
    rw [binary_sum_comm (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1)), orthogonal_add_left_comm, smul_add_smul_same, binary_sum_comm]
    rw [smul_add_smul_same, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, ist_101]
    simp
  rw [e1, e2, scaled_projection_difference h_loc_8499 h_loc_11117 h_loc_1101 le_add_self, add_tsub_cancel_right]
  congr 1
  have hN := SignedPairingIdentities.FiniteMeasureSpaces_1.corner_map_shift_bound θ θ h_ne_zero_1249 le_rfl (Inv_100.wei_100 fun α => (ζ' α).toInv_100) _ h_loc_20584
  rw [tsub_self] at hN
  have hN' := dist_le_zero.1 hN
  rw [binary_sum_comm]
  refine hN'.trans ?_
  show (Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y (fun o => (V o).2) ⊞₂ (0 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => id ((V o).2)) = _
  rw [MetricCone.nnreal_zero_smul, box_zero_eq_top]

theorem residue_cell_comparison {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ₀ : (sc.T)⁻¹ ≤ θ) (hθ : θ ≤ 1) (hT : modular_divisibility_data_condition_1 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (ζ : ∀ α, ResidueCellEstimate w sc (q α) (a α)) (ζ' : ∀ α, ResidueCellEstimate w sc (q' α) (a α)) (hζ : ∀ α, ResidueMomentBounds (ζ α))
    (hζ' : ∀ α, ResidueMomentBounds (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : ∀ α, w.InvariantPairApproximation sc (Q α) (a α)) :
    SquareCornerBounds (square_corner_bounds_map_1 θ q' (square_corner_bounds_map θ id (Inv_100.wei_100 fun α => (ζ α).toInv_100)))
      (Inv_100.box (Inv_100.differential_height_data_of_coordinates_2 θ) (Inv_100.wei_100 fun α => (ζ' α).toInv_100)) (neg_mul_error_bound sc 3 * √(Fintype.card σ)) := by
  intro V hV
  obtain ⟨h_loc_8499, h_loc_20584, h_loc_11117⟩ := PrimeIndexedMeasures.uniform_marginals_and_independence hV
  have h_loc_15641 : siegel_uniformization_1 fun o => (V o).1 := h_loc_8499
  have h_loc_6498 : siegel_uniformization_1 fun o => (V o).2 := h_loc_20584
  have h_loc_3364 : Indep (fun o => (V o).1) (fun o => (V o).2) := h_loc_11117
  obtain ⟨h_loc_14607, -, hDX⟩ := PrimeIndexedMeasures.uniform_marginals_and_independence (siegel_uniformization_unit_shear hV)
  have h_loc_23688 : siegel_uniformization_1 fun o => combine_residue_families_1 (V o).1 (V o).2 := h_loc_14607
  have h_loc_5676 : Indep (fun o => combine_residue_families_1 (V o).1 (V o).2) (fun o => (V o).2) := hDX
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have h_ne_zero_1249 : 0 < θ := by
    have : (0 : ℝ) < θ := lt_of_lt_of_le (inv_pos.2 adj_101) hθ₀
    exact_mod_cast this
  set P := (Inv_100.wei_100 fun α => (ζ α).toInv_100).Y (fun o => combine_residue_families_1 (V o).1 (V o).2) with h_loc_20177
  set P' := (Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y (fun o => (V o).2) with h_arg_1076
  set u := θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction V with h_arg_9824
  have h_loc_14218 : bou_100 (fun o => combine_residue_families_1 (V o).1 (V o).2) P := (Inv_100.wei_100 fun α => (ζ α).toInv_100).fix _ h_loc_23688
  have h_loc_24928 : bou_100 V P := bou_100.mono h_loc_14218 fun ω ω' h => by rw [h]
  have h_loc_21777 : bou_100 (fun o => (V o).2) P' := (Inv_100.wei_100 fun α => (ζ' α).toInv_100).fix _ h_loc_6498
  have h_loc_25137 : bou_100 V P' := bou_100.mono h_loc_21777 fun ω ω' h => by rw [h]
  have h_loc_18444 : bou_100 V u := (Inv_100.differential_height_data_of_coordinates_2 (w := w) θ).fix V hV
  have h_loc_6885 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (fun o => combine_residue_families_1 (V o).1 (V o).2) (fun o => (V o).2)) =
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => combine_residue_families_1 (V o).1 (V o).2) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2) :=
    (independent_sum_and_orthogonality h_loc_5676).1
  have h_loc_20222 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (fun o => combine_residue_families_1 (V o).1 (V o).2) (fun o => (V o).2)) =
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction V := valuation_matrix_projection V
  have hip := bilinear_pair_of_indep (W := w.A.toNormalizedMeasureAction) h_loc_5676 h_loc_14218
  have h_le_6571 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction V =
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2) := (independent_sum_and_orthogonality h_loc_3364).1
  have hM : (P ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => id (combine_residue_families_1 (V o).1 (V o).2))) ⊞₂
      θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2) = u ⊞₂ P := by
    have e : (fun o => id (combine_residue_families_1 (V o).1 (V o).2)) = fun o => combine_residue_families_1 (V o).1 (V o).2 := rfl
    rw [e, orthogonal_add_left_comm, ← smul_metric_cone_box, ← h_loc_6885, h_loc_20222, binary_sum_comm]
    rw [← smul_metric_cone_box, ← h_loc_6885, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, hip.1, hip.2]
    simp
  show dist (mat_100 w.A.toNormalizedMeasureAction θ (joint_residue_operator V ((P ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction
      (fun o => id (combine_residue_families_1 (V o).1 (V o).2))) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2)) ⊞₂
      θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1))) (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1) ⊞₂ P') ≤ _
  rw [hM]
  have hinj : Function.Injective fun x : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => (x.1, x.2) :=
    fun x y h => by simpa using h
  have h_le_2568 : joint_residue_operator V ((2 : ℝ≥0) • u) = (2 : ℝ≥0) • u := by
    have e : (2 : ℝ≥0) • u = (Inv_100.box (Inv_100.differential_height_data_of_coordinates_2 (w := w) (2 * θ)) (Inv_100.differential_height_data_of_coordinates_2 (w := w) (2 * θ))).Y V := by
      show _ = (2 * θ) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1) ⊞₂ (2 * θ) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2)
      rw [h_arg_9824, smul_smul, h_le_6571, smul_metric_cone_box]
    rw [e]
    exact independent_factor_estimate 2 hinj _ V hV h_loc_3364 ((Inv_100.differential_height_data_of_coordinates_2 (w := w) (2 * θ)).fix _ h_loc_15641)
      ((Inv_100.differential_height_data_of_coordinates_2 (w := w) (2 * θ)).fix _ h_loc_6498) ((Inv_100.differential_height_data_of_coordinates_2 (w := w) (2 * θ)).mean _ h_loc_15641)
      ((Inv_100.differential_height_data_of_coordinates_2 (w := w) (2 * θ)).mean _ h_loc_6498) rfl
  have h_loc_18934 : joint_residue_operator V ((2 : ℝ≥0) • P') = (2 : ℝ≥0) • P' := by
    have e : (2 : ℝ≥0) • P' = (FiniteIndexData.exi_108 Prod.snd FiniteIndexData.snd_projection_condition
        (Inv_100.smul (2 : ℝ≥0) (Inv_100.wei_100 fun α => (ζ' α).toInv_100))).Y V := rfl
    rw [e]
    exact independent_factor_estimate 2 hinj _ V hV h_loc_3364 (ProjectiveKobayashiChain.bounded_parameter_set_at_zero _)
      ((Inv_100.smul (2 : ℝ≥0) (Inv_100.wei_100 fun α => (ζ' α).toInv_100)).fix _ h_loc_6498) Mri_100.projection_eq_zero_of_galois
      ((Inv_100.smul (2 : ℝ≥0) (Inv_100.wei_100 fun α => (ζ' α).toInv_100)).mean _ h_loc_6498) (zero_box_add_1 _).symm
  have h2u : bou_100 V ((2 : ℝ≥0) • u) := (box_cone_and_is_closed_of_bounded_parameters V).1.smul 2 u h_loc_18444
  have h_le_2847 : bou_100 V ((2 : ℝ≥0) • P) := (box_cone_and_is_closed_of_bounded_parameters V).1.smul 2 P h_loc_24928
  have h_loc_764 : bou_100 V ((2 : ℝ≥0) • P') := (box_cone_and_is_closed_of_bounded_parameters V).1.smul 2 P' h_loc_25137
  have definable_is_homogeneous : bou_100 V (u ⊞₂ P) := ModularMeasures.exists_uniform_witt_bound_1 h_loc_18444 h_loc_24928
  have hmid := box_add_eq_mid_double u P
  have ha : dist (joint_residue_operator V (u ⊞₂ P)) ((2 : ℝ≥0) • u) ≤
      dist (Had_100.mid ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • u) := by
    rw [← hmid]
    conv_lhs => rw [← h_le_2568]
    exact dist_residue_map_le hV definable_is_homogeneous h2u
  have hb : dist (joint_residue_operator V (u ⊞₂ P)) (joint_residue_operator V ((2 : ℝ≥0) • P)) ≤
      dist (Had_100.mid ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • P) := by
    rw [← hmid]
    exact dist_residue_map_le hV definable_is_homogeneous h_le_2847
  have uniform_point_valuation_bound := residue_moment_family_bound hT ζ ζ' hζ hζ' hq hQ h_loc_21966 _J hV
  have h_loc_1919 : dist (joint_residue_operator V ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • P') ≤ 2 * (√(Fintype.card σ) * neg_mul_error_bound sc 2) := by
    have spe_100 : dist ((2 : ℝ≥0) • P ⊞₂ (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1))
        ((2 : ℝ≥0) • P' ⊞₂ (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1)) =
        2 * dist (P ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1)) (P' ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1)) := by
      rw [← smul_metric_cone_box, ← smul_metric_cone_box, MetricCone.dist_smul_smul]
      norm_num
    calc dist (joint_residue_operator V ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • P')
        = dist (joint_residue_operator V ((2 : ℝ≥0) • P)) (joint_residue_operator V ((2 : ℝ≥0) • P')) := by rw [h_loc_18934]
      _ ≤ _ := dist_double_valuation_le hV h_le_2847 h_loc_764
      _ = _ := spe_100
      _ ≤ _ := by linarith
  have hdc := paired_residue_coordinates hθ ζ ζ' hζ hζ' hV
  have hd : dist ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P) ≤ dist ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P') +
      2 * √(6 * Fintype.card σ / sc.T) := by
    rw [MetricCone.dist_smul_smul, MetricCone.dist_smul_smul]
    push_cast
    linarith
  have hε₁ : 0 ≤ 2 * (√(Fintype.card σ) * neg_mul_error_bound sc 2) :=
    mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg adj_101.le _))
  have hε₂ : 0 ≤ 2 * √(6 * Fintype.card σ / sc.T) := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  have hsq := midpoint_dist_comparison hε₁ hε₂ ha hb h_loc_1919 hd
  rw [← box_add_eq_mid_double u P'] at hsq
  rw [← valuation_interpolation_estimate h_ne_zero_1249 ζ' hV]
  have h_loc_11957 : bou_100 V (joint_residue_operator V (u ⊞₂ P) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1)) :=
    ModularMeasures.exists_uniform_witt_bound_1 (bounded_parameter_transform_1 hV definable_is_homogeneous) (bounded_parameter_set_smul (w := w) hV θ)
  have huF : bou_100 V ((u ⊞₂ P') ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1)) :=
    ModularMeasures.exists_uniform_witt_bound_1 (ModularMeasures.exists_uniform_witt_bound_1 h_loc_18444 h_loc_25137) (bounded_parameter_set_smul (w := w) hV θ)
  refine (dist_local_mean_le (h_loc_11957.parameter_condition_of_local hV.1) (huF.parameter_condition_of_local hV.1) θ).trans ?_
  refine (dist_translate_scaled_sum _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  have log_height_le_of_size_bound := residue_bound_of_separated_moduli hθ hT ζ' hζ' hq hQ h_loc_21966 _J hV
  have has_deriv_at_linear_mul_difference : dist ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P') ≤ 2 * √(6 * Fintype.card σ * (sc.T ^ (1 / 1000 : ℝ) + 1)) := by
    rw [MetricCone.dist_smul_smul]
    push_cast
    linarith
  refine le_trans ?_ (product_error_estimate hT (Nat.cast_nonneg _) has_deriv_at_linear_mul_difference dist_nonneg)
  exact Real.le_sqrt_of_sq_le hsq

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_1
