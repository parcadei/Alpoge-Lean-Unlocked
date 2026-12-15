module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.BoundedParameterSetAtZero_M54249
public import P.SumCharacterEqJointCondition_M70864

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {a g : ℕ → ℝ → ℝ≥0}


theorem profile_comparison_transfer_1 (hT : modular_divisibility_data_condition_1 sc) {ScaleDominates : ℝ} (h_le_2509 : 1 ≤ ScaleDominates) (h_le_6100 : ScaleDominates ≤ sc.T ^ (1 / 1000 : ℝ))
    (hga : profile_comparison sc.n a a ≤ ScaleDominates ^ 2) (hgg : profile_comparison sc.n g g ≤ ScaleDominates ^ 2) {Δ : Type} [Fintype Δ]
    {q' Q : ℕ} [NeZero q'] [NeZero Q] (χ : Δ → ZMod q') (hχ : padic_coefficient_condition χ) (MatrixParameterBounds : w.InvariantPairApproximation sc Q a)
    (y : Inv_100 w Δ)
    (hy : ∀ X : characteristic_locus → Δ, siegel_uniformization_1 X → isi_100 (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) {δ : ℝ} (h : Le (fun (b : ZMod Q) (d : Δ) => b + ((χ d).val : ZMod Q)) MatrixParameterBounds.toEquivariantApproximation.toInv_100 y δ)
    (hQ : (q' : ℝ) * sc.T ^ 10 ≤ Q) (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (h_arg_2742 : w.InvariantPairApproximation sc Q g)
    {ζ : ResidueCellEstimate w sc q' g} (hζ : ResidueMomentBounds ζ) {X : characteristic_locus → Δ} (hX : siegel_uniformization_1 X) :
    profile_comparison sc.n a g - neg_mul_error_bound sc 1 - 10 * δ * ScaleDominates ≤ matrix_family_bilinear_form (y.Y X) (ζ.Y fun o => χ (X o)) := by
  classical
  obtain ⟨h_loc_434, -, h_loc_6344⟩ := hT
  obtain ⟨h_loc_20402, h_le_6341⟩ := FiniteMeasureSum_3.small sc.T sc.e h_loc_434 h_loc_6344
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_loc_434
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  clear h_loc_434
  have exists_log_height_bound_of_monic : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := FiniteMeasureSum_3.coordinate_estimate_bound h_loc_22210
  have h_le_7962 : Real.log Q ≤ sc.T / 2 := h_loc_21966.trans exists_log_height_bound_of_monic
  set X' : characteristic_locus → ZMod q' := fun o => χ (X o) with hX'
  have h_loc_24996 : observable_relation X' X := fun ω ω' hω => by simp only [hX', hω]
  have h_loc_6201 : siegel_uniformization_1 X' := siegel_uniformization_1.comp hX hχ
  obtain ⟨B, h_ne_zero_1238, hBX⟩ := PrimeLocalAnalysis.exists_independent_subset_rank_bound (ZMod Q) hX.1
  have h_loc_17673 : siegel_uniformization_1 (exi_114 B X) := uniform_pair_iff.2 ⟨h_ne_zero_1238, hX, hBX⟩
  have h_loc_5815 : siegel_uniformization_1 (exi_114 B X') :=
    uniform_pair_iff.2 ⟨h_ne_zero_1238, h_loc_6201, hBX.mono (fun _ _ hω => hω) h_loc_24996⟩
  set B' : characteristic_locus → ZMod Q := fun o => B o + ((χ (X o)).val : ZMod Q) with hB'
  have h_loc_9042 : siegel_uniformization_1 (exi_114 B' X) := by
    let e : ZMod Q × Δ ≃ ZMod Q × Δ :=
      { toFun := fun p => (p.1 + ((χ p.2).val : ZMod Q), p.2)
        invFun := fun p => (p.1 - ((χ p.2).val : ZMod Q), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact siegel_uniformization_1.comp h_loc_17673 (PrimeLocalAnalysis.uniform_fibers_of_equiv e)
  have h_loc_5448 : siegel_uniformization_1 B' := (uniform_pair_iff.1 h_loc_9042).1
  have hB'X : Indep B' X := (uniform_pair_iff.1 h_loc_9042).2.2
  have h_loc_16413 : dist (MatrixParameterBounds.Y B ⊞₂ y.Y X) (MatrixParameterBounds.Y B' ⊞₂ y.Y X) ≤ δ := h.2 B X h_loc_17673
  have hδ : 0 ≤ δ := le_trans dist_nonneg h_loc_16413
  have h_loc_20222 : valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X') = B' := by
    funext o
    simp [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, hB', hX']
  have hc := ζ.cell Q hQ h_le_7962 h_arg_2742 B X' h_loc_5815
  rw [h_loc_20222] at hc
  set F : w.A.M.F := witt_lift_matrix_condition w.A.toNormalizedMeasureAction B with hF
  have h_loc_20310 : mem_polar_cone_1 F := mem_polar_cone_of_local h_ne_zero_1238.1
  have h_loc_4846 : bou_100 B F := bounded_parameter_set_of_loc h_ne_zero_1238.1
  have h_loc_10387 : mem_polar_cone_1 (MatrixParameterBounds.Y B) := mem_polar_cone_of_action_eq_zero (A := w.A) (MatrixParameterBounds.mean B h_ne_zero_1238)
  have h_loc_22037 : mem_polar_cone_1 (MatrixParameterBounds.Y B ⊞₂ F) := by
    refine mem_polar_cone_of_action_eq_zero (A := w.A) ?_
    rw [Mri_100.filtration_sum_projection, MatrixParameterBounds.mean B h_ne_zero_1238, h_loc_20310.mul_volume_ball_le_lintegral_of_circle_average, add_zero]
  have h_mem_2469 : bou_100 X (ζ.Y X') := FiniteMeasureSum_3.bounded_parameter_of_observable_relation h_loc_24996 (ζ.fix X' h_loc_6201)
  have scaled_corrections_mem_valuation_subring := (polar_cone_of_indep hBX h_loc_10387 h_loc_20310 h_loc_22037 (MatrixParameterBounds.fix B h_ne_zero_1238) h_loc_4846 (y.fix X hX) h_mem_2469).2.1
  have BinaryPolynomial_1 := (polar_cone_of_indep hBX h_loc_10387 h_loc_20310 h_loc_22037 (MatrixParameterBounds.fix B h_ne_zero_1238) h_loc_4846 (y.fix X hX) (FiniteMeasureSum_3.bounded_parameter_set_at_zero X)).2.1
  rw [box_zero_eq_top, bilinear_form_zero_right, add_zero] at BinaryPolynomial_1
  have h_loc_17925 : mem_polar_cone_1 (MatrixParameterBounds.Y B') := mem_polar_cone_of_action_eq_zero (A := w.A) (MatrixParameterBounds.mean B' h_loc_5448)
  have h_loc_17079 : mem_polar_cone_1 (h_arg_2742.Y B') := mem_polar_cone_of_action_eq_zero (A := w.A) (h_arg_2742.mean B' h_loc_5448)
  have h_loc_2195 : mem_polar_cone_1 (MatrixParameterBounds.Y B' ⊞₂ h_arg_2742.Y B') := by
    refine mem_polar_cone_of_action_eq_zero (A := w.A) ?_
    rw [Mri_100.filtration_sum_projection, MatrixParameterBounds.mean B' h_loc_5448, h_arg_2742.mean B' h_loc_5448, add_zero]
  have finite_place_chordal_distance_properties := (polar_cone_of_indep hB'X h_loc_17925 h_loc_17079 h_loc_2195 (MatrixParameterBounds.fix B' h_loc_5448) (h_arg_2742.fix B' h_loc_5448) (y.fix X hX)
    (FiniteMeasureSum_3.bounded_parameter_set_at_zero X)).2.1
  rw [box_zero_eq_top, bilinear_form_zero_right, add_zero] at finite_place_chordal_distance_properties
  set Y := MatrixParameterBounds.Y B ⊞₂ y.Y X with hY
  have ist_101 := pairing_sub_profile_bound Y (h_arg_2742.Y B' ⊞₂ F) (ζ.Y X' ⊞₂ F)
  have ite_101 := pairing_box_add_of_opposite Y (h_arg_2742.Y B') F
  have ite_102 := pairing_sub_profile_bound (h_arg_2742.Y B') Y (MatrixParameterBounds.Y B' ⊞₂ y.Y X)
  rw [matrix_family_pairing_comm (h_arg_2742.Y B') Y, matrix_family_pairing_comm (h_arg_2742.Y B') (MatrixParameterBounds.Y B' ⊞₂ y.Y X), finite_place_chordal_distance_properties] at ite_102
  have fou_104 := MatrixParameterBounds.pairing_sub_profile_bound w h_arg_2742 h_loc_5448
  have iterate_five_apply := h_arg_2742.abs_sq_sub_profile_le w h_loc_5448
  have h_le_7983 : isi_100 (h_arg_2742.Y B') ≤ 2 * ScaleDominates := by
    have h0 := matrix_norm_nonneg (h_arg_2742.Y B')
    have h1 := (abs_le.1 iterate_five_apply).2
    nlinarith
  have h_loc_24771 : isi_100 Y ≤ 3 * √sc.T := by
    have h1 := FiniteMeasureSum_3.uniformization_weighted_bound (MatrixParameterBounds.Y B) (y.Y X)
    have h2 := MatrixParameterBounds.exists_uniform_weight_power_bound w h_ne_zero_1238
    have h3 := hy X hX
    rw [← Real.sqrt_eq_rpow] at h3
    rw [hY]
    linarith
  have P1' : matrix_family_bilinear_form Y (ζ.Y X' ⊞₂ F) = matrix_family_bilinear_form (MatrixParameterBounds.Y B) F + matrix_family_bilinear_form (y.Y X) (ζ.Y X') := by
    rw [binary_sum_comm (ζ.Y X') F]
    exact scaled_corrections_mem_valuation_subring
  rw [P1'] at ist_101
  have exists_normalized_moment_derivative : isi_100 Y * dist (h_arg_2742.Y B' ⊞₂ F) (ζ.Y X' ⊞₂ F) ≤ 3 * √sc.T / sc.T := by
    calc isi_100 Y * dist (h_arg_2742.Y B' ⊞₂ F) (ζ.Y X' ⊞₂ F) ≤ 3 * √sc.T * (1 / sc.T) :=
          mul_le_mul h_loc_24771 hc dist_nonneg (by positivity)
      _ = 3 * √sc.T / sc.T := by ring
  have has_deriv_at_linear_mul_difference : isi_100 (h_arg_2742.Y B') * dist Y (MatrixParameterBounds.Y B' ⊞₂ y.Y X) ≤ 2 * ScaleDominates * δ :=
    mul_le_mul h_le_7983 h_loc_16413 dist_nonneg (by linarith)
  have hlo_101 : neg_mul_error_bound sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  rw [hlo_101]
  have a1 := abs_le.1 ist_101
  have a3 := abs_le.1 ite_102
  have le_one_sub_inv_mul := abs_le.1 fou_104
  have h_loc_17525 : 0 ≤ δ * ScaleDominates := mul_nonneg hδ (by linarith)
  linarith [a1.1, a1.2, a3.1, a3.2, le_one_sub_inv_mul.1, le_one_sub_inv_mul.2]

variable {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 400000 in
theorem modular_family_comparison (hT : modular_divisibility_data_condition_1 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {ScaleDominates : ℝ} (h_le_2509 : 1 ≤ ScaleDominates)
    (h_le_6100 : ScaleDominates ≤ sc.T ^ (1 / 1000 : ℝ)) {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)]
    {as integral_and_residue_independent : σ → ℕ → ℝ → ℝ≥0} (hga : ∀ α, profile_comparison sc.n (as α) (as α) ≤ ScaleDominates ^ 2)
    (hgg : ∀ α, profile_comparison sc.n (integral_and_residue_independent α) (integral_and_residue_independent α) ≤ ScaleDominates ^ 2)
    (MatrixParameterBounds : ∀ α, w.InvariantPairApproximation sc (Q α) (as α)) (y : Inv_100 w (∀ α, ZMod (q α)))
    (hy : ∀ X : characteristic_locus → ∀ α, ZMod (q α), siegel_uniformization_1 X → isi_100 (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) {δ : ℝ}
    (h : Le combine_residue_families_1 (Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100) y (δ * √(Fintype.card σ)))
    (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) (h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_arg_2742 : ∀ α, w.InvariantPairApproximation sc (Q α) (integral_and_residue_independent α)) {ζ : ∀ α, ResidueCellEstimate w sc (q α) (integral_and_residue_independent α)}
    (hζ : ∀ α, ResidueMomentBounds (ζ α)) {X : characteristic_locus → ∀ α, ZMod (q α)} (hX : siegel_uniformization_1 X) :
    ∑ α, profile_comparison sc.n (as α) (integral_and_residue_independent α) - (neg_mul_error_bound sc 1 + 10 * δ * ScaleDominates) * Fintype.card σ ≤
      matrix_family_bilinear_form (y.Y X) ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X) := by
  classical
  obtain ⟨h_loc_434, -, h_loc_6344⟩ := hT
  obtain ⟨h_loc_20402, h_le_6341⟩ := FiniteMeasureSum_3.small sc.T sc.e h_loc_434 h_loc_6344
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_loc_434
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  clear h_loc_434
  have exists_log_height_bound_of_monic : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := FiniteMeasureSum_3.coordinate_estimate_bound h_loc_22210
  set N : ℝ := (Fintype.card σ : ℝ) with hN
  have lie_103 : 0 ≤ N := Nat.cast_nonneg _
  have hsN : √N ≤ N := FiniteMeasureSum_3.sqrt_nat_cast_le _
  have h_loc_9000 : √N * √N = N := Real.mul_self_sqrt lie_103
  have h_le_7155 : 0 ≤ √N := Real.sqrt_nonneg N
  have h_loc_23778 : 0 ≤ √sc.T := Real.sqrt_nonneg _
  obtain ⟨B, h_ne_zero_1238, hBX⟩ := PrimeLocalAnalysis.exists_independent_subset_rank_bound (∀ α, ZMod (Q α)) hX.1
  have h_loc_17673 : siegel_uniformization_1 (exi_114 B X) := uniform_pair_iff.2 ⟨h_ne_zero_1238, hX, hBX⟩
  set B' : characteristic_locus → ∀ α, ZMod (Q α) := fun o => combine_residue_families_1 (B o) (X o) with hB'
  have h_loc_9042 : siegel_uniformization_1 (exi_114 B' X) := by
    let e : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun p => (combine_residue_families_1 p.1 p.2, p.2)
        invFun := fun p => (fun α => p.1 α - ((p.2 α).val : ZMod (Q α)), p.2)
        left_inv := fun p => by ext α <;> simp [combine_residue_families_1]
        right_inv := fun p => by ext α <;> simp [combine_residue_families_1] }
    exact siegel_uniformization_1.comp h_loc_17673 (PrimeLocalAnalysis.uniform_fibers_of_equiv e)
  have h_loc_5448 : siegel_uniformization_1 B' := (uniform_pair_iff.1 h_loc_9042).1
  have hB'X : Indep B' X := (uniform_pair_iff.1 h_loc_9042).2.2
  have hBc := (joint_iff_marginals_and_independence (E := fun α ω => B ω α)).1 h_ne_zero_1238
  have h_le_3040 := (joint_iff_marginals_and_independence (E := fun α ω => B' ω α)).1 h_loc_5448
  have h_loc_10340 : siegel_uniformization_1 (fun ω α => (B ω α, X ω α)) :=
    siegel_uniformization_1.comp h_loc_17673 (PrimeLocalAnalysis.uniform_fibers_of_equiv
      ({ toFun := fun p α => (p.1 α, p.2 α)
         invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } :
        (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ ∀ α, ZMod (Q α) × ZMod (q α)))
  obtain ⟨h_loc_21258, h_ne_5⟩ := (joint_iff_marginals_and_independence (E := fun α ω => (B ω α, X ω α))).1 h_loc_10340
  have h_loc_8274 : ∀ α, siegel_uniformization_1 fun o => X o α := fun α => (uniform_pair_iff.1 (h_loc_21258 α)).2.1
  have h_loc_16413 : dist ((Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).Y B ⊞₂ y.Y X)
      ((Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).Y B' ⊞₂ y.Y X) ≤ δ * √N := h.2 B X h_loc_17673
  have hδ : 0 ≤ δ * √N := le_trans dist_nonneg h_loc_16413
  have h_loc_17525 : 0 ≤ δ * N := by
    by_cases hN' : N = 0
    · simp [hN']
    · have hpos : 0 < √N := Real.sqrt_pos.2 (lt_of_le_of_ne lie_103 (Ne.symm hN'))
      have h0 : 0 * √N ≤ δ * √N := by simpa using hδ
      exact mul_nonneg (le_of_mul_le_mul_right h0 hpos) lie_103
  set F : w.A.M.F := witt_lift_matrix_condition w.A.toNormalizedMeasureAction B with hF
  have h_loc_20310 : mem_polar_cone_1 F := mem_polar_cone_of_local h_ne_zero_1238.1
  have h_loc_4846 : bou_100 B F := bounded_parameter_set_of_loc h_ne_zero_1238.1
  have h_loc_10387 : mem_polar_cone_1 ((Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).Y B) :=
    mem_polar_cone_of_action_eq_zero (A := w.A) ((Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).mean B h_ne_zero_1238)
  have h_loc_22037 : mem_polar_cone_1 ((Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).Y B ⊞₂ F) := by
    refine mem_polar_cone_of_action_eq_zero (A := w.A) ?_
    rw [Mri_100.filtration_sum_projection, (Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).mean B h_ne_zero_1238, h_loc_20310.mul_volume_ball_le_lintegral_of_circle_average, add_zero]
  have scaled_corrections_mem_valuation_subring := (polar_cone_of_indep hBX h_loc_10387 h_loc_20310 h_loc_22037 ((Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).fix B h_ne_zero_1238) h_loc_4846
    (y.fix X hX) ((Inv_100.wei_100 fun α => (ζ α).toInv_100).fix X hX)).2.1
  have BinaryPolynomial_1 := (polar_cone_of_indep hBX h_loc_10387 h_loc_20310 h_loc_22037 ((Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).fix B h_ne_zero_1238) h_loc_4846
    (y.fix X hX) (FiniteMeasureSum_3.bounded_parameter_set_at_zero X)).2.1
  rw [box_zero_eq_top, bilinear_form_zero_right, add_zero] at BinaryPolynomial_1
  have h_loc_17925 : mem_polar_cone_1 ((Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).Y B') :=
    mem_polar_cone_of_action_eq_zero (A := w.A) ((Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).mean B' h_loc_5448)
  have h_loc_17079 : mem_polar_cone_1 ((Inv_100.wei_100 fun α => (h_arg_2742 α).toEquivariantApproximation.toInv_100).Y B') :=
    mem_polar_cone_of_action_eq_zero (A := w.A) ((Inv_100.wei_100 fun α => (h_arg_2742 α).toEquivariantApproximation.toInv_100).mean B' h_loc_5448)
  have h_loc_2195 : mem_polar_cone_1 ((Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).Y B' ⊞₂
      (Inv_100.wei_100 fun α => (h_arg_2742 α).toEquivariantApproximation.toInv_100).Y B') := by
    refine mem_polar_cone_of_action_eq_zero (A := w.A) ?_
    rw [Mri_100.filtration_sum_projection, (Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).mean B' h_loc_5448,
      (Inv_100.wei_100 fun α => (h_arg_2742 α).toEquivariantApproximation.toInv_100).mean B' h_loc_5448, add_zero]
  have finite_place_chordal_distance_properties := (polar_cone_of_indep hB'X h_loc_17925 h_loc_17079 h_loc_2195 ((Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).fix B' h_loc_5448)
    ((Inv_100.wei_100 fun α => (h_arg_2742 α).toEquivariantApproximation.toInv_100).fix B' h_loc_5448) (y.fix X hX) (FiniteMeasureSum_3.bounded_parameter_set_at_zero X)).2.1
  rw [box_zero_eq_top, bilinear_form_zero_right, add_zero] at finite_place_chordal_distance_properties
  have h_loc_3053 : ∀ α, (MatrixParameterBounds α).Y (fun o => B' o α) ∈ parameter_fiber_set w.A (fun o => B' o α) :=
    fun α => ⟨(MatrixParameterBounds α).fix _ (h_le_3040.1 α), (MatrixParameterBounds α).mean _ (h_le_3040.1 α)⟩
  have h_loc_10348 : ∀ α, (h_arg_2742 α).Y (fun o => B' o α) ∈ parameter_fiber_set w.A (fun o => B' o α) :=
    fun α => ⟨(h_arg_2742 α).fix _ (h_le_3040.1 α), (h_arg_2742 α).mean _ (h_le_3040.1 α)⟩
  have height_condition_finitely_generated_subfield : matrix_family_bilinear_form ((Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).Y B') ((Inv_100.wei_100 fun α => (h_arg_2742 α).toEquivariantApproximation.toInv_100).Y B') =
      ∑ α, matrix_family_bilinear_form ((MatrixParameterBounds α).Y fun o => B' o α) ((h_arg_2742 α).Y fun o => B' o α) :=
    FiniteMeasureSum_3.joint_fiber_pairing h_le_3040.2 h_loc_3053 h_loc_10348
  have exists_embedding_of_dvd_discr : isi_100 ((Inv_100.wei_100 fun α => (h_arg_2742 α).toEquivariantApproximation.toInv_100).Y B') ^ 2 =
      ∑ α, isi_100 ((h_arg_2742 α).Y fun o => B' o α) ^ 2 := by
    rw [← pairing_self_eq_norm_sq]
    simp only [← pairing_self_eq_norm_sq]
    exact FiniteMeasureSum_3.joint_fiber_pairing h_le_3040.2 h_loc_10348 h_loc_10348
  have h_loc_5785 : ∀ α, (MatrixParameterBounds α).Y (fun o => B o α) ∈ parameter_fiber_set w.A (fun o => B o α) :=
    fun α => ⟨(MatrixParameterBounds α).fix _ (hBc.1 α), (MatrixParameterBounds α).mean _ (hBc.1 α)⟩
  have is_admissible_complex_tuple : isi_100 ((Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).Y B) ^ 2 =
      ∑ α, isi_100 ((MatrixParameterBounds α).Y fun o => B o α) ^ 2 := by
    rw [← pairing_self_eq_norm_sq]
    simp only [← pairing_self_eq_norm_sq]
    exact FiniteMeasureSum_3.joint_fiber_pairing hBc.2 h_loc_5785 h_loc_5785
  have hcell : ∀ α, dist ((h_arg_2742 α).Y (fun o => B' o α) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => B o α))
      ((ζ α).Y (fun o => X o α) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => B o α)) ≤ 1 / sc.T := by
    intro α
    have hc := (ζ α).cell (Q α) (hQ α) ((h_loc_21966 α).trans exists_log_height_bound_of_monic) (h_arg_2742 α) (fun o => B o α) (fun o => X o α) (h_loc_21258 α)
    have h_loc_20222 : valuation_of_directional_difference (fun o => B o α) (exists_uniform_adjoint_residual_bound fun o => X o α) = fun o => B' o α := by
      funext o
      simp [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, hB', combine_residue_families_1]
    rwa [h_loc_20222] at hc
  have h_loc_13100 : ∀ α, observable_relation (fun o => B' o α) (fun ω => (B ω α, X ω α)) := by
    intro α ω ω' hω
    simp only [Prod.mk.injEq] at hω
    simp [hB', combine_residue_families_1, hω.1, hω.2]
  have spec_sup_to_inverse : ∀ α, observable_relation (fun o => B o α) (fun ω => (B ω α, X ω α)) := by
    intro α ω ω' hω
    simp only [Prod.mk.injEq] at hω
    exact hω.1
  have variable_mem_family : ∀ α, observable_relation (fun o => X o α) (fun ω => (B ω α, X ω α)) := by
    intro α ω ω' hω
    simp only [Prod.mk.injEq] at hω
    exact hω.2
  have mu : ∀ α, (h_arg_2742 α).Y (fun o => B' o α) ∈ parameter_fiber_set w.A (fun ω => (B ω α, X ω α)) :=
    fun α => ⟨FiniteMeasureSum_3.bounded_parameter_of_observable_relation (h_loc_13100 α) ((h_arg_2742 α).fix _ (h_le_3040.1 α)), (h_arg_2742 α).mean _ (h_le_3040.1 α)⟩
  have matrix_coordinate_polynomial_of_nondegenerate : ∀ α, witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => B o α) ∈ parameter_fiber_set w.A (fun ω => (B ω α, X ω α)) :=
    fun α => ⟨FiniteMeasureSum_3.bounded_parameter_of_observable_relation (spec_sup_to_inverse α) (bounded_parameter_set_of_loc (hBc.1 α).1), (mem_polar_cone_of_local (hBc.1 α).1).mul_volume_ball_le_lintegral_of_circle_average⟩
  have prime_ideal_matrix_lift : ∀ α, (ζ α).Y (fun o => X o α) ∈ parameter_fiber_set w.A (fun ω => (B ω α, X ω α)) :=
    fun α => ⟨FiniteMeasureSum_3.bounded_parameter_of_observable_relation (variable_mem_family α) ((ζ α).fix _ (h_loc_8274 α)), (ζ α).mean _ (h_loc_8274 α)⟩
  have h_ne_zero_193 : F = prime_power_fiber_scaling_finset_sum Finset.univ (fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => B o α)) :=
    (sum_character_eq_joint_condition w.A hBc.2 (fun α => (hBc.1 α).1)).symm
  have maximal_valuation_difference : (Inv_100.wei_100 fun α => (h_arg_2742 α).toEquivariantApproximation.toInv_100).Y B' ⊞₂ F =
      prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (h_arg_2742 α).Y (fun o => B' o α) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => B o α)) := by
    rw [h_ne_zero_193]
    exact (com_125.dist_character_sum_le_1 w.A h_ne_5 mu matrix_coordinate_polynomial_of_nondegenerate).2
  have has_prescribed_valuation_weights_1 : (Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X ⊞₂ F =
      prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (ζ α).Y (fun o => X o α) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => B o α)) := by
    rw [h_ne_zero_193]
    exact (com_125.dist_character_sum_le_1 w.A h_ne_5 prime_ideal_matrix_lift matrix_coordinate_polynomial_of_nondegenerate).2
  have h_loc_12723 := (com_125.dist_character_sum_le_1 w.A h_ne_5 (fun α => (box_cone_of_observable w.A _).box _ (mu α) _ (matrix_coordinate_polynomial_of_nondegenerate α))
    (fun α => (box_cone_of_observable w.A _).box _ (prime_ideal_matrix_lift α) _ (matrix_coordinate_polynomial_of_nondegenerate α))).1
  have h_loc_5726 : dist ((Inv_100.wei_100 fun α => (h_arg_2742 α).toEquivariantApproximation.toInv_100).Y B' ⊞₂ F)
      ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X ⊞₂ F) ≤ √N / sc.T := by
    rw [maximal_valuation_difference, has_prescribed_valuation_weights_1]
    have hs : ∑ α, dist ((h_arg_2742 α).Y (fun o => B' o α) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => B o α))
        ((ζ α).Y (fun o => X o α) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => B o α)) ^ 2 ≤ N * (1 / sc.T) ^ 2 := by
      calc _ ≤ ∑ _α : σ, (1 / sc.T) ^ 2 :=
            Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (hcell α) 2
        _ = N * (1 / sc.T) ^ 2 := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [← h_loc_12723] at hs
    have hc0 : 0 ≤ √N / sc.T := div_nonneg h_le_7155 adj_101.le
    have hcs : (√N / sc.T) ^ 2 = N * (1 / sc.T) ^ 2 := by
      rw [div_pow, Real.sq_sqrt lie_103]
      ring
    have has_matrix_derivative_at_ratio := dist_nonneg (x := prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (h_arg_2742 α).Y (fun o => B' o α) ⊞₂
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => B o α))) (y := prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (ζ α).Y (fun o => X o α) ⊞₂
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => B o α)))
    nlinarith
  have h_le_7983 : isi_100 ((Inv_100.wei_100 fun α => (h_arg_2742 α).toEquivariantApproximation.toInv_100).Y B') ≤ 2 * ScaleDominates * √N := by
    have hs1 : ∑ α, isi_100 ((h_arg_2742 α).Y fun o => B' o α) ^ 2 ≤ N * (4 * ScaleDominates ^ 2) := by
      calc _ ≤ ∑ _α : σ, 4 * ScaleDominates ^ 2 := Finset.sum_le_sum fun α _ => by
            have h1 := (abs_le.1 ((h_arg_2742 α).abs_sq_sub_profile_le w (h_le_3040.1 α))).2
            have h2 := hgg α
            nlinarith
        _ = N * (4 * ScaleDominates ^ 2) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [← exists_embedding_of_dvd_discr] at hs1
    have h0 := matrix_norm_nonneg ((Inv_100.wei_100 fun α => (h_arg_2742 α).toEquivariantApproximation.toInv_100).Y B')
    have hc0 : 0 ≤ 2 * ScaleDominates * √N := mul_nonneg (by linarith) h_le_7155
    nlinarith
  have h_loc_13463 : isi_100 ((Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).Y B) ≤ 2 * √N * √sc.T := by
    have hs1 : ∑ α, isi_100 ((MatrixParameterBounds α).Y fun o => B o α) ^ 2 ≤ N * (4 * sc.T) := by
      calc _ ≤ ∑ _α : σ, 4 * sc.T := Finset.sum_le_sum fun α _ => by
            have h1 := (MatrixParameterBounds α).exists_uniform_weight_power_bound w (hBc.1 α)
            have h2 := matrix_norm_nonneg ((MatrixParameterBounds α).Y fun o => B o α)
            have h3 := Real.sq_sqrt adj_101.le
            nlinarith
        _ = N * (4 * sc.T) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [← is_admissible_complex_tuple] at hs1
    have h0 := matrix_norm_nonneg ((Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).Y B)
    have hc0 : 0 ≤ 2 * √N * √sc.T := by positivity
    have hsq : (2 * √N * √sc.T) ^ 2 = N * (4 * sc.T) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt lie_103, Real.sq_sqrt adj_101.le]
      ring
    have h4 := Real.sqrt_le_sqrt hs1
    rwa [Real.sqrt_sq h0, ← hsq, Real.sqrt_sq hc0] at h4
  set Y := (Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).Y B ⊞₂ y.Y X with hY
  have h_loc_24771 : isi_100 Y ≤ 2 * √N * √sc.T + √sc.T := by
    have h1 := FiniteMeasureSum_3.uniformization_weighted_bound ((Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).Y B) (y.Y X)
    have h3 := hy X hX
    rw [← Real.sqrt_eq_rpow] at h3
    rw [hY]
    linarith
  have exists_normalized_moment_derivative : isi_100 Y * dist ((Inv_100.wei_100 fun α => (h_arg_2742 α).toEquivariantApproximation.toInv_100).Y B' ⊞₂ F)
      ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X ⊞₂ F) ≤ 3 * N * √sc.T / sc.T := by
    calc _ ≤ (2 * √N * √sc.T + √sc.T) * (√N / sc.T) := mul_le_mul h_loc_24771 h_loc_5726 dist_nonneg (by positivity)
      _ = (2 * (√N * √N) + √N) * √sc.T / sc.T := by ring
      _ ≤ 3 * N * √sc.T / sc.T := by
        rw [h_loc_9000]
        gcongr
        linarith
  have has_deriv_at_linear_mul_difference : isi_100 ((Inv_100.wei_100 fun α => (h_arg_2742 α).toEquivariantApproximation.toInv_100).Y B') *
      dist Y ((Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).Y B' ⊞₂ y.Y X) ≤ 2 * ScaleDominates * δ * N := by
    calc _ ≤ 2 * ScaleDominates * √N * (δ * √N) := mul_le_mul h_le_7983 h_loc_16413 dist_nonneg (mul_nonneg (by linarith) h_le_7155)
      _ = 2 * ScaleDominates * δ * (√N * √N) := by ring
      _ = 2 * ScaleDominates * δ * N := by rw [h_loc_9000]
  have hsum : ∑ α, profile_comparison sc.n (as α) (integral_and_residue_independent α) - N * (100 * sc.e * sc.T) ≤
      ∑ α, matrix_family_bilinear_form ((MatrixParameterBounds α).Y fun o => B' o α) ((h_arg_2742 α).Y fun o => B' o α) := by
    have h1 : ∑ α, (profile_comparison sc.n (as α) (integral_and_residue_independent α) - 100 * sc.e * sc.T) ≤
        ∑ α, matrix_family_bilinear_form ((MatrixParameterBounds α).Y fun o => B' o α) ((h_arg_2742 α).Y fun o => B' o α) :=
      Finset.sum_le_sum fun α _ => by
        have := (abs_le.1 ((MatrixParameterBounds α).pairing_sub_profile_bound w (h_arg_2742 α) (h_le_3040.1 α))).1
        linarith
    rw [Finset.sum_sub_distrib] at h1
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN] using h1
  have P1' : matrix_family_bilinear_form Y ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X ⊞₂ F) =
      matrix_family_bilinear_form ((Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).Y B) F + matrix_family_bilinear_form (y.Y X) ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X) := by
    rw [binary_sum_comm _ F]
    exact scaled_corrections_mem_valuation_subring
  have ist_101 := pairing_sub_profile_bound Y ((Inv_100.wei_100 fun α => (h_arg_2742 α).toEquivariantApproximation.toInv_100).Y B' ⊞₂ F)
    ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X ⊞₂ F)
  rw [P1'] at ist_101
  have ite_101 := pairing_box_add_of_opposite Y ((Inv_100.wei_100 fun α => (h_arg_2742 α).toEquivariantApproximation.toInv_100).Y B') F
  have ite_102 := pairing_sub_profile_bound ((Inv_100.wei_100 fun α => (h_arg_2742 α).toEquivariantApproximation.toInv_100).Y B') Y
    ((Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).Y B' ⊞₂ y.Y X)
  rw [matrix_family_pairing_comm _ Y, matrix_family_pairing_comm _ ((Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).Y B' ⊞₂ y.Y X), finite_place_chordal_distance_properties, height_condition_finitely_generated_subfield] at ite_102
  have hlo_101 : neg_mul_error_bound sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  rw [hlo_101]
  have a1 := abs_le.1 ist_101
  have a3 := abs_le.1 ite_102
  have shifted_commutator_sandwich_eq_zero : 0 ≤ δ * N * ScaleDominates := mul_nonneg h_loc_17525 (by linarith)
  have mul_106 := mul_le_mul_of_nonneg_right h_le_6341 lie_103
  have t2 : matrix_family_bilinear_form Y ((Inv_100.wei_100 fun α => (h_arg_2742 α).toEquivariantApproximation.toInv_100).Y B') + matrix_family_bilinear_form ((Inv_100.wei_100 fun α => (MatrixParameterBounds α).toEquivariantApproximation.toInv_100).Y B) F ≤
      matrix_family_bilinear_form Y ((Inv_100.wei_100 fun α => (h_arg_2742 α).toEquivariantApproximation.toInv_100).Y B' ⊞₂ F) := by
    rw [← BinaryPolynomial_1]
    exact ite_101
  have t1 := a1.2
  have matrix_submodule_bound_combined := a3.1
  have integral_base_of_positive_level : ∑ α, profile_comparison sc.n (as α) (integral_and_residue_independent α) - N * (100 * sc.e * sc.T) - 2 * ScaleDominates * δ * N ≤
      matrix_family_bilinear_form Y ((Inv_100.wei_100 fun α => (h_arg_2742 α).toEquivariantApproximation.toInv_100).Y B') := by linarith
  have valuation_of_lie_reduction_1 : ∑ α, profile_comparison sc.n (as α) (integral_and_residue_independent α) - N * (100 * sc.e * sc.T) - 2 * ScaleDominates * δ * N - 3 * N * √sc.T / sc.T ≤
      matrix_family_bilinear_form (y.Y X) ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X) := by linarith
  linear_combination valuation_of_lie_reduction_1 + mul_106 + 8 * shifted_commutator_sandwich_eq_zero

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

