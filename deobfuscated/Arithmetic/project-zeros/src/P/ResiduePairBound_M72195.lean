module
public import P.CoprimeUltrascaleEstimate_M41127
public import P.SiegelProjectionBound_M30320
public import P.SmoothHomogeneousPresentation_M40442
public import P.ExistsUniformWeightPowerBound_M38826

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.LogarithmicWeights_1.ResidueExponentialBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem residue_pair_bound_1 {w : com_125.FlatUltrafilterModel} {S : RationalUltrascale} {Q Q₂ q : ℕ} [NeZero Q] [NeZero Q₂] [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation S Q a) (J₂ : w.InvariantPairApproximation S Q₂ a) {B : characteristic_locus → ZMod Q} {X : characteristic_locus → ZMod q}
    {D : characteristic_locus → ZMod Q₂} (hBX : siegel_uniformization_1 (exi_114 B X)) (hD : siegel_uniformization_1 D) (h_loc_20039 : Indep D (exi_114 B X))
    (hQ₂ : 4 * (Q : ℝ) ≤ S.τ * Q₂) (hcard : (Q₂ : ℝ) ≤ Real.exp S.T) (h_loc_1783 : 4 * (q : ℝ) ≤ Q) {o : ℝ}
    (hip : matrix_family_bilinear_form (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤ o) :
    siegel_uniformization_1 (exi_114 (fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂)) X) ∧
      dist (filtration_level_condition_bounded_filtration_map X (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B))
        (filtration_level_condition_bounded_filtration_map X (J₂.Y (valuation_of_directional_difference (fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂)) (exists_uniform_adjoint_residual_bound X)) ⊞₂
          witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂)))) ≤
        (70 * S.e + 20 * exists_uniform_approximation_exponent (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T) +
          Real.sqrt (2 * o + 2 * (70 * S.e + 20 * exists_uniform_approximation_exponent (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T) *
            Real.sqrt (Real.log Q)) := by
  classical
  set V : characteristic_locus → ZMod Q := valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X) with h_arg_13208
  set B₂ : characteristic_locus → ZMod Q₂ := fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂) with h_arg_10746
  set W : characteristic_locus → ZMod Q₂ := valuation_of_directional_difference D (exists_uniform_adjoint_residual_bound V) with h_loc_14994
  set W' : characteristic_locus → ZMod Q₂ := valuation_of_directional_difference B₂ (exists_uniform_adjoint_residual_bound X) with h_arg_11844
  have hB : siegel_uniformization_1 B := ((uniform_pair_iff).1 hBX).1
  have hX : siegel_uniformization_1 X := ((uniform_pair_iff).1 hBX).2.1
  have h_loc_14088 : Indep B X := ((uniform_pair_iff).1 hBX).2.2
  have hV : siegel_uniformization_1 V := siegel_uniformization_1.exists_level_three_translate (siegel_uniformization_1.siegel_uniformization_add_right_function hBX (fun x : ZMod q => (((x.val : ℤ)) : ZMod Q)))
  have h_le_6571 : observable_relation V (exi_114 B X) := by
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    simp only [h_arg_13208, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, h.1, h.2]
  have h_loc_3782 : Indep D V := h_loc_20039.mono (fun _ _ h => h) h_le_6571
  have h_loc_2585 : Indep D (exists_uniform_adjoint_residual_bound V) := h_loc_20039.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [exists_uniform_adjoint_residual_bound, h_le_6571 ω ω' h])
  have hW : siegel_uniformization_1 W := siegel_uniformization_1.exists_level_three_translate (siegel_uniformization_1.siegel_uniformization_add_right_function ((uniform_pair_iff).2 ⟨hD, hV, h_loc_3782⟩)
    (fun v : ZMod Q => (((v.val : ℤ)) : ZMod Q₂)))
  have h_loc_12909 : siegel_uniformization_1 (exi_114 D (exi_114 B X)) := (uniform_pair_iff).2 ⟨hD, hBX, h_loc_20039⟩
  have h_loc_6819 : siegel_uniformization_1 (exi_114 B₂ (exi_114 B X)) :=
    siegel_uniformization_1.siegel_uniformization_add_right_function h_loc_12909 (fun uniform_arithmetic_bounds : ZMod Q × ZMod q => (((uniform_arithmetic_bounds.1.val : ℕ)) : ZMod Q₂))
  have hB₂ : siegel_uniformization_1 B₂ := ((uniform_pair_iff).1 h_loc_6819).1
  have h_loc_17108 : siegel_uniformization_1 (exi_114 B₂ X) := (uniform_pair_iff).2 ⟨hB₂, hX,
    ((uniform_pair_iff).1 h_loc_6819).2.2.mono (fun _ _ h => h) (fun ω ω' h => by
      simp only [Prod.mk.injEq] at h; exact h.2)⟩
  have hW' : siegel_uniformization_1 W' := siegel_uniformization_1.exists_level_three_translate (siegel_uniformization_1.siegel_uniformization_add_right_function h_loc_17108 (fun x : ZMod q => (((x.val : ℤ)) : ZMod Q₂)))
  have hτ := S.tau_pos
  have he := S.ramification_index_pos
  have h_lt_421 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_loc_4401 : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have h_mem_1226 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hunit : dist (J₂.Y W ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) (J.Y V ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) ≤ 50 * S.e := by
    refine ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.coprime_ultrascale_estimate w J₂ J (bounded_range_condition := 1) le_rfl (fun P _ => Nat.coprime_one_left _)
      hD.1 (by simpa [ZMod.card] using hcard) hV h_loc_3782.symm (fun d : ZMod Q₂ => ((d.val : ℕ) : ℤ)) hW ?_
    have h_loc_1740 := measure_lift_add_error_le (X := D) (V := exists_uniform_adjoint_residual_bound V) hD h_loc_2585 (m := Q) (fun ω => by
      have h1 : ((V ω).val : ℝ) < Q := by exact_mod_cast ZMod.val_lt (V ω)
      simp only [exists_uniform_adjoint_residual_bound]
      rw [abs_of_nonneg (by positivity)]
      push_cast
      exact h1.le)
    have hle : (Q : ℝ) / Q₂ ≤ S.τ / 4 := by
      rw [div_le_div_iff₀ h_loc_4401 (by norm_num)]
      linarith
    refine le_trans (le_of_eq ?_) (h_loc_1740.trans hle)
    simp [exists_uniform_adjoint_residual_bound, W]
  have h_loc_11946 : dist (J₂.Y W) (J₂.Y W') ≤ 20 * S.e + 20 * exists_uniform_approximation_exponent (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T := by
    refine FlatUltrafilterModel.InvariantPairApproximation.invariant_pair_approximation_comparison w J₂ J₂ hW hW' ?_ ?_
    · rw [div_le_iff₀ h_lt_421]; linarith
    · have h_loc_4556 : Indep B (exists_uniform_adjoint_residual_bound X) := h_loc_14088.mono (fun _ _ h => h) (fun ω ω' h => by simp only [exists_uniform_adjoint_residual_bound, h])
      have h_loc_1740 := measure_lift_add_error_le (X := B) (V := exists_uniform_adjoint_residual_bound X) hB h_loc_4556 (m := q) (fun ω => by
        have h1 : ((X ω).val : ℝ) < q := by exact_mod_cast ZMod.val_lt (X ω)
        simp only [exists_uniform_adjoint_residual_bound]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        exact h1.le)
      refine le_trans ?_ h_loc_1740
      unfold thi_100
      refine measureReal_mono (fun ω hω => ?_)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      intro eva_108
      apply hω
      have hne' : (((valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X) ω).val : ℤ)) = ((B ω).val : ℤ) + ((X ω).val : ℤ) := eva_108
      have h_loc_295 : W ω = W' ω := by
        show D ω + ((((valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) ω).val : ℤ) : ZMod Q₂) =
          (D ω + (((B ω).val : ℕ) : ZMod Q₂)) + (((X ω).val : ℤ) : ZMod Q₂)
        rw [hne']
        push_cast
        ring
      show (((W ω).val : ℤ)) = ((W' ω).val : ℤ)
      rw [h_loc_295]
  have height_bound_scaled_monomial : dist (J₂.Y W ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) (J₂.Y W' ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) ≤
      20 * S.e + 20 * exists_uniform_approximation_exponent (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T :=
    by
      refine (dist_translate_scaled_sum _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h_loc_11946
  have hd : dist (J.Y V ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) (J₂.Y W' ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) ≤
      70 * S.e + 20 * exists_uniform_approximation_exponent (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T := by
    have := dist_triangle (J.Y V ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) (J₂.Y W ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D)
      (J₂.Y W' ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D)
    rw [dist_comm] at hunit
    linarith
  have hXD : siegel_uniformization_1 (exi_114 X D) := (uniform_pair_iff).2 ⟨hX, hD,
    (h_loc_20039.mono (fun _ _ h => h) (fun ω ω' h => by simp only [Prod.mk.injEq] at h; exact h.2)).symm⟩
  have h_loc_5944 : Indep B (exi_114 D X) := (Indep.indep_pair_reassoc h_loc_20039 h_loc_14088).2
  have h_loc_19312 : Indep B (exi_114 X D) := h_loc_5944.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)
  have hU : siegel_uniformization_1 fun ω => (B ω, X ω, D ω) := (uniform_pair_iff).2 ⟨hB, hXD, h_loc_19312⟩
  have period_pairing_add_left_1 : bou_100 (exi_114 B X) (J.Y V) := bou_100.mono (J.fix V hV) h_le_6571
  have h_loc_6077 : bou_100 (exi_114 B₂ X) (J₂.Y W') := bou_100.mono (J₂.fix W' hW') (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [W', valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, h.1, h.2])
  have h_loc_6021 := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.siegel_projection_bound w.A hU (fun b : ZMod Q => (((b.val : ℕ)) : ZMod Q₂))
    (J.mean V hV) period_pairing_add_left_1 (J₂.mean W' hW') h_loc_6077 hd hip
  have h_le_2196 : H B = Real.log Q := by rw [siegel_uniformization_1.H hB, ZMod.card]
  rw [h_le_2196] at h_loc_6021
  exact ⟨h_loc_17108, h_loc_6021.2.1⟩

end ExtendedRiemannHypothesis_1.LogarithmicWeights_1.ResidueExponentialBounds
