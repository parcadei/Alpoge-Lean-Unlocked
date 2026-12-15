module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.IndependentFactorEstimate_M13521
public import P.IndepCoordRestrict_M21759
public import P.SqRpowEqRpowTwoMul_M15472

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_6

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

theorem truncated_approximation_bound (h_le_5931 : θ ≤ 1) (hT : modular_divisibility_data_condition_1 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (h_arg_285 : w.InvariantPairApproximation sc Q (fun m μ => min (a m μ) θ)) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_le_3885 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_arg_3946 : w.InvariantPairApproximation sc Q₂ (fun m μ => min (a m μ) θ)) {h_arg_13010 : ResidueCellEstimate w sc q (fun m μ => min (a m μ) θ)} (h_loc_3135 : ResidueMomentBounds h_arg_13010)
    {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X' o)) :
    dist (mat_100 w.A.toNormalizedMeasureAction 1 (h_arg_13010.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X' ⊞₂
        (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X'))
      (h_arg_13010.Y Z ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') ≤ neg_mul_error_bound sc 2 := by
  classical
  have int_109 : siegel_uniformization_1 Z := siegel_uniformization_1.exists_level_three_translate (E' := X') h_loc_11117
  have hX' : siegel_uniformization_1 X' := siegel_uniformization_1.snd (E := Z) h_loc_11117
  have hI : Indep Z X' := siegel_uniformization_1.alg_100 h_loc_11117
  have pol_110 : (1 : ℝ) ≤ sc.T := by
    exact le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hlo_172 : (q' : ℝ) ≤ q := by
    have : (q' : ℝ) ≤ (q' : ℝ) * sc.T ^ 4 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ pol_110)
    linarith
  have h_loc_1783 : (q : ℝ) ≤ Q := by
    have : (q : ℝ) ≤ (q : ℝ) * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ pol_110)
    linarith
  have h_loc_12463 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hf1 : ∀ V : characteristic_locus → ZMod q × ZMod q', siegel_uniformization_1 V → siegel_uniformization_1 fun o => (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) (V o) :=
    fun V hV => siegel_uniformization_1.exists_level_three_translate (siegel_uniformization_1.siegel_uniformization_add_right_function (E := fun o => (V o).1) (E' := fun o => (V o).2) hV (fun d : ZMod q' => ((d.val : ℕ) : ZMod q)))
  have hf2 : ∀ V : characteristic_locus → ZMod q × ZMod q', siegel_uniformization_1 V → siegel_uniformization_1 fun o => (fun v : ZMod q × ZMod q' => v.1) (V o) :=
    fun V hV => siegel_uniformization_1.exists_level_three_translate (E' := fun o => (V o).2) hV
  let self_adjoint_lie_projection_sum : Inv_100 w (ZMod q × ZMod q') := square_corner_bounds_map θ Prod.snd (h_arg_13010.toInv_100.exi_108 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hf1)
  let frame_residual : Inv_100 w (ZMod q × ZMod q') := square_corner_bounds_map θ Prod.snd (h_arg_13010.toInv_100.exi_108 (fun v : ZMod q × ZMod q' => v.1) hf2)
  have h_loc_19040 : SquareCornerBounds self_adjoint_lie_projection_sum frame_residual (neg_mul_error_bound sc 2) := by
    intro V hV
    have dedekind_valuation : siegel_uniformization_1 fun o => (V o).1 := hf2 V hV
    have double_le_scaled_pow : siegel_uniformization_1 fun o => (V o).2 := siegel_uniformization_1.snd (E := fun o => (V o).1) hV
    have hle_122 : H (fun o => (V o).2) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [double_le_scaled_pow.H, ZMod.card]
      calc Real.log (q' : ℝ) ≤ Real.log Q := Real.log_le_log h_loc_12463 (hlo_172.trans h_loc_1783)
        _ ≤ _ := h_loc_21966
    have key := invariant_pair_modulus_estimate (a := fun m μ => min (a m μ) θ) (θ := θ) (fun m μ => min_le_right _ _) h_le_5931 hQ h_loc_21966 hT h_arg_285
      hQ₂ h_le_3885 h_arg_3946 h_loc_3135 (β := fun o => (V o).2) double_le_scaled_pow.1 double_le_scaled_pow hle_122 dedekind_valuation (siegel_uniformization_1.alg_100 (E := fun o => (V o).1) (E' := fun o => (V o).2) hV)
      (fun d : ZMod q' => ((d.val : ℕ) : ℤ)) (fun d => by
        have wed_100 : ((d.val : ℕ) : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
        have : |(((d.val : ℕ) : ℤ) : ℝ)| = ((d.val : ℕ) : ℝ) := by push_cast; exact abs_of_nonneg (by positivity)
        rw [this]
        calc ((d.val : ℕ) : ℝ) * sc.T ^ 4 ≤ (q' : ℝ) * sc.T ^ 4 :=
              mul_le_mul_of_nonneg_right wed_100 (by positivity)
          _ ≤ (q : ℝ) := hq)
    have h_loc_20222 : valuation_of_directional_difference (fun o => (V o).1) ((fun d : ZMod q' => ((d.val : ℕ) : ℤ)) ∘ fun o => (V o).2) =
        fun o => (V o).1 + (((V o).2.val : ℕ) : ZMod q) := by
      funext o; simp [valuation_of_directional_difference]
    rw [h_loc_20222] at key
    exact key
  have h1 := SquareCornerBounds.exists_annihilator_mod_principal 1 Prod.fst Prod.snd h_loc_19040 (exi_114 Z X') h_loc_11117
  have hx : bou_100 Z (h_arg_13010.Y Z) := h_arg_13010.fix Z int_109
  have hx' : bou_100 X' (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') := Inv_100.bounded_parameter_set_smul_matrix (w := w) θ X' hX'
  have h2 := independent_factor_estimate (w := w) 1 (φ := Prod.fst) (ψ := Prod.snd) (fun a b h => by simpa using h) frame_residual (exi_114 Z X') h_loc_11117 hI
    hx hx' (h_arg_13010.mean Z int_109) (Inv_100.projection_coloring_eq_zero (w := w) θ X' hX') rfl
  have e1 : (exists_annihilator_mod_principal 1 Prod.fst Prod.snd self_adjoint_lie_projection_sum).Y (exi_114 Z X') =
      mat_100 w.A.toNormalizedMeasureAction 1 (h_arg_13010.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X' ⊞₂
        (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') := rfl
  have e2 : frame_residual.Y (exi_114 Z X') = h_arg_13010.Y Z ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X' := rfl
  rw [← e1, ← e2, ← h2]
  exact h1

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_6
