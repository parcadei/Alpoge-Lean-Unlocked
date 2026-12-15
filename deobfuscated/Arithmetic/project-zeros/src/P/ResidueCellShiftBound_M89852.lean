module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.IndependentFactorEstimate_M13521
public import P.ResidueCellEstimateComparison_M73642
public import P.MatrixBoundsOfEntrywiseApprox_M14974

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_6

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

theorem residue_cell_shift_bound (hT : modular_divisibility_data_condition_1 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) (h_arg_1653 : w.InvariantPairApproximation sc Q (fun m μ => a m μ - θ))
    {h_arg_8863 : ResidueCellEstimate w sc q (fun m μ => a m μ - θ)} {h_arg_11793 : ResidueCellEstimate w sc q' (fun m μ => a m μ - θ)} (h_arg_10171 : ResidueMomentBounds h_arg_8863) (h_loc_11328 : ResidueMomentBounds h_arg_11793)
    {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X' o)) :
    dist (mat_100 w.A.toNormalizedMeasureAction 1 (h_arg_8863.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂
        (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X')) (h_arg_11793.Y X') ≤ neg_mul_error_bound sc 2 := by
  classical
  set P : characteristic_locus → ZMod q × ZMod q' := fun o => (Z o, X' o) with hP
  have hloc : Loc P := h_loc_11117.1
  have hX' : siegel_uniformization_1 X' := FiniteIndexData.uniformization_comp_1 FiniteIndexData.snd_projection_condition P h_loc_11117
  have hI : Indep Z X' := siegel_uniformization_1.alg_100 h_loc_11117
  let e : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun p => (p.1 + ((p.2.val : ℕ) : ZMod q), p.2)
      invFun := fun p => (p.1 - ((p.2.val : ℕ) : ZMod q), p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hf : ∀ X : characteristic_locus → ZMod q × ZMod q', siegel_uniformization_1 X →
      siegel_uniformization_1 fun o => (fun p : ZMod q × ZMod q' => p.1 + ((p.2.val : ℕ) : ZMod q)) (X o) := fun X hX =>
    FiniteIndexData.uniformization_comp_1 FiniteIndexData.fst_satisfies_prime_condition _ (FiniteIndexData.uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv e) X hX)
  let y : Inv_100 w (ZMod q × ZMod q') := h_arg_8863.toInv_100.exi_108 (fun p => p.1 + ((p.2.val : ℕ) : ZMod q)) hf
  let y' : Inv_100 w (ZMod q × ZMod q') := FiniteIndexData.exi_108 Prod.snd FiniteIndexData.snd_projection_condition h_arg_11793.toInv_100
  have hu : admissible_parameter ((FiniteIndexData.square_corner_bounds_map 1 Prod.snd (FiniteIndexData.square_corner_bounds_map 1 Prod.fst y)).Y P) :=
    bou_100.parameter_condition_of_local ((FiniteIndexData.square_corner_bounds_map 1 Prod.snd (FiniteIndexData.square_corner_bounds_map 1 Prod.fst y)).fix P h_loc_11117) hloc
  have hu' : admissible_parameter ((FiniteIndexData.square_corner_bounds_map 1 Prod.snd (FiniteIndexData.square_corner_bounds_map 1 Prod.fst y')).Y P) :=
    bou_100.parameter_condition_of_local ((FiniteIndexData.square_corner_bounds_map 1 Prod.snd (FiniteIndexData.square_corner_bounds_map 1 Prod.fst y')).fix P h_loc_11117) hloc
  have hsplit := FiniteIndexData.independent_factor_estimate (w := w) (1 : ℝ≥0) (φ := Prod.fst) (ψ := Prod.snd)
    (fun a b h => by simpa using h) y' P h_loc_11117 hI (x := 0) (x' := h_arg_11793.Y X')
    (FiniteIndexData.bounded_parameter_set_zero_2 _) (h_arg_11793.fix X' hX') FiniteIndexData.projection_zero (h_arg_11793.mean X' hX')
    (by rw [Ari_102.MetricCone.zero_box_add_1]; rfl)
  have hR : mat_100 w.A.toNormalizedMeasureAction 1 (h_arg_11793.Y X' ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z ⊞₂
      (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') = h_arg_11793.Y X' := hsplit
  rw [← hR]
  have hc := prime_power_residue_family_condition.residue_cell_estimate_comparison hq hQ h_loc_21966 hT h_arg_1653 h_arg_10171 h_loc_11328 h_loc_11117
  calc _ ≤ dist (h_arg_8863.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z ⊞₂
          (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X')
        (h_arg_11793.Y X' ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') :=
        dist_local_mean_le hu hu' 1
    _ ≤ dist (h_arg_8863.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z)
        (h_arg_11793.Y X' ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) := ModularMeasures.dist_add_right_le _ _ _
    _ ≤ neg_mul_error_bound sc 2 := by simpa only [one_smul] using hc

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_6
