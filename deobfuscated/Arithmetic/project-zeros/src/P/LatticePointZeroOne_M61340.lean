module
public import P.CoordinatesOfWeightOperator_M75473
public import P.ExistsChartForParameterFiber_M97304
public import P.AnalyticMatrixBoundsMono_M00916

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {w : com_125.FlatUltrafilterModel} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem lattice_point_zero_one : lattice_point_condition projective_residue_finset (0, 1) := by
  unfold lattice_point_condition projective_residue_finset
  decide

theorem analytic_bounds_change_modulus {q q' : ℕ} [NeZero q] [NeZero q'] {h : ℝ} (hh : 0 < h) (hr : 1 ≤ r) (R₀ : ℕ)
    (Y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => q)) {S' : ℝ}
    (hS : Real.log (∏ _x : AdmissibleScale Φ β r, (q : ℝ)) ≤ S') :
    dist_le_of_observable_family_close (change_siegel_modulus h q' R₀ Y) S' 2 (2 / (scale_by_seven_fifths h * scale_threshold β r)) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hρ : (0 : ℝ) < (coordinates_of_weight_operator β r : ℝ) + 2 * r := by positivity
  have ht : 0 < scale_by_seven_fifths h * scale_threshold β r := by
    unfold scale_by_seven_fifths scale_threshold
    push_cast
    positivity
  have h_loc_1720 : ∀ v : Fin 3, dist_le_of_observable_family_close (change_box_modulus (some (projective_residue_finset v)) q' Y) S' 2 0 := by
    intro v
    have h1 := complex_period_condition.analytic_bounds_coordinate_factor (q' := fun _ : AdmissibleScale Φ β r => q') (some (projective_residue_finset v)) (2 * r : ℝ≥0)
      (Inv_100.smul (scale_threshold β r : ℝ≥0) Y) hS
    have h2 := FiniteIndexData.analytic_matrix_bounds_smul_1 ((scale_threshold β r : ℝ≥0)⁻¹) h1
    unfold change_box_modulus
    convert h2 using 1
    · unfold scale_threshold
      push_cast
      field_simp
    · simp
  have hc := FiniteIndexData.analytic_bounds_family projective_residue_finset_injective lattice_point_zero_one (by norm_num)
    (t := Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r)) (by simpa using ht) R₀ h_loc_1720
  unfold change_siegel_modulus
  convert hc using 1
  rw [Real.coe_toNNReal _ ht.le]
  ring

end ExtendedRiemannHypothesis_1.CutOutInWeight_1
