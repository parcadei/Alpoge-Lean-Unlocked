module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.BilinearFormEqZeroOfIndep_M62066

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_6

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}


theorem bounded_filtration_add_uniform (h_arg_13010 : ResidueCellEstimate w sc q (fun m μ => min (a m μ) θ)) (h_arg_11793 : ResidueCellEstimate w sc q' (fun m μ => a m μ - θ))
    {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X' o)) :
    filtration_level_condition_bounded_filtration_map Z (h_arg_13010.Y Z ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X' ⊞₂ h_arg_11793.Y X') = h_arg_13010.Y Z := by
  have int_109 : siegel_uniformization_1 Z := siegel_uniformization_1.exists_level_three_translate h_loc_11117
  have hX' : siegel_uniformization_1 X' := siegel_uniformization_1.snd h_loc_11117
  have hI : Indep Z X' := siegel_uniformization_1.alg_100 h_loc_11117
  have hx : bou_100 Z (h_arg_13010.Y Z) := h_arg_13010.fix Z int_109
  have h_loc_6434 : mem_polar_cone_1 (h_arg_13010.Y Z) := mem_polar_cone_of_action_eq_zero (h_arg_13010.mean Z int_109)
  have hy : bou_100 X' (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') := (box_cone_and_is_closed_of_bounded_parameters X').1.smul θ _ (bounded_parameter_set_of_loc hX'.1)
  have hz : bou_100 X' (h_arg_11793.Y X') := h_arg_11793.fix X' hX'
  have h_le_8635 : mem_polar_cone_1 (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X' ⊞₂ h_arg_11793.Y X') :=
    mem_polar_cone_of_action_eq_zero (by rw [binary_sum_comm]; exact valuation_shift_projection_zero θ id h_arg_11793.toInv_100 X' hX')
  rw [bounded_sum_assoc hI h_loc_6434 hx hy hz, binary_sum_comm,
    filtration_add_independent hI.symm (fun _ _ e => e) h_le_8635 ((box_cone_and_is_closed_of_bounded_parameters X').1.box _ hy _ hz) hx]
  exact Had_100.pro_108 ((box_cone_and_is_closed_of_bounded_parameters Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2) hx

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_6
