module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.InvariantPairApproximationTransfer_M74242
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.MatrixBoundsOfEntrywiseApprox_M14974
public import P.BinarySumComm_M19347

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_6

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

private theorem invariant_pair_approximation_add {s t u : ℕ → ℝ → ℝ≥0} (hu : s + t = u) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : modular_divisibility_data_condition_1 sc) (Js : w.InvariantPairApproximation sc Q s) (GradedVanishingFiltration : w.InvariantPairApproximation sc Q t)
    (h_loc_22690 : w.InvariantPairApproximation sc Q u) (complex_block_matrix : w.InvariantPairApproximation sc Q ((1 / 2 : ℝ≥0) • u)) (complex_sequence_estimate : w.InvariantPairApproximation sc Q ((1 / 2 : ℝ≥0) • (u + s)))
    (mutual_dependence_and_separation_1 : w.InvariantPairApproximation sc Q ((1 / 2 : ℝ≥0) • (u + t)))
    {h_loc_18295 : ResidueCellEstimate w sc q s} {h_arg_3418 : ResidueCellEstimate w sc q t} {h_arg_13754 : ResidueCellEstimate w sc q u}
    {h_loc_1633 : ResidueCellEstimate w sc q ((1 / 2 : ℝ≥0) • u)} {h_loc_16452 : ResidueCellEstimate w sc q ((1 / 2 : ℝ≥0) • (u + s))}
    {h_arg_12691 : ResidueCellEstimate w sc q ((1 / 2 : ℝ≥0) • (u + t))} (hs : ResidueMomentBounds h_loc_18295) (ht : ResidueMomentBounds h_arg_3418) (hu' : ResidueMomentBounds h_arg_13754)
    (h0 : ResidueMomentBounds h_loc_1633) (h1 : ResidueMomentBounds h_loc_16452) (h2 : ResidueMomentBounds h_arg_12691) :
    SquareCornerBounds (add h_loc_18295.toInv_100 h_arg_3418.toInv_100) h_arg_13754.toInv_100 (neg_mul_error_bound sc 2) := by
  subst hu
  exact ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.invariant_pair_approximation_transfer hQ h_loc_21966 hT Js GradedVanishingFiltration h_loc_22690 complex_block_matrix h0 complex_sequence_estimate h1 mutual_dependence_and_separation_1 h2 hs ht hu'

theorem truncated_pair_estimate (hT : modular_divisibility_data_condition_1 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (h_arg_127 : w.InvariantPairApproximation sc Q a) (h_arg_285 : w.InvariantPairApproximation sc Q (fun m μ => min (a m μ) θ)) (h_arg_1653 : w.InvariantPairApproximation sc Q (fun m μ => a m μ - θ))
    (h_arg_4342 : w.InvariantPairApproximation sc Q ((1 / 2 : ℝ≥0) • a)) (h_arg_14483 : w.InvariantPairApproximation sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ))))
    (h_arg_14224 : w.InvariantPairApproximation sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ))))
    {ζ : ResidueCellEstimate w sc q a} {h_arg_13010 : ResidueCellEstimate w sc q (fun m μ => min (a m μ) θ)} {h_arg_8863 : ResidueCellEstimate w sc q (fun m μ => a m μ - θ)}
    {h_arg_10522 : ResidueCellEstimate w sc q ((1 / 2 : ℝ≥0) • a)} {h_arg_3883 : ResidueCellEstimate w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ)))}
    {h_arg_11529 : ResidueCellEstimate w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ)))} (hζ : ResidueMomentBounds ζ) (h_loc_3135 : ResidueMomentBounds h_arg_13010) (h_arg_10171 : ResidueMomentBounds h_arg_8863)
    (h_arg_5955 : ResidueMomentBounds h_arg_10522) (h_arg_11413 : ResidueMomentBounds h_arg_3883) (h_arg_12076 : ResidueMomentBounds h_arg_11529)
    {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X' o)) :
    dist (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X')
      (h_arg_13010.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X' ⊞₂ h_arg_8863.Y (fun o => Z o + ((X' o).val : ZMod q))) ≤ 2 * neg_mul_error_bound sc 2 := by
  classical
  set W := w.A.toNormalizedMeasureAction with hW
  have int_109 : siegel_uniformization_1 Z := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_11117
  have hX' : siegel_uniformization_1 X' := FiniteMeasureModels.uniformization_right h_loc_11117
  have h_loc_11821 : Indep Z X' := ((uniform_pair_iff).1 h_loc_11117).2.2
  obtain ⟨h_loc_16229, hDX⟩ := Indep.finite_polynomial_system_estimate int_109 h_loc_11821 (fun x : ZMod q' => Equiv.addRight (((x.val : ℕ)) : ZMod q))
  simp only [Equiv.coe_addRight] at h_loc_16229 hDX
  set D : characteristic_locus → ZMod q := fun o => Z o + ((X' o).val : ZMod q) with hD
  have hsum : (fun m μ => min (a m μ) θ) + (fun m μ => a m μ - θ) = a := by
    funext m μ
    simp only [Pi.add_apply]
    rw [add_comm]
    exact tsub_add_min
  have hN := invariant_pair_approximation_add hsum hQ h_loc_21966 hT h_arg_285 h_arg_1653 h_arg_127 h_arg_4342 h_arg_14483 h_arg_14224 h_loc_3135 h_arg_10171 hζ h_arg_5955 h_arg_11413 h_arg_12076 D h_loc_16229
  change dist (h_arg_13010.Y D ⊞₂ h_arg_8863.Y D) (ζ.Y D) ≤ neg_mul_error_bound sc 2 at hN
  have mF : (θ • witt_lift_matrix_condition W X').mul_volume_ball_le_lintegral_of_circle_average = 0 := ExtendedRiemannHypothesis_1.Inv_100.projection_coloring_eq_zero θ X' hX'
  have h_loc_19442 : mem_polar_cone_1 (θ • witt_lift_matrix_condition W X') := mem_polar_cone_of_action_eq_zero mF
  have arithmetic_parameter_bound_3 : bou_100 X' (θ • witt_lift_matrix_condition W X') := ModularMeasures.bounded_and_zero_smul (bounded_parameter_set_of_loc hX'.1) θ
  have exists_valuation_comparison_family : bou_100 D (h_arg_13010.Y D) := h_arg_13010.fix D h_loc_16229
  have fr : bou_100 D (h_arg_8863.Y D) := h_arg_8863.fix D h_loc_16229
  have hreg := (indep_dist_and_assoc (W := W) hDX.symm h_loc_19442 arithmetic_parameter_bound_3 exists_valuation_comparison_family fr).2
  have e1 : h_arg_13010.Y D ⊞₂ θ • witt_lift_matrix_condition W X' ⊞₂ h_arg_8863.Y D = (h_arg_13010.Y D ⊞₂ h_arg_8863.Y D) ⊞₂ θ • witt_lift_matrix_condition W X' := by
    rw [binary_sum_comm (h_arg_13010.Y D ⊞₂ h_arg_8863.Y D), hreg, binary_sum_comm (θ • witt_lift_matrix_condition W X') (h_arg_13010.Y D)]
  rw [e1]
  have adj_101 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have he0 : 0 ≤ neg_mul_error_bound sc 2 := Real.rpow_nonneg adj_101 _
  calc _ ≤ dist (ζ.Y D) (h_arg_13010.Y D ⊞₂ h_arg_8863.Y D) := ModularMeasures.dist_add_right_le _ _ _
    _ ≤ neg_mul_error_bound sc 2 := by rw [dist_comm]; exact hN
    _ ≤ 2 * neg_mul_error_bound sc 2 := by linarith

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_6
