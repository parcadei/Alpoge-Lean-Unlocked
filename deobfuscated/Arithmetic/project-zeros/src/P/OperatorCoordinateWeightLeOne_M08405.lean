module

public import P.FiniteMeasureScaleBounds_M03453
public import P.ExistsChartForParameterFiber_M97304
public import P.ScaleEstimateOfCardAndLogBounds_M88786
public import P.FinsetSumMem_M44888
public import P.EquivariantFamilyEstimate_M50305
public import P.WeightedFiberEstimateSmul_M14061
public import P.NonnegativeFamilyBoundZero_M16394
public import P.SiegelUniformizationCoordinate_M48199

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

private theorem operator_coordinate_weight_le_one (β : ℝ) (r : ℕ) (l : Fin (coordinates_of_weight_operator β r + 1)) : operator_coordinate_weight β r l ≤ 1 := by
  unfold operator_coordinate_weight scale_threshold
  apply div_le_one_of_le₀ _ (by positivity)
  exact Nat.cast_le.mpr (by omega)

private def smul_pair_approximation {sc : RationalUltrascale} {Q : ℕ} [NeZero Q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc Q a) (c : ℝ≥0)
    (hc : c ≤ 1) : w.InvariantPairApproximation sc Q (fun m μ => c * a m μ) where
  Y X := c • J.Y X
  eqv := (Inv_100.smul c J.toEquivariantApproximation.toInv_100).eqv
  mean := (Inv_100.smul c J.toEquivariantApproximation.toInv_100).mean
  fix := (Inv_100.smul c J.toEquivariantApproximation.toInv_100).fix
  approx X hX := w.weighted_fiber_estimate_smul_1 (J.approx X hX) hc (by linarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound])
  names X hX := by
    have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (J.names X hX) le_rfl fun P _ hP E hE => ?_
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, w.cone_smul_coeff P J.concatenate_intervals c hE.1, MetricCone.dist_smul_smul]
    exact (mul_le_of_le_one_left dist_nonneg hc').trans (hP E hE)
  concatenate_intervals := J.concatenate_intervals.smul c
  le_one m μ := (mul_le_of_le_one_left (by positivity) hc).trans (J.le_one m μ)
  supp m μ h := J.supp m μ fun h0 => h (by rw [h0, mul_zero])
  hat := J.hat
  measure_eq_1 := J.measure_eq_1

private theorem admissible_box_scale_estimate {sc : RationalUltrascale} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q : ℕ}
    [NeZero Q] {st : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc Q (st α))
    (X : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q) (hX : siegel_uniformization_1 X) :
    (admissible_scale_preimage_shear (β := β) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)).Y X =
      (Inv_100.wei_100 fun x : AdmissibleScale Φ β r =>
        (smul_pair_approximation (J x.1) (operator_coordinate_weight β r x.2) (operator_coordinate_weight_le_one β r x.2)).toEquivariantApproximation.toInv_100).Y X := by
  classical
  have h_loc_12542 : ∀ x : AdmissibleScale Φ β r, siegel_uniformization_1 fun o => X o x := fun x => siegel_uniformization_coordinate_3 (X := fun x o => X o x) hX x
  have hind : joint_observable_condition fun (x : AdmissibleScale Φ β r) (o : characteristic_locus) => X o x := (joint_iff_marginals_and_independence.mp hX).2
  obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar hind
    (x := fun x : AdmissibleScale Φ β r => operator_coordinate_weight β r x.2 • (J x.1).Y fun o => X o x) fun x =>
      ⟨mem_polar_cone_of_action_eq_zero ((smul_pair_approximation (J x.1) (operator_coordinate_weight β r x.2) (operator_coordinate_weight_le_one β r x.2)).mean _ (h_loc_12542 x)),
        (smul_pair_approximation (J x.1) (operator_coordinate_weight β r x.2) (operator_coordinate_weight_le_one β r x.2)).fix _ (h_loc_12542 x)⟩
  show prime_power_fiber_scaling_finset_sum Finset.univ (fun l => operator_coordinate_weight β r l • prime_power_fiber_scaling_finset_sum Finset.univ fun α => (J α).Y fun o => X o (α, l)) =
    prime_power_fiber_scaling_finset_sum Finset.univ fun x : AdmissibleScale Φ β r => operator_coordinate_weight β r x.2 • (J x.1).Y fun o => X o x
  rw [sum_character_prod_univ_right hK _ hmem]
  simp only [smul_finset_sum]

theorem invariant_pair_scale_bound {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}
    {Q : ℕ} [NeZero Q] {st : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc Q (st α))
    (hM : (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {S : ℝ} (hS : Fintype.card (AdmissibleScale Φ β r) * Real.log Q ≤ S) :
    dist_le_of_observable_family_close (admissible_scale_preimage_shear (β := β) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)) S 8
      (prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))) := by
  classical
  have hS' : ∑ _x : AdmissibleScale Φ β r, Real.log ((fun _ : AdmissibleScale Φ β r => Q) _x) ≤ S := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hS
  have orbit_height := prime_power_residue_family_condition.scale_estimate_of_card_and_log_bounds hT hM (Q := fun _ : AdmissibleScale Φ β r => Q) (fun _ => h_loc_21966)
    (fun x : AdmissibleScale Φ β r => smul_pair_approximation (J x.1) (operator_coordinate_weight β r x.2) (operator_coordinate_weight_le_one β r x.2)) hS'
  intro X X' hX hX' τ h_le_4907 hτ1 hpr
  rw [admissible_box_scale_estimate J X hX, admissible_box_scale_estimate J X' hX']
  exact orbit_height X X' hX hX' τ h_le_4907 hτ1 hpr

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteMeasure_2
