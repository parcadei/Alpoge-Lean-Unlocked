module

public import P.ResidueDerivationData_M23050
public import P.NegationDistanceLe_M25156
public import P.SubgradientEstimateOfAntitone_M74261
public import P.HeightLeOfSumBounds_M10499
public import P.ScaleErrorLeNegMulBound_M41967

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition ExtendedRiemannHypothesis_1.ResidueConditionMeasure

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

namespace ModularDensity_2

theorem cast_val_neg_one_sub {Q : ℕ} (y : ZMod q) :
    ((((-1 - y).val : ℤ)) : ZMod Q) = (q : ZMod Q) - 1 - (((y.val : ℤ)) : ZMod Q) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hm1 : ((-1 : ZMod q)).val = q - 1 := by
    have e : (-1 : ZMod q) = ((q - 1 : ℕ) : ZMod q) := by
      rw [Nat.cast_sub hq, ZMod.natCast_self]
      ring
    rw [e, ZMod.val_cast_of_lt (by omega)]
  have h := ZMod.val_add y (-1 - y)
  rw [show y + (-1 - y) = -1 by ring, hm1] at h
  have hy := ZMod.val_lt y
  have hz := ZMod.val_lt (-1 - y)
  have hsum : (-1 - y).val + y.val + 1 = q := by
    by_cases hs : y.val + (-1 - y).val < q
    · rw [Nat.mod_eq_of_lt hs] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
  have hc := congrArg (Nat.cast : ℕ → ZMod Q) hsum
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hc
  rw [Int.cast_natCast, Int.cast_natCast]
  linear_combination hc

end ModularDensity_2

theorem residue_moment_estimate_2 (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {a : ℕ → ℝ → ℝ≥0} {Q : ℕ} [NeZero Q] (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : w.InvariantPairApproximation sc Q a) {ζ : ResidueCellEstimate w sc q a} (hζ : prime_power_residue_family_condition.ResidueMomentBounds ζ)
    {Y : characteristic_locus → ZMod q} (hY : siegel_uniformization_1 Y) :
    dist (ζ.Y fun o => -1 - Y o) (ζ.Y Y) ≤ 2 / sc.T + 100 * sc.e := by
  classical
  have adj_101 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have h_le_3461 : Real.log Q ≤ sc.T / 2 := by
    have h1 := NonnegativeLogarithms.ten_mul_rpow_le_scale hT
    have h0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg adj_101 _
    linarith
  obtain ⟨B, hB, scale_eq⟩ := exists_independent_subset_rank_bound (ZMod Q) hY.1
  obtain ⟨h_arg_7843, h_arg_2404⟩ := Indep.finite_polynomial_system_estimate hY scale_eq.symm fun _ : ZMod Q => Equiv.subLeft (-1 : ZMod q)
  obtain ⟨Y', h_arg_11979⟩ : ∃ Y' : characteristic_locus → ZMod q, Y' = fun o => -1 - Y o := ⟨_, rfl⟩
  have h_loc_1491 : siegel_uniformization_1 Y' := by rw [h_arg_11979]; exact h_arg_7843
  have h_loc_18023 : Indep Y' B := by rw [h_arg_11979]; exact h_arg_2404
  obtain ⟨h_loc_5448, h_arg_7849⟩ := Indep.finite_polynomial_system_estimate hB scale_eq fun _ : ZMod q => Equiv.subLeft (1 - (q : ZMod Q))
  obtain ⟨B', h_arg_2380⟩ : ∃ B' : characteristic_locus → ZMod Q, B' = fun o => 1 - (q : ZMod Q) - B o := ⟨_, rfl⟩
  have h_loc_15964 : siegel_uniformization_1 B' := by rw [h_arg_2380]; exact h_loc_5448
  have h_loc_4362 : Indep B' Y := by rw [h_arg_2380]; exact h_arg_7849
  obtain ⟨h_loc_10340, -⟩ := Indep.finite_polynomial_system_estimate h_loc_15964 h_loc_4362 fun y : ZMod q => Equiv.addRight (((y.val : ℤ)) : ZMod Q)
  have h_loc_13412 : siegel_uniformization_1 (valuation_of_directional_difference B' (exists_uniform_adjoint_residual_bound Y)) := h_loc_10340
  have h_loc_6782 : siegel_uniformization_1 (exi_114 B' Y) := uniform_pair_iff.2 ⟨h_loc_15964, hY, h_loc_4362⟩
  have h_loc_7699 : siegel_uniformization_1 (exi_114 B Y') := uniform_pair_iff.2 ⟨hB, h_loc_1491, h_loc_18023.symm⟩
  have hshift : valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound Y') = fun o => -(valuation_of_directional_difference B' (exists_uniform_adjoint_residual_bound Y) o) := by
    rw [h_arg_11979, h_arg_2380]
    funext o
    simp only [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound]
    rw [ModularDensity_2.cast_val_neg_one_sub]
    ring
  have h_loc_17884 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction B' = witt_lift_matrix_condition w.A.toNormalizedMeasureAction B := by
    refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · rw [h_arg_2380]
      exact congrArg (fun b => 1 - (q : ZMod Q) - b) h
    · rw [h_arg_2380] at h
      simpa only [sub_right_inj] using h
  set ComplexMatrixHypotheses := witt_lift_matrix_condition w.A.toNormalizedMeasureAction B with h_le_6850
  have c1 : dist (_J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound Y')) ⊞₂ ComplexMatrixHypotheses) (ζ.Y Y' ⊞₂ ComplexMatrixHypotheses) ≤ 1 / sc.T := ζ.cell Q hQ h_le_3461 _J B Y' h_loc_7699
  have c2 := ζ.cell Q hQ h_le_3461 _J B' Y h_loc_6782
  rw [h_loc_17884] at c2
  have curve_point_vanishing_of_fiber_hypotheses := negation_distance_le hT h_loc_21966 _J h_loc_13412
  rw [← hshift] at curve_point_vanishing_of_fiber_hypotheses
  have h_loc_17425 : dist (_J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound Y')) ⊞₂ ComplexMatrixHypotheses) (_J.Y (valuation_of_directional_difference B' (exists_uniform_adjoint_residual_bound Y)) ⊞₂ ComplexMatrixHypotheses) ≤ 100 * sc.e := by
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact curve_point_vanishing_of_fiber_hypotheses
  have key : dist (ζ.Y Y' ⊞₂ ComplexMatrixHypotheses) (ζ.Y Y ⊞₂ ComplexMatrixHypotheses) ≤ 2 / sc.T + 100 * sc.e := by
    have t := dist_triangle4 (ζ.Y Y' ⊞₂ ComplexMatrixHypotheses) (_J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound Y')) ⊞₂ ComplexMatrixHypotheses) (_J.Y (valuation_of_directional_difference B' (exists_uniform_adjoint_residual_bound Y)) ⊞₂ ComplexMatrixHypotheses)
      (ζ.Y Y ⊞₂ ComplexMatrixHypotheses)
    rw [dist_comm] at c1
    have h2 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [h2]
    linarith
  have h_loc_13318 : observable_relation Y' Y := by
    intro ω ω' h
    rw [h_arg_11979]
    exact congrArg (fun y => -1 - y) h
  have fx : bou_100 Y (ζ.Y Y') := ModularMeasure_8.bounded_parameter_of_observable_relation h_loc_13318 (ζ.fix Y' h_loc_1491)
  have fx' : bou_100 Y (ζ.Y Y) := ζ.fix Y hY
  have hc := dist_add_right_bound (w := w) scale_eq.symm (ζ.mean Y' h_loc_1491) (ζ.mean Y hY) fx fx' (bounded_parameter_set_of_loc hB.1)
  rw [hc, h_arg_11979] at key
  exact key

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures
