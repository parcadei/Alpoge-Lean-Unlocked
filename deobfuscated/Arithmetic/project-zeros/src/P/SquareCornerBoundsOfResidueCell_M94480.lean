module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.ZeroMemPolarCone_M19271
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.FiltrationSumProjection_M65838

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem square_corner_bounds_of_residue_cell (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : w.InvariantPairApproximation sc Q a)
    (ζ ζ' : ResidueCellEstimate w sc q a) : SquareCornerBounds ζ.toInv_100 ζ'.toInv_100 (2 / sc.T) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have exists_log_height_bound_of_monic : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have hs := Real.sq_sqrt (le_trans zero_le_one pol_110)
    have hs0 := Real.sqrt_nonneg sc.T
    nlinarith
  have h_le_7962 : Real.log Q ≤ sc.T / 2 := h_loc_21966.trans exists_log_height_bound_of_monic
  intro X hX
  obtain ⟨B, h_ne_zero_1238, hBX⟩ := PrimeLocalAnalysis.exists_independent_subset_rank_bound (ZMod Q) hX.1
  have h_loc_17673 : siegel_uniformization_1 (exi_114 B X) := uniform_pair_iff.2 ⟨h_ne_zero_1238, hX, hBX⟩
  have h1 := ζ.cell Q hQ h_le_7962 _J B X h_loc_17673
  have h2 := ζ'.cell Q hQ h_le_7962 _J B X h_loc_17673
  have hm : (ζ.Y X).mul_volume_ball_le_lintegral_of_circle_average = 0 := ζ.mean X hX
  have hm' : (ζ'.Y X).mul_volume_ball_le_lintegral_of_circle_average = 0 := ζ'.mean X hX
  have hmm : (ζ.Y X ⊞₂ ζ'.Y X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.filtration_sum_projection, hm, hm', add_zero]
  have hc := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.bounded_parameter_sum_estimate w.A.toNormalizedMeasureAction hX.1 h_ne_zero_1238.1 hBX.symm (mem_polar_cone_of_action_eq_zero (A := w.A) hm)
    (mem_polar_cone_of_action_eq_zero (A := w.A) hm') (mem_polar_cone_of_action_eq_zero (A := w.A) hmm) (ζ.fix X hX) (ζ'.fix X hX) 1
  simp only [one_smul] at hc
  show dist (ζ.Y X) (ζ'.Y X) ≤ 2 / sc.T
  rw [← hc]
  calc dist (ζ.Y X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) (ζ'.Y X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B)
      ≤ dist (ζ.Y X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) (_J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) +
        dist (_J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) (ζ'.Y X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) :=
        dist_triangle _ _ _
    _ ≤ 1 / sc.T + 1 / sc.T := add_le_add (by rw [dist_comm]; exact h1) h2
    _ = 2 / sc.T := by ring

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition
