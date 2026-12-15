module

public import P.NegMulErrorBound_M48366
public import P.DivisibleModuliScaleEstimate_M35778
public import P.ExistsResidueCellWithMomentBounds_M18009
public import P.SquareCornerBounds_M08298

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale}

theorem divisibility_scale_bound : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q]
    {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, modular_divisibility_data_condition_1 sc → θ ≤ 1 → q' ∣ q → (q' : ℝ) * sc.T ^ c ≤ q →
    (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.InvariantPairApproximation sc Q a) → Nonempty (w.InvariantPairApproximation sc Q fun m μ => min (a m μ) θ) →
    Nonempty (w.InvariantPairApproximation sc Q fun m μ => a m μ - θ) →
    (∃ ζ' : ResidueCellEstimate w sc q' (fun m μ => min (a m μ) θ), ResidueMomentBounds ζ') →
    ∀ {Q₂ : ℕ} [NeZero Q₂], (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.InvariantPairApproximation sc Q₂ a) → Nonempty (w.InvariantPairApproximation sc Q₂ fun m μ => min (a m μ) θ) →
    Nonempty (w.InvariantPairApproximation sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ))) →
    (∃ h_loc_1150 : ResidueCellEstimate w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ)), ResidueMomentBounds h_loc_1150) →
    Nonempty (w.InvariantPairApproximation sc q fun m μ => min (a m μ) θ) →
    ∀ (J : w.InvariantPairApproximation sc q a) (J' : w.InvariantPairApproximation sc q fun m μ => a m μ - θ),
    SquareCornerBounds (global_bound_of_projective_image θ J.toEquivariantApproximation.toInv_100) J'.toEquivariantApproximation.toInv_100 (neg_mul_error_bound sc 4) := by
  obtain ⟨c, hc⟩ := divisible_moduli_scale_estimate
  refine ⟨c, ?_⟩
  intro w sc q q' Q _ _ _ a θ hT hθ hdvd hq hQ h_loc_21966 h_loc_2793 h_mem_2078 h_loc_12550 hcell Q₂ _ hQ₂ h_le_3885 h_arg_12736 h_arg_10065 h_loc_10177 h_arg_6199 h_arg_9366 J J'
  have h_loc_17165 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have pol_110 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith [sc.hundred_le_thirtieth_power])
    have h_loc_1783 : (q : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right tan_101.le pol_110) hQ
    exact le_trans (Real.log_le_log tan_101 h_loc_1783) h_loc_21966
  obtain ⟨ζ, h_loc_16819, hζ⟩ := exists_residue_cell_with_moment_bounds hT h_loc_17165 J
  obtain ⟨h_arg_11793, h_arg_8681, h_loc_11328⟩ := exists_residue_cell_with_moment_bounds hT h_loc_17165 J'
  obtain ⟨coordinate_relation_set⟩ := h_arg_9366
  obtain ⟨h_loc_3898, -, h_mem_1387⟩ := exists_residue_cell_with_moment_bounds hT h_loc_17165 coordinate_relation_set
  have h := hc hT hθ hdvd hq hQ h_loc_21966 h_loc_2793 h_mem_2078 h_loc_12550 hcell hQ₂ h_le_3885 h_arg_12736 h_arg_10065 h_loc_10177 h_arg_6199 hζ h_mem_1387 h_loc_11328
  rw [h_loc_16819, h_arg_8681] at h
  exact h

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition
