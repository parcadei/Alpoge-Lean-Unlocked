module

public import P.ExistsResidueCellWithMomentBounds_M18009
public import P.SquareCornerBoundsOfResidueCell_M94480

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteScaleEstimates

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

open Classical

variable {w : com_125.FlatUltrafilterModel}

theorem residue_profile_of_large_modulus {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {q : ℕ} [NeZero q] {p : ℕ → ℝ → ℝ≥0}
    (hq : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∃ (Q : ℕ) (_ : NeZero Q), (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      Nonempty (w.InvariantPairApproximation sc Q p))
    (ζ : ResidueCellEstimate w sc q p) (J : w.InvariantPairApproximation sc q p) :
    SquareCornerBounds ζ.toInv_100 J.toEquivariantApproximation.toInv_100 (2 / sc.T) ∧ SquareCornerBounds J.toEquivariantApproximation.toInv_100 ζ.toInv_100 (2 / sc.T) := by
  obtain ⟨Q, _, hQq, h_loc_21966, ⟨h_le_6736⟩⟩ := hQ
  obtain ⟨h_arg_7897, h_le_8544, -⟩ := prime_power_residue_family_condition.exists_residue_cell_with_moment_bounds hT hq J
  have h1 := prime_power_residue_family_condition.square_corner_bounds_of_residue_cell hQq h_loc_21966 h_le_6736 ζ h_arg_7897
  rw [h_le_8544] at h1
  refine ⟨h1, fun X hX => ?_⟩
  rw [dist_comm]
  exact h1 X hX

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteScaleEstimates
