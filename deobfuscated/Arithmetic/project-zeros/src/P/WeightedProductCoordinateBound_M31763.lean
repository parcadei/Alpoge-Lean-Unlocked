module

public import P.UltrascaleParameterBounds_M71440
public import P.InvariantPairEstimate_M07945
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.PrimePowerLiftConditionReindex_M74183
import P.FinsetSumCharacterCongr_M81169
import P.FinsetSumCharacterCongr_M94857

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem weighted_product_coordinate_bound (w : com_125.FlatUltrafilterModel) {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) {q : ℕ} [NeZero q]
    {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ φ, w.InvariantPairApproximation sc q (a φ)) :
    SquareCornerBounds (replicate_siegel_family r (Inv_100.wei_100 fun φ => (J φ).toEquivariantApproximation.toInv_100))
      (complex_period_condition.invariant_family_of_approximations (Q := fun _ : σ × Fin (r + 1) => q) 0 fun α => J α.1) 0 := by
  classical
  intro X hX
  set V : σ × Fin (r + 1) → characteristic_locus → ZMod q := fun α o => X o α
  obtain ⟨hV, h_loc_10636⟩ := joint_iff_marginals_and_independence.1 (show siegel_uniformization_1 fun o α => V α o from hX)
  obtain ⟨𝒦, hK, hmem, -⟩ := exists_pairing_cone_subset_polar h_loc_10636 (x := fun α => (J α.1).toEquivariantApproximation.toInv_100.Y (V α))
    (fun α => ⟨mem_polar_cone_of_eq_zero w.A.prod ((J α.1).toEquivariantApproximation.toInv_100.mean _ (hV α)), (J α.1).toEquivariantApproximation.toInv_100.fix _ (hV α)⟩)
  have e : (replicate_siegel_family r (Inv_100.wei_100 fun φ => (J φ).toEquivariantApproximation.toInv_100)).Y X =
      (complex_period_condition.invariant_family_of_approximations (Q := fun _ : σ × Fin (r + 1) => q) 0 fun α => J α.1).Y X := by
    show (prime_power_fiber_scaling_finset_sum Finset.univ fun l : Fin (r + 1) => ((r - (l : ℕ) : ℕ) : ℝ≥0) •
        prime_power_fiber_scaling_finset_sum Finset.univ fun φ : σ => (J φ).toEquivariantApproximation.toInv_100.Y (V (φ, l))) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α : σ × Fin (r + 1) =>
        (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0) • (J α.1).toEquivariantApproximation.toInv_100.Y (V α)
    simp only [add_zero]
    have hu : ∀ α : σ × Fin (r + 1), ((r - (α.2 : ℕ) : ℕ) : ℝ≥0) • (J α.1).toEquivariantApproximation.toInv_100.Y (V α) ∈ 𝒦 :=
      fun α => hK.smul _ _ (hmem α)
    rw [hK.sum_character_equiv (Equiv.prodComm (Fin (r + 1)) σ).toEmbedding hu
      (fun α hα => absurd ⟨(Equiv.prodComm (Fin (r + 1)) σ).symm α,
        (Equiv.prodComm (Fin (r + 1)) σ).apply_symm_apply α⟩ hα),
]
    refine Eq.symm ((hK.sum_character_prod_type (τ := σ)
      (w := fun p : Fin (r + 1) × σ => ((r - (p.1 : ℕ) : ℕ) : ℝ≥0) • (J p.2).toEquivariantApproximation.toInv_100.Y (V (p.2, p.1)))
      (fun p => hu (p.2, p.1))).trans ?_)
    congr 1
    funext l
    exact (Ari_102.PrimeLocalAnalysis.smul_finset_sum_character ((r - (l : ℕ) : ℕ) : ℝ≥0) Finset.univ
      fun φ : σ => (J φ).toEquivariantApproximation.toInv_100.Y (V (φ, l))).symm
  rw [e, dist_self]

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_1
