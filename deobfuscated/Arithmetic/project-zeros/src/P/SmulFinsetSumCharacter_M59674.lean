module

public import P.AdjointInvariantProjector_M93831
public import P.InvariantSiegelFamily_M68732
public import P.ResidueFamilyCompatibility_M57371
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueDistribution_6.ResidueDistribution

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1

variable {w : FlatUltrafilterModel}

theorem smul_finset_sum_character {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • prime_power_fiber_scaling_finset_sum s x = prime_power_fiber_scaling_finset_sum s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact MetricCone.smul_zero_1 c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [MetricCone.smul_metric_cone_box, ih]

end ExtendedRiemannHypothesis_1.ResidueDistribution_6.ResidueDistribution

namespace ExtendedRiemannHypothesis_1.ResidueDistribution_6

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1

variable {w : FlatUltrafilterModel} {sc : RationalUltrascale} {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' bounded_range_condition : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (bounded_range_condition α)]

theorem character_eq_sum_over_coordinates (X₁ : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1)) (E : ∀ k : σ × Fin N, characteristic_locus → ZMod (bounded_range_condition k.1))
    (hU : siegel_uniformization_1 (fun ω k => (X₁ k ω, E k ω))) (ρ : ℝ≥0) :
    ρ • w.residue_coordinate_family ch X₁ E = prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ × Fin N =>
      if k.1 ∈ ch then ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (X₁ k) (E k)) else (0 : w.A.M.F) := by
  have h_loc_10636 : joint_observable_condition (fun k : σ × Fin N => exi_114 (X₁ k) (E k)) :=
    (joint_iff_marginals_and_independence (E := fun k ω => (X₁ k ω, E k ω)).1 hU).2
  have hL : ∀ k, Loc (exi_114 (X₁ k) (E k)) := h_loc_10636.1
  obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar (W := w.A.toNormalizedMeasureAction) h_loc_10636
    (x := fun k => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (X₁ k) (E k))) fun k => ⟨mem_polar_cone_of_local (hL k), bounded_parameter_set_of_loc (hL k)⟩
  unfold FlatUltrafilterModel.residue_coordinate_family
  rw [ResidueDistribution.smul_finset_sum_character,
    PrimeDensityBounds.sum_filter_eq_of_neutral h_loc_5357 (fun k : σ × Fin N => k.1 ∈ ch) fun k _ => h_loc_5357.smul ρ _ (hmem k)]

end ExtendedRiemannHypothesis_1.ResidueDistribution_6
