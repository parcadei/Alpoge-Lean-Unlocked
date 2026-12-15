module
public import P.OppositeUnipotentFactorization_M25431
public import P.ResidueCellEstimate_M85243
public import P.SiegelScaleBounds_M04396
public import P.SquareCornerBounds_M08298
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.SumCharacterSplit_M03621
public import P.BoxConeOfObservable_M48550

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueDistribution_6

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1 ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : FlatUltrafilterModel} {sc : RationalUltrascale} {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' bounded_range_condition : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (bounded_range_condition α)]

theorem bounded_of_bounded_comp {Γ Δ : Type} {A : characteristic_locus → Γ} (f : Γ → Δ) {y : w.A.M.F} (h : bou_100 (fun o => f (A o)) y) :
    bou_100 A y := by
  intro g hg
  refine h g (funext fun o => ?_)
  have h2 : A (g.1.symm o) = A o := congrFun hg o
  show f (A (g.1.symm o)) = f (A o)
  rw [h2]

theorem siegel_family_coordinate_estimate {τ τ₁ τ₀ : Type} [Fintype τ] [DecidableEq τ] [Fintype τ₁]
    [DecidableEq τ₁] [Fintype τ₀] [DecidableEq τ₀] (e : τ ≃ τ₁ ⊕ τ₀) {Γ : τ → Type} [∀ α, Fintype (Γ α)]
    (A : characteristic_locus → ∀ α, Γ α) (hA : siegel_uniformization_1 A) (u : τ → w.A.M.F)
    (hu : ∀ α, bou_100 (fun o => A o α) (u α) ∧ (u α).mul_volume_ball_le_lintegral_of_circle_average = 0) :
    prime_power_fiber_scaling_finset_sum Finset.univ u =
      prime_power_fiber_scaling_finset_sum Finset.univ (fun i => u (e.symm (Sum.inl i))) ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ (fun j => u (e.symm (Sum.inr j))) := by
  obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar (W := w.A.toNormalizedMeasureAction)
    ((joint_iff_marginals_and_independence (E := fun α o => A o α)).1 hA).2 (x := u) (fun α => ⟨mem_polar_cone_of_action_eq_zero (hu α).2, (hu α).1⟩)
  rw [h_loc_5357.sum_character_equiv e.symm.toEmbedding hmem (fun a ha => absurd ⟨e a, by simp⟩ ha)]
  exact sum_character_split h_loc_5357 (u := u ∘ e.symm) (fun s => hmem _)

theorem indexed_fiber_approximation {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α))
    (ζ' : ∀ α, α ∈ ch → ResidueCellEstimate w sc (q' α) (a α)) (Z : characteristic_locus → ResidueIntegration_3.reindexed_fiber_set N ch q q')
    (X₁ : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1)) (E : ∀ k : σ × Fin N, characteristic_locus → ZMod (bounded_range_condition k.1))
    (X' : ∀ k : σ × Fin N, characteristic_locus → ZMod (q' k.1)) (hU : siegel_uniformization_1 (fun ω k => (X₁ k ω, E k ω, X' k ω)))
    (hch : ∀ k (hk : k.1 ∈ ch) ω, X' k ω = (Z ω).1 ⟨k, hk⟩)
    (hoff : ∀ k (hk : k.1 ∉ ch) ω, X₁ k ω = (Z ω).2 ⟨k, hk⟩) :
    (Inv_100.box (Inv_100.wei_100 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toInv_100)
        (Inv_100.wei_100 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toInv_100)).Y Z =
      prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ × Fin N =>
      if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k) := by
  have hc := ((joint_iff_marginals_and_independence (E := fun k ω => (X₁ k ω, E k ω, X' k ω))).1 hU).1
  have hX' : ∀ k, siegel_uniformization_1 (X' k) := fun k => siegel_uniformization_1.comp (siegel_uniformization_1.comp (hc k) snd_projection_condition) snd_projection_condition
  have hX₁ : ∀ k, siegel_uniformization_1 (X₁ k) := fun k => siegel_uniformization_1.comp (hc k) fst_satisfies_prime_condition
  let e : σ × Fin N ≃ {k : σ × Fin N // k.1 ∈ ch} ⊕ {k : σ × Fin N // k.1 ∉ ch} :=
    (Equiv.sumCompl fun k : σ × Fin N => k.1 ∈ ch).symm
  have hsplit := siegel_family_coordinate_estimate e (fun o k => (X₁ k o, E k o, X' k o)) hU
    (fun k => if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) (fun k => by
      by_cases h : k.1 ∈ ch
      · simp only [dif_pos h]
        exact ⟨bounded_of_bounded_comp (fun t : ZMod (q k.1) × ZMod (bounded_range_condition k.1) × ZMod (q' k.1) => t.2.2)
          ((ζ' k.1 h).toInv_100.fix _ (hX' k)), (ζ' k.1 h).toInv_100.mean _ (hX' k)⟩
      · simp only [dif_neg h]
        exact ⟨bounded_of_bounded_comp (fun t : ZMod (q k.1) × ZMod (bounded_range_condition k.1) × ZMod (q' k.1) => t.1)
          ((J k.1).fix _ (hX₁ k)), (J k.1).mean _ (hX₁ k)⟩)
  rw [hsplit]
  show prime_power_fiber_scaling_finset_sum Finset.univ (fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toInv_100.Y (fun o => (Z o).1 k)) ⊞₂
      prime_power_fiber_scaling_finset_sum Finset.univ (fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toInv_100.Y (fun o => (Z o).2 k)) = _
  congr 1
  · refine congrArg _ (funext fun i => ?_)
    show _ = (if h : i.1.1 ∈ ch then (ζ' i.1.1 h).Y (X' i.1) else (J i.1.1).Y (X₁ i.1))
    rw [dif_pos i.2]
    have hx : (fun o => (Z o).1 i) = X' i.1 := funext fun o => (hch i.1 i.2 o).symm
    rw [hx]
  · refine congrArg _ (funext fun i => ?_)
    show _ = (if h : i.1.1 ∈ ch then (ζ' i.1.1 h).Y (X' i.1) else (J i.1.1).Y (X₁ i.1))
    rw [dif_neg i.2]
    have hx : (fun o => (Z o).2 i) = X₁ i.1 := funext fun o => (hoff i.1 i.2 o).symm
    rw [hx]
    rfl

end ExtendedRiemannHypothesis_1.ResidueDistribution_6
