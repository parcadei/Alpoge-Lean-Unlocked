module

public import P.AdjointInvariantProjector_M93831
public import P.RatioLeLocalLifting_M92413
public import P.SiegelUniformizationCompEquiv_M37323

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueDistribution_6

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1

variable {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' bounded_range_condition : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (bounded_range_condition α)]

theorem coordinate_event_relation (X₁ : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1)) (E : ∀ k : σ × Fin N, characteristic_locus → ZMod (bounded_range_condition k.1))
    (X' : ∀ k : σ × Fin N, characteristic_locus → ZMod (q' k.1)) (hU : siegel_uniformization_1 (fun ω k => (X₁ k ω, E k ω, X' k ω))) :
    siegel_uniformization_1 (fun ω k => residue_family_transform ch X₁ E X' k ω) := by
  let h : ∀ k : σ × Fin N, ZMod (bounded_range_condition k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun k b =>
    if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((bounded_range_condition k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
  let sh : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (bounded_range_condition k.1) × ZMod (q' k.1) ≃
      ZMod (q k.1) × ZMod (bounded_range_condition k.1) × ZMod (q' k.1) := fun k =>
    { toFun := fun p => (p.1 + h k p.2, p.2)
      invFun := fun p => (p.1 - h k p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 := Ari_102.number_field_zeta_condition.ResidueDistributions.siegel_uniformization_comp_equiv hU (Equiv.piCongrRight sh)
  have h2 : (fun ω => (Equiv.piCongrRight sh) (fun k => (X₁ k ω, E k ω, X' k ω))) =
      fun ω k => (residue_family_transform ch X₁ E X' k ω, (E k ω, X' k ω)) := by
    funext ω k
    simp only [Equiv.piCongrRight_apply, sh, h, Equiv.coe_fn_mk, residue_family_transform]
    by_cases hk : k.1 ∈ ch <;> simp [hk, add_assoc]
  rw [h2] at h1
  exact siegel_uniformization_fst_of_prod h1

end ExtendedRiemannHypothesis_1.ResidueDistribution_6
