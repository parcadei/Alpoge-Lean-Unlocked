module
public import P.LiftOfValuationAndNonresonance_M38405

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Dual.ideal_norm_bound

def period_relation_ideal_le_base_change : Prop := ∀ [Algebra base_field ℂ] (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < g → 0 < M →
  NonvanishingHolomorphicLift τ → (∀ z, the_102 M τ z ≠ 0) → DenseRange (eve_101 τ) →
  (∀ c, Differentiable ℂ fun z => the_102 M τ z c) →
  period_relation_ideal ℂ (RingHom.id ℂ) τ M ≤
    Ideal.map (MvPolynomial.map (algebraMap base_field ℂ)) (period_relation_ideal base_field (algebraMap base_field ℂ) τ M)

end w_arith.AbelianHeights_1.Dual.ideal_norm_bound
