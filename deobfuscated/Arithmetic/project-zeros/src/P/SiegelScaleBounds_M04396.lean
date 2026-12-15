module

public import P.NegMulErrorBound_M48366

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

def siegel_scale_bounds (sc : RationalUltrascale) {σ : Type} [Fintype σ] [DecidableEq σ] (p : σ → ℕ → ℝ → ℝ≥0) {q : σ → ℕ}
    [∀ α, NeZero (q α)] (y : Inv_100 w (∀ α, ZMod (q α))) (lo U δ : ℝ) : Prop :=
  ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) →
    ∀ J : ∀ α, w.InvariantPairApproximation sc (Q α) (p α),
      Le combine_residue_families_1 (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) y (δ * Real.sqrt (Fintype.card σ))

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition
