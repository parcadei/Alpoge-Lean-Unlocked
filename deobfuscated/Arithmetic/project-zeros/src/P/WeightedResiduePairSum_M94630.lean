module
public import P.AdjointInvariantProjector_M93831

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

def _root_.com_125.FlatUltrafilterModel.weighted_residue_pair_sum (w : FlatUltrafilterModel) {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q bounded_range_condition : σ → ℕ} (t : ℝ)
    (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ) (X₁ : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1))
    (E : ∀ k : σ × Fin N, characteristic_locus → ZMod (bounded_range_condition k.1)) : w.A.M.F :=
  prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun k : σ × Fin N => k.1 ∈ A) fun k =>
    t.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction
      (fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (P : ℕ)), (X₁ k ω).val / Ω k.1))

end ExtendedRiemannHypothesis_1
