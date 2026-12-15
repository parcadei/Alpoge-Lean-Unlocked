module

public import P.RationalBoxApproximation_M51188

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FiniteMass_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem scaled_filtration_invariant_family {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ] {Q q : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] (ξ : Inv_100 w (Box Q)) (y : Inv_100 w (Box q)) : Le combine_residue_families_1 ξ y 0 := by
  have hs : ∀ a b : Box Q, a = b := fun a b => funext fun α => isEmptyElim α
  refine ⟨fun d => ⟨fun a b _ => hs a b, fun a => ⟨a, hs _ _⟩⟩, fun A X _ => ?_⟩
  have hA : (fun o => combine_residue_families_1 (A o) (X o)) = A := funext fun o => hs _ _
  rw [hA, dist_self]

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FiniteMass_1
