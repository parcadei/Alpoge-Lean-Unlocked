import P.SeparatingFormFamily_M91941

set_option autoImplicit false
namespace UniformPoints_1
open IntermediateField GT UniformBounds_1 Set
def intermediate_field_algebraicity_condition : Prop := PrimeFamilyCompatibility fun k Ω R _ _ _ _ _ _ => ∀ (s q d : ℕ) (t : Fin q → Ω) (y : Fin d → R) (θ : R) (P : MvPolynomial (Option (Fin q ⊕ Fin d)) k),
  let x : Option (Fin q ⊕ Fin d) → R := (·.elim θ (Sum.elim (algebraMap Ω R ∘ t) y))
  GeometricReductionHypotheses k Ω → GeometricReductionHypotheses Ω R → GeneralType_1 Ω R → IsTranscendenceBasis k t → IsTranscendenceBasis Ω y → adjoin k (range x) = ⊤ → P ≠ 0 → MvPolynomial.aeval x P = 0 →
    q + d + P.totalDegree ≤ s → ∀ n ≥ ack 8 (s + 1), ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] (ι : Fin n → R →ₐ[Ω] L), DerivationEmbeddingFamily ι →
      ∃ W : IntermediateField k L, GeneralType_1 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
end UniformPoints_1
