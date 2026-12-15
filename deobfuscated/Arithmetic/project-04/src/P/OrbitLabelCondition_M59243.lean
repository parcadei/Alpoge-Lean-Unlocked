import P.SeparatingFormFamily_M91941

set_option autoImplicit false
namespace UniformPoints_1
open IntermediateField GT

def orbit_label_condition : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ n : ℕ, ∀ m ≥ G n, ∀ (k N : Type) [Field k] [CharZero k] [Field N] [Algebra k N] (K : IntermediateField k N) [IsGalois K N]
  (z : Fin n → N) (D : Fin n → Derivation k N N), UniformBounds_1.GeometricReductionHypotheses k N → GeneralType_1 k N → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → (∀ i, z i ∈ K) →
    adjoin k {a | ∃ g ∈ K, ∃ g' ∈ K, Regular_1 D m g ∧ Regular_1 D m g' ∧ a = g / g'} = K
def dedekind_arithmetic_condition_2 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (n : ℕ) (v : ℝ) (k N : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field N] [Algebra k N]
  (z : Fin n → N) (D : Fin n → Derivation k N N), GeneralType_1 k N → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 →
    (∀ᶠ j : ℕ in Filter.atTop, (Module.finrank k (Submodule.span k {g | Regular_1 D j g}) : ℝ) ≤ v * j ^ n) → Finite (N ≃ₐ[k] N) ∧ (Nat.card (N ≃ₐ[k] N) : ℝ) ≤ G n * v
end UniformPoints_1
