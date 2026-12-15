import P.SeparatingFormFamily_M24717

set_option autoImplicit false
namespace UniformPoints_1.FieldPointFunctor
open MvPolynomial IntermediateField DynamicalSetting_1 GT UniformBounds_1.GeneralPosition_1 Set
def Uniformly_1 (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ), N ≤ σ → ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ σ → ∀ X : Set (Fin N → k), CutOutInWeight_1 σ X → p (ack 23 (σ + 1)) (K : Set k) X
def Uniform_1 : Prop := Uniformly_1 fun B K X => (∃ e, Dominates_1 e X) → ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ poi_100 K X, eval x P = 0
def Lang_1 : Prop := Uniformly_1 fun B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ poi_100 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred_1 X Z ∧ CutOutInWeight_1 B Z ∧ ∀ e, ¬ Dominates_1 e Z
def Count_1 : Prop := Uniformly_1 fun {k _ N} B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → GeneralType_1 k (adjoin k (range ξ))) → (poi_100 K X).encard ≤ B
end UniformPoints_1.FieldPointFunctor
