import P.SeparatingFormFamily_M24717

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1
open MvPolynomial IntermediateField DynamicalSetting_1 GT
open UniformBounds_1.GeneralPosition_1 (CutOutInWeight_1 poi_100)

def IterateUpperBound (σ : ℕ) (k K : Type) [Field k] [Field K] [Algebra k K] : Prop :=
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ m ≤ σ ∧ g ≠ 0 ∧ Regular_1 D m g ∧ ∀ i, Regular_1 D m (g * z i)
section
variable {k : Type} [Field k] {N : ℕ}
def Dominates_1 (σ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (a : Fin σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k)
    (W : IntermediateField k L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ i, (a i).totalDegree ≤ σ) ∧ b.totalDegree ≤ σ ∧
    W = adjoin k (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ IterateUpperBound σ k W
def complex_realization_condition (B : ℕ) (K : Set k) (X : Set (Fin N → k)) : Prop :=
  ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ poi_100 K X, eval x P = 0
end
def Uniformly_1 (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ), N ≤ σ → ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ σ → ∀ X : Set (Fin N → k), CutOutInWeight_1 σ X → p σ (G σ) (K : Set k) X

def Uniform_1 : Prop := Uniformly_1 fun σ B K X => Dominates_1 σ X → complex_realization_condition B K X
def Smooth_1 : Prop := Uniformly_1 fun {k _ N} _ B K X => ∀ (F : MvPolynomial (Fin N) k) (δ : ℕ), 3 ≤ N → N < δ → F.IsHomogeneous δ →
  (∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) → X = {x | eval x F = 0} → complex_realization_condition B K X
def SeparatingFormFamily : Prop := ∀ μ : ℕ → ℕ, Computable μ → Uniformly_1 fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ poi_100 K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, Irred_1 X Z ∧ ∃ e ≤ B, CutOutInWeight_1 e Z ∧ ¬ Dominates_1 (μ e) Z
def Count_1 : Prop := Uniformly_1 fun {k _ N} σ B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → IterateUpperBound σ k (adjoin k (Set.range ξ))) → (poi_100 K X).encard ≤ B

def Quantitative_1 : Prop := Uniform_1 ∧ Smooth_1 ∧ SeparatingFormFamily ∧ Count_1
end UniformPoints_1
