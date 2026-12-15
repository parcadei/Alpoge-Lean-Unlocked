import P.SeparatingFormFamily_M36030

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1
open MvPolynomial IntermediateField DynamicalSetting_1 GT
open UniformBounds_1.GeneralPosition_1 (CutOutInWeight_1 poi_100)

def matrix_row_condition {k : Type} [Field k] {N : ℕ} (σ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (W : IntermediateField k L),
    (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ W ≤ adjoin k (Set.range ξ) ∧ W ≠ ⊥ ∧ IterateUpperBound σ k W
def complex_realization_of_matrix_row : Prop := Uniformly_1 fun σ B K X => matrix_row_condition σ X → complex_realization_condition B K X
def homogeneous_separator_condition : Prop := Uniformly_1 fun σ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ poi_100 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred_1 X Z ∧ CutOutInWeight_1 B Z ∧ ¬ matrix_row_condition σ Z
def FiltrationBreakpoints : Prop := ∀ n : ℕ, ∃ σ, ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K], Algebra.trdeg k K ≤ n → GeneralType_1 k K → IterateUpperBound σ k K
def filtration_number_field_extension_condition : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ σ, ∀ n ∈ Set.Icc 1 σ, ∀ m ∈ Set.Icc 1 σ, ∀ (K R : Type) [Field K] [NumberField K] [Field R] [Algebra K R]
  (z : Fin n → R) (D : Fin n → Derivation K R R) (r : ℕ) (ψ : Fin r → R), Module.finrank ℚ K ≤ σ → UniformBounds_1.GeometricReductionHypotheses K R →
  IsTranscendenceBasis K z → (Matrix.of fun i j => D i (z j)) = 1 →
  (∀ᶠ j : ℕ in Filter.atTop, Module.rank K (Submodule.span K {g | Regular_1 D j g}) ≤ σ * j ^ n) →
  Submodule.span K (Set.range ψ) = {g | Regular_1 D m g} → adjoin K {a | ∃ i j, a = ψ i / ψ j} = ⊤ →
    ∃ B ≤ G σ, ∃ P : MvPolynomial (Fin r) K, P.IsHomogeneous B ∧ aeval ψ P ≠ 0 ∧
      ∀ x, (∀ (e : ℕ) (Q : MvPolynomial (Fin r) K), Q.IsHomogeneous e → aeval ψ Q = 0 → eval x Q = 0) → eval x P = 0

def extension_separator_and_filtration_conditions : Prop := complex_realization_of_matrix_row ∧ homogeneous_separator_condition ∧ FiltrationBreakpoints ∧ filtration_number_field_extension_condition
end UniformPoints_1
