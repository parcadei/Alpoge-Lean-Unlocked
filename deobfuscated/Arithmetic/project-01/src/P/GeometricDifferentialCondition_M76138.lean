module
public import P.SectionsAlgebra_M77610

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open CategoryTheory AlgebraicGeometry Filter Topology

def geometric_differential_condition_3 : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ) (V : Set (Fin n → ℂ)) (z : Fin n → ℂ), IsOpen V → z ∈ V →
    DifferentiableOn ℂ f V → HasStrictFDerivAt f (fderiv ℂ f z) z

def scheme_differential_condition_1 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety_1 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.poi_100 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety_1.AbelianExponentialMap t u →
    N.det ≠ 0 →
    ∀ (W : A.toOver.left.Opens) (_ : Nonempty W), IsAffineOpen W → ∀ z₀ : Fin A.dim → ℂ,
      (∀ᶠ z in 𝓝 z₀, ⊤ ≤ (Additive.toMul (A.matrix_period_point u N M z)).left ⁻¹ᵁ W) →
      ∀ v : Fin A.dim → ℂ, v ≠ 0 → ∃ s : Γ(A.toOver.left, W),
        fderiv ℂ (fun z =>
          AbelianVariety_1.sectionValue_1 (Additive.toMul (A.matrix_period_point u N M z)).left W s) z₀ v ≠ 0

def geometric_derivation_condition : Prop :=
  geometric_differential_condition_3 → scheme_differential_condition_1 → scheme_presentation_condition

end w_arith.AbelianHeights_1
