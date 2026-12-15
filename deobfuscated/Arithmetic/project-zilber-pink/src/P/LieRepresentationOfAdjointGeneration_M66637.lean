import P.ExistsBoundedAnnihilatorOfAeval_M37478

set_option autoImplicit false
noncomputable section
namespace finite_scale_index
open Matrix

variable (ℓ : ℕ) [Fact ℓ.Prime]

def TwoPointTestFunction {n : ℕ} (u : ℕ → transform_compatible n ℤ) (g : transform_compatible n ℚ_[ℓ]) : Prop := ∀ (j : ℕ) i k, ‖g i k - u (ℓ ^ j) i k‖ ≤ (ℓ : ℝ) ^ (-(j : ℤ))

def IsHypersurfacePresentation.LevelIndexedCoordinateFamily.lie_representation_of_adjoint_generation {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (s : Finset ℂ) (y : complex_coordinate_condition D.n ℝ) : Set (transform_compatible D.n ℚ_[ℓ]) :=
  {g | ∃ σ u, (∀ z ∈ s, σ z = z) ∧ C.GaloisLevelCompatibility σ y y u ∧ TwoPointTestFunction ℓ u g}

def UniformTestBounds {n : ℕ} {K : Type} [Field K] (H : Set (transform_compatible n K)) (W : Submodule K (complex_coordinate_condition n K)) : Prop := ∀ g ∈ H, ∀ w ∈ W, g *ᵥ w ∈ W

def torsion_map_lifting : Prop := Nonempty DerivationEmbeddingInvariance ∧ ∀ (S : DerivationEmbeddingInvariance) (D : IsHypersurfacePresentation) (ℓ : ℕ) [Fact ℓ.Prime], ∀ y ∈ D.X,
  (∃ s : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃! g, ∃ u, (S.C D).GaloisLevelCompatibility σ y y u ∧ TwoPointTestFunction ℓ u g) ∧ ∀ s,
    (∀ a, (∀ g ∈ (S.C D).lie_representation_of_adjoint_generation ℓ s y, g *ᵥ a = a) ↔
      a ∈ Submodule.span ℚ_[ℓ] ((fun b i => (b i : ℚ_[ℓ])) '' {b : complex_coordinate_condition D.n ℚ | ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field b = 0})) ∧
    ∀ W, UniformTestBounds ((S.C D).lie_representation_of_adjoint_generation ℓ s y) W → ∃ W', IsCompl W W' ∧ UniformTestBounds ((S.C D).lie_representation_of_adjoint_generation ℓ s y) W'

end finite_scale_index
