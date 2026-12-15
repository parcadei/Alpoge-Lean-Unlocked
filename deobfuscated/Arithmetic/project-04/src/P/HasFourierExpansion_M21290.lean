module
public import P.UpperHalfPlaneValue_M15832
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic

variable {A : Type*} [CommRing A] [Algebra A ℂ]

def has_fourier_expansion_1 (N a : ℕ) (c : ℕ → A) (f : ℍ → ℂ) : Prop :=
  ∀ τ : ℍ, HasSum (fun n ↦ algebraMap A ℂ (c n) * qParam N τ ^ n) (qParam N τ ^ a * f τ)

def has_bivariate_q_expansion (N a b : ℕ) (c : ℕ → ℕ → A) (f : ℍ → ℍ → ℂ) : Prop :=
  ∀ τ σ : ℍ, HasSum
    (fun p : ℕ × ℕ ↦ algebraMap A ℂ (c p.1 p.2) * qParam N τ ^ p.1 * qParam N σ ^ p.2)
    (qParam N τ ^ a * qParam N σ ^ b * f τ σ)

end ModularForm
