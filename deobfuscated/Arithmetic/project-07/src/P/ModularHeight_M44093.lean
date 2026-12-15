module

public import Mathlib.NumberTheory.Modular

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace PolynomialMinor

def modular_height_1 (τ : ℍ) : ℝ := ⨆ γ : SL(2, ℤ), (γ • τ).im

end PolynomialMinor
