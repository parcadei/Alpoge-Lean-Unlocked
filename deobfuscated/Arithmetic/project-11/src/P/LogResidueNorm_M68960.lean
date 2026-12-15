import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

section

noncomputable section

namespace ExplicitBounds_1.NumberFieldIdeals_2

open NumberField

def log_residue_norm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def ideal_weight {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def field_transform {F : Type} [Field F] (X : F) : F := 4 * X / (1 + X) ^ 2

def integral_degree_bound_5 (d : ℕ) : ℕ := 100 * (d + 1) ^ 3

def combined_polynomial_bound_1 (d r : ℕ) : ℕ := 100 * (integral_degree_bound_5 d + (d + 1) * r ^ 4)

end ExplicitBounds_1.NumberFieldIdeals_2
