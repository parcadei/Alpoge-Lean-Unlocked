import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Padics.PadicNorm

section

noncomputable section
namespace ExplicitBounds_1.LocalArithmetic_1

def rational_place_norm (w : Option Nat.Primes) (x : ℚ) : ℝ := w.elim |(x : ℝ)| fun q => (padicNorm q x : ℚ)

end ExplicitBounds_1.LocalArithmetic_1
