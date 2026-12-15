module
public import P.Core_M77255
public import Mathlib.NumberTheory.Padics.PadicNorm

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.Fra_100
open MvPolynomial w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel

variable {Z σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]

open Classical in
def local_coordinate_weight (z : Z → ℚ) (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (I : σ → σ ⊕ ν) (b : Nat.Primes → σ → σ ⊕ ν) : ℝ :=
  Real.log |((coordinate_minor x v I : ℚ) : ℝ)| +
    ∑ᶠ q : Nat.Primes, (Real.log ((padicNorm q (coordinate_minor x v (b q)) : ℚ) : ℝ) -
      if (∀ j, z j ≠ 0 → padicNorm q (z j) = 1) ∧ ∃ s, padicNorm q (x (b q s)) ≠ 1 then Real.log (q : ℕ) else 0)

def padic_norm_polynomial_condition : Prop := ∀ (Z σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (z : Z → ℚ)
  (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (E : ℝ), projective_integrality_at z x v E ↔
    ∀ (I : σ → σ ⊕ ν) (b : Nat.Primes → σ → σ ⊕ ν), coordinate_minor x v I ≠ 0 → (∀ q, coordinate_minor x v (b q) ≠ 0) →
      local_coordinate_weight z x v I b ≤ E

end w_arith.PolynomialMeasure_10.Fra_100
