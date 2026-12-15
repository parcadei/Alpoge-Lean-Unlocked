import Mathlib
import P.ExistsColumnChoiceForDetProduct_M10184
import P.WeightedIrreducibilityBounds_M75648

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1.K

noncomputable section

def complex_cross_ratio (t : ℝ) : ℝ := 2 * t / (1 + Real.sqrt (1 + 4 * t ^ 2))
def sign_order_of_weights_3 (u : ℝ) : ℝ := (u + Real.sqrt (u ^ 2 + 4)) / 2
def complex_phase_1 (t u : ℝ) : ℂ := complex_cross_ratio t + (3 / 4 + sign_order_of_weights_3 u) * Complex.I
def shifted_cyclic_ratio {ι ν : Type} (e₁ e₂ : ν → ι) (x : ι → ℝ) (n : ν) : ℂ := complex_phase_1 (x (e₁ n)) (x (e₂ n))

def polynomial_matrix_identity_and_normalization : Prop :=
  (∃ K : LinearApproximation.PolynomialListBounds 8, ∀ (ι ν : Type) [Fintype ι] [DecidableEq ι] [Fintype ν] (e₁ e₂ : ν → ι) (S : ℕ),
    Function.Injective (Sum.elim e₁ e₂) → 16 ≤ S → Fintype.card ι ≤ S →
      ∃ L : List (LinearApproximation.Mie_100 ι), K.ok S L ∧ ∀ n,
        (fun x => (shifted_cyclic_ratio e₁ e₂ x n).re) ∈ LinearApproximation.W L ∧ (fun x => (shifted_cyclic_ratio e₁ e₂ x n).im) ∈ LinearApproximation.W L ∧
        (fun x => (EllipticFunctionArithmetic.complex_differential_factor (shifted_cyclic_ratio e₁ e₂ x n)).re) ∈ LinearApproximation.W L ^ 4 ∧
        (fun x => (EllipticFunctionArithmetic.complex_differential_factor (shifted_cyclic_ratio e₁ e₂ x n)).im) ∈ LinearApproximation.W L ^ 4) ∧
  Continuous (fun p : ℝ × ℝ => complex_phase_1 p.1 p.2) ∧ Function.Injective (fun p : ℝ × ℝ => complex_phase_1 p.1 p.2) ∧
  Set.range (fun p : ℝ × ℝ => complex_phase_1 p.1 p.2) = {z | |z.re| < 1 ∧ 3 / 4 < z.im}

end

end ContinuousDifferentiability_1.K
