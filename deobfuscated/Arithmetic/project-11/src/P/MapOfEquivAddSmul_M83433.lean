import P.RowDependenceOrExistsInvertibleMinor_M90466
import P.SpecializedRootHeightBound_M27007

section

noncomputable section
namespace w_arith.V.AlgebraicSpecialization_1
open AbcStatement_1 MvPolynomial w_arith.V.EffectiveForm_1
open Fintype (card)

def map_of_equiv_add_smul {σ R : Type} [Fintype σ] [CommRing R] (e v : σ → R) (f : MvPolynomial σ ℤ) : R :=
  ∑ i, v i * aeval e (pderiv i f)

def weighted_integer_polynomial_condition {σ : Type} [Fintype σ] (M : ℕ) (e v : σ → ℚ) (f : MvPolynomial σ ℤ) : Prop := ∀ q : ℕ, q.Prime →
  padicNorm q (map_of_equiv_add_smul e v f) ≤ padicNorm q (aeval e f) * if q ∣ M ∨ padicNorm q (aeval e f) = 1 then 1 else q

def rational_exponent_condition {σ : Type} [Fintype σ] (g M : ℕ) (e : σ → ℚ) : Prop := ∀ v : σ → ℚ,
  (∀ f, Bounded_1 g f → g * |map_of_equiv_add_smul e v f| ≤ |aeval e f| ∧ weighted_integer_polynomial_condition M e v f) → v = 0

variable (G : ℕ → ℕ)

def polynomial_weight_condition_10 : Prop := ∀ (g n m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (z : Fin (n + 1) → ℂ), n ≤ g → ExplicitBounds_1.NumberFieldIdeals_1.IntegralConjugateFamily m π z →
  rational_exponent_condition (G g) (m * (G g).factorial) fun i : Fin (minpoly ℚ (z 0)).natDegree => (minpoly ℚ (z 0)).coeff i

def minpoly_coefficient_bound : Prop := ∀ (n m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (L : ℝ) (z : Fin (n + 1) → ℂ), 0 ≤ L →
  ExplicitBounds_1.NumberFieldIdeals_1.IntegralConjugateFamily m π z → ‖z‖ ≤ Real.exp L → (minpoly ℚ (z 0)).natDegree ≤ n + 1 ∧
    ∀ i, ∃ a : ℤ, (minpoly ℚ (z 0)).coeff i = a ∧ |(a : ℝ)| ≤ Real.exp ((n + 1) * (L + 1))

end w_arith.V.AlgebraicSpecialization_1
