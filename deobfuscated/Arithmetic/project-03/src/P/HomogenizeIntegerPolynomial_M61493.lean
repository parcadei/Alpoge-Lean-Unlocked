module
public import P.PolynomialEstimateOfPrimeIdeal_M04309
public import P.NormHomogenize_M56035

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open MvPolynomial

def homogenize_integer_polynomial (d : ℕ) (f : Polynomial ℤ) : MvPolynomial (Fin 2) ℤ := homogenize_integer_polynomial_1 d f * X 0 * X 1

def multivariate_polynomial_condition_78 : Prop := ∀ D t : ℕ, effective_ridout_condition_1 (degree_growth_bound_3 D t) D (2 + 2 / (3 * ((t : ℝ) + 1)))

def homogenization_condition : Prop :=
  ∀ (d : ℕ) (f : Polynomial ℤ), f.natDegree = d → 2 ≤ d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ridout_form_condition (d + 2) (homogenize_integer_polynomial d f) ∧ CompatibleTorsionAction (homogenize_integer_polynomial d f) = coefficientNorm_1 f

def binary_polynomial_condition_2 : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ m x y : ℤ, m ≠ 0 → x ≠ 0 → y ≠ 0 →
    ridout_prime_weight S (m * x * y) ≤ Real.log |(m : ℝ)| + Real.log |(x : ℝ)| + Real.log |(y : ℝ)| +
        Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) ∧
      1 / (|(x : ℝ)| * |(y : ℝ)|) ≤ ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)

end w_arith.Roth_1
