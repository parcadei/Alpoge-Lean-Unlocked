import P.NumberFieldCoordinateConditions_M89191

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.IntegralExtensionTheory
open MvPolynomial Metric

def number_field_relation_condition_1 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) (P Q : MvPolynomial σ ℂ), ContainsSpecialLinear_1 R → bounded_automorphy_condition R S →
  ¬ {z | ∃ b, S b ∧ eval b Q ≠ 0 ∧ z * eval b Q = eval b P}.Countable →
  ∃ c : ℂ → σ → ℂ, DifferentiableOn ℂ c (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1, S (c t)) ∧ eval (c 0) Q ≠ 0 ∧
    deriv (fun t => eval (c t) P / eval (c t) Q) 0 ≠ 0
def differential_polynomial_condition_26 : Prop := intermediate_valuation_condition_3 → continuous_differential_condition_4

end PolynomialMethods.IntegralExtensionTheory
