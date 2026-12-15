module
public import P.UniformPolynomialBoundCondition_M04432
public import P.CombinePolynomialThresholds_M59593
public import P.PolynomialHeightBound_M37832
public import P.IntegerPolynomialHeight_M90039
public import Mathlib.Computability.Partrec

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
open Polynomial

def computable_polynomial_bounds (C : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H k : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    2 ≤ k → ∀ X : ℕ, |(polynomial_solution_count f k X : ℝ) - integer_polynomial_weight f k * X| ≤
      (C f.natDegree H k : ℝ) * (X : ℝ) ^ (1 - prime_polynomial_real_bound_1 f.natDegree (A f.natDegree) / 2)

def integral_polynomial_bound (T : ℕ → ℕ → ℕ) (r : ℕ) : ℕ := T (3 * r + 1) 3

def derived_polynomial_bound (T : ℕ → ℕ → ℕ) (r H k : ℕ) : ℕ :=
  combined_polynomial_cutoff coefficient_bound_of_doubled_height polynomial_cutoff_complexity_budget r H k (integral_polynomial_bound T r)

def computable_polynomial_threshold : Prop :=
  Computable fun x : ℕ × ℕ × ℕ × ℕ × ℕ => polynomial_cutoff_complexity_budget x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

def effective_polynomial_estimate : Prop := Computable fun x : ℕ × ℕ × ℕ => coefficient_bound_of_doubled_height x.1 x.2.1 x.2.2

def computable_ternary_threshold : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Computable₂ T → Computable fun x : ℕ × ℕ × ℕ => derived_polynomial_bound T x.1 x.2.1 x.2.2

def computable_auxiliary_bounds : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Computable₂ T → Computable₂ (polynomial_iteration_bound T) ∧ Computable (integral_polynomial_bound T)

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
