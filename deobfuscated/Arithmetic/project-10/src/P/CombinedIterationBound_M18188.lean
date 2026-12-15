module
public import P.IterationBound_M55102
public import P.SzpiroIndex_M26041

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real

def combined_iteration_bound (c : ℕ) (P S : ℕ → ℕ) (n : ℕ) : ℕ :=
  80 * c ^ 2 * (72 * (n + 1) ^ 2) * P (3 * n + 2) * (S n + 1)

def computable_bound_transform_1 (K : ℕ → ℕ) : ℕ → ℕ := combined_iteration_bound measure_scale_5 iterated_elliptic_curve_count_bound (szpiro_bound_of_unary_function K)

def real_computation_condition : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) → curve_measure_bound_family (computable_bound_transform_1 K)

def computable_real_condition : Prop :=
  ∀ (c : ℕ) (P S : ℕ → ℕ), weierstrass_analytic_condition → admissible_weierstrass_coefficients → weierstrass_analytic_condition_2 → uniform_curve_bound_condition c →
    analytic_weierstrass_condition_1 → weierstrass_bound_condition P → sharp_szpiro_condition_1 → unary_growth_condition S →
      curve_measure_bound_family (combined_iteration_bound c P S)

def computable_real_bound_1 : Prop :=
  Computable iteration_bound ∧ Computable iterated_elliptic_curve_count_bound ∧ Computable arithmetic_growth_function ∧
    ∀ K : ℕ → ℕ, Computable K → Computable (computable_bound_transform_1 K)

end Corollaries_1
