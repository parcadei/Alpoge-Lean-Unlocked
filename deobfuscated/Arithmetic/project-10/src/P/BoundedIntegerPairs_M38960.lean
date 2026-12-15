module
public import P.PrimeFinsetConditionZero_M94625
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open AbcStatement_1 Corollaries_1.PrimeWeights_3 WeierstrassCurve

def bounded_integer_pairs_1 (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) : Set (ℤ × ℤ) :=
  {q | szpiro_pair_condition q.1 q.2 ∧ weierstrass_invariant q.1 q.2 ≠ 0 ∧ (integer_pair_bound_1 f q.1 q.2 : ℝ) ≤ X}

def local_curve_bound_1 (C : ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, prime_family_bound_spec f → ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X →
    (bounded_integer_pairs_1 f X).Finite ∧
    |((bounded_integer_pairs_1 f X).ncard : ℝ) - height_iteration_bound f * X ^ ((5 : ℝ) / 6)| ≤
      C n * X ^ ((5 : ℝ) / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1))

def curve_prime_asymptotic_condition : Prop :=
  ∀ K C : ℕ → ℕ, number_field_estimate K → uniform_measure_bound C →
    local_curve_bound_1 (combined_prime_bound (combined_measure_bound K C) (combined_growth_bound_1 (combined_measure_bound K C)))

def curve_prime_asymptotic_equivalence : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, prime_family_bound_spec f →
    Multipliable (fun p : Nat.Primes => local_polynomial_weight f p) ∧ 0 < height_iteration_bound f

def prime_reduction_bound_2 (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → (szpiro_height_ball X).Finite ∧
    |((szpiro_height_ball X).ncard : ℝ) - local_exponent_euler_product_constant * X ^ ((5 : ℝ) / 6)| ≤
      C n * X ^ ((5 : ℝ) / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1))

def curve_prime_condition_1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → (szpiro_height_ball X).Finite ∧
    |((szpiro_height_ball X).ncard : ℝ) - local_exponent_euler_product_constant * X ^ ((5 : ℝ) / 6)| ≤
      C * X ^ ((5 : ℝ) / 6 - 1 / 3240 + ε)

def reduction_condition_3 : Prop :=
  0 < local_exponent_euler_product_constant ∧ (∀ X : ℝ, (szpiro_height_ball X).Finite) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun X : ℝ => ((szpiro_height_ball X).ncard : ℝ))
      fun X : ℝ => local_exponent_euler_product_constant * X ^ ((5 : ℝ) / 6)

def weierstrass_prime_condition_7 : Prop :=
  ∀ K C : ℕ → ℕ, number_field_estimate K → uniform_measure_bound C →
    prime_reduction_bound_2 (combined_prime_bound (combined_measure_bound K C) (combined_growth_bound_1 (combined_measure_bound K C)))

def curve_prime_asymptotic_bound : Prop := SmoothHypersurfaceEstimates → multivariate_degree_condition → curve_prime_condition_1

def weierstrass_prime_asymptotics : Prop := SmoothHypersurfaceEstimates → multivariate_degree_condition → reduction_condition_3

def local_model_condition_1 : Prop :=
  ∀ K C : ℕ → ℕ, Computable K → Computable C →
    Computable (combined_prime_bound (combined_measure_bound K C) (combined_growth_bound_1 (combined_measure_bound K C)))

def curve_prime_asymptotic_estimate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]), E.Δ ≠ 0 →
    ∃ (W : WeierstrassCurve ℤ_[p]) (κ : SzpiroCase), IsModelOf_1 W E ∧ has_reduction_type W κ

def curve_prime_asymptotic_comparison : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]), E.Δ ≠ 0 →
    ∀ (W W' : WeierstrassCurve ℤ_[p]) (κ κ' : SzpiroCase), IsModelOf_1 W E → IsModelOf_1 W' E →
      has_reduction_type W κ → has_reduction_type W' κ' → κ = κ' ∧ W.Δ.valuation = W'.Δ.valuation

def curve_reduction_condition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]), E.Δ ≠ 0 →
    ∀ (W : WeierstrassCurve ℤ_[p]) (κ : SzpiroCase), IsModelOf_1 W E → has_reduction_type W κ →
      conductorExponent_1 E + κ.reduction_multiplicity = W.Δ.valuation + 1

def curve_prime_asymptotic_limit : Prop :=
  ∀ A B : ℤ, szpiro_pair_condition A B → weierstrass_invariant A B ≠ 0 →
    conductor_1 (curve_of_invariants A B) = integer_pair_bound_1 local_discriminant_exponent A B

end Corollaries_1.ConductorCount_1
