module
public import P.FinitePrimeConditionOfWeierstrass_M83014

@[expose] public section

namespace Corollaries_1

open Filter Topology

def prime_log_condition_1 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ (j m : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ),
    j ≤ m → (∀ b, v b ≠ 0) →
      Real.log |((weierstrass_integer_matrix A B j v).det : ℝ)| ≤ Real.log ((4 ^ j).factorial : ℝ) +
        ∑ b, (((4 : ℝ) ^ j - 1) / 4 ^ m * Real.log ‖(weierstrass_coordinate_map A B)^[m] (v b)‖ +
          3 * j * C * weierstrass_height_1 A B)

def prime_log_sum_condition : Prop := weierstrass_polynomial_condition_9 → weierstrass_polynomial_condition_10 → prime_log_condition_1

def prime_log_condition : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ p : ℕ, p.Prime →
    ∀ (j m : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ), j ≤ m → (∀ b, IsCoprime (v b 0) (v b 1)) →
      (weierstrass_integer_matrix A B j v).det ≠ 0 →
        ∑ b, (((4 : ℝ) ^ j - 1) / 4 ^ m *
            (padicValNat p (Int.gcd ((weierstrass_coordinate_map A B)^[m] (v b) 0) ((weierstrass_coordinate_map A B)^[m] (v b) 1)) : ℝ) -
          3 * j * (padicValInt p (4 * weierstrass_invariant A B) : ℝ)) ≤
          (padicValInt p (weierstrass_integer_matrix A B j v).det : ℝ)

def prime_log_growth_condition : Prop := weierstrass_polynomial_condition_10 → prime_log_condition

def prime_log_estimate_1 : Prop :=
  weierstrass_polynomial_condition → weierstrass_polynomial_condition_11 → weierstrass_polynomial_condition_10 → prime_log_condition_1 → prime_log_condition → weierstrass_integer_matrix_det_ne_zero →
    weierstrass_polynomial_condition_14 → weierstrass_equation_condition_1 → weierstrass_prime_log_sum_bound

def prime_log_condition_2 : Prop :=
  weierstrass_polynomial_condition → weierstrass_polynomial_condition_11 → weierstrass_polynomial_condition_10 → weierstrass_polynomial_condition_9 → weierstrass_coefficient_condition

theorem weierstrass_condition_of_prime_log_bounds (hU : prime_log_sum_condition) (hL : prime_log_growth_condition)
    (hP : prime_log_estimate_1) : weierstrass_polynomial_condition_4 :=
  fun hC hF h_arg_9446 hA h_loc_11407 hDiv hN ↦ hP hC hF h_arg_9446 (hU hA h_arg_9446) (hL h_arg_9446) h_loc_11407 hDiv hN

end Corollaries_1
