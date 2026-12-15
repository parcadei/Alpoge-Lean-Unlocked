module
public import P.WeierstrassBound_M21419
public import P.WeierstrassConditionOfPrimeLogBounds_M73549

@[expose] public section

namespace Corollaries_1

open Real

def weierstrass_coordinate_log_norm_error_bound (C : ℝ) : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ v : Fin 2 → ℝ, v ≠ 0 →
    |Real.log ‖weierstrass_coordinate_map A B v‖ - 4 * Real.log ‖v‖| ≤ C * weierstrass_height_1 A B

def weierstrass_height_bound_condition (C : ℝ) : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ (j m : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ),
    j ≤ m → (∀ b, v b ≠ 0) →
      Real.log |((weierstrass_integer_matrix A B j v).det : ℝ)| ≤ Real.log ((4 ^ j).factorial : ℝ) +
        ∑ b, (((4 : ℝ) ^ j - 1) / 4 ^ m * Real.log ‖(weierstrass_coordinate_map A B)^[m] (v b)‖ +
          3 * j * C * weierstrass_height_1 A B)

def weierstrass_prime_bound_condition (C : ℝ) : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ j : ℕ, 1 ≤ j →
    ∀ P : (Fin j → Fin 4) → weierstrass_model A B, (∀ b, P b ≠ 0) →
      Function.Injective (fun b ↦ (P b).xRep) →
      ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ weierstrass_invariant A B ∧
          ∀ b (i : ℕ), ¬ affine_point_prime_condition p ((2 ^ i) • P b)) →
        ((4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2) * ∑ p ∈ T, Real.log p ≤
          ((4 ^ j : ℝ) - 1) * ∑ b, binary_map_height (P b) + C * 4 ^ j * j * weierstrass_height_1 A B

def weierstrass_log_prime_sum_lower_bound (C : ℝ) : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → szpiro_pair_condition A B →
    weierstrass_height_1 A B / 20 - C ≤ ∑ p ∈ exceptional_indices_2 A B, Real.log p

def curve_prime_height_condition (c J₀ : ℝ) : Prop :=
  0 < c ∧ ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → szpiro_pair_condition A B → J₀ ≤ weierstrass_height_1 A B →
    ∀ P : weierstrass_model A B, ¬ IsOfFinAddOrder P → c * weierstrass_height_1 A B ≤ binary_map_height P

def weierstrass_prime_bound_1 (H : ℕ) : ℕ := (weierstrass_height_cutoff (1 + weierstrass_bound * H) + 1) ^ 2

def weierstrass_prime_bound (g : ℕ → ℕ) : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ H : ℕ, weierstrass_height_1 A B ≤ H →
    ∀ P : weierstrass_model A B, ¬ IsOfFinAddOrder P → 1 / (g H : ℝ) ≤ binary_map_height P

def weierstrass_prime_threshold (N : ℕ) : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → szpiro_pair_condition A B →
    ∀ P : weierstrass_model A B, IsOfFinAddOrder P → addOrderOf P ≤ N

def weierstrass_prime_constant (C : ℝ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    ∃ A B : ℤ, weierstrass_invariant A B ≠ 0 ∧ szpiro_pair_condition A B ∧
      Real.log |(W.Δ : ℝ)| ≤ Real.log |(weierstrass_invariant A B : ℝ)| + C ∧
      ∃ e : (W.baseChange ℚ).toAffine.Point ≃+ weierstrass_model A B, ∃ a b : ℚ, a ≠ 0 ∧
        ∀ (x y : ℚ) (h : (W.baseChange ℚ).toAffine.Nonsingular x y), ∃ (y' : ℚ)
          (h' : (curve_of_invariants A B).toAffine.Nonsingular (a * x + b) y'),
          e (.some x y h) = .some (a * x + b) y' h'

def prime_torsion_condition : Prop := weierstrass_coordinate_log_norm_error_bound weierstrass_bound_3

def uniform_weierstrass_estimate_criterion : Prop :=
  weierstrass_polynomial_condition → weierstrass_polynomial_condition_11 → weierstrass_polynomial_condition_10 → weierstrass_coordinate_log_norm_error_bound weierstrass_bound_3 →
    uniform_weierstrass_estimate_1 weierstrass_bound

def prime_curve_bound_1 : Prop :=
  weierstrass_coordinate_log_norm_error_bound weierstrass_bound_3 → weierstrass_polynomial_condition_10 → weierstrass_height_bound_condition weierstrass_bound_3

def weierstrass_prime_bound_criterion : Prop :=
  weierstrass_polynomial_condition → weierstrass_polynomial_condition_11 → weierstrass_polynomial_condition_10 → weierstrass_height_bound_condition weierstrass_bound_3 →
    prime_log_condition → weierstrass_integer_matrix_det_ne_zero → weierstrass_polynomial_condition_14 → weierstrass_equation_condition_1 →
      weierstrass_prime_bound_condition elliptic_degree_bound_1

def weierstrass_prime_bound_of_uniform_error : Prop :=
  ∀ K : ℕ, szpiro_pair_power_inequality (1 / 50) K → weierstrass_log_prime_sum_lower_bound (weierstrass_degree_bound_2 K)

def weierstrass_prime_hypothesis : Prop :=
  ∀ K : ℕ, weierstrass_polynomial_condition_3 → weierstrass_prime_bound_condition elliptic_degree_bound_1 → weierstrass_relation_condition → weierstrass_height_condition →
    weierstrass_log_prime_sum_lower_bound (weierstrass_degree_bound_2 K) →
      curve_prime_height_condition (1 / (weierstrass_threshold : ℝ)) (weierstrass_count_bound_1 K)

def torsion_prime_reduction_condition : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ H : ℕ, ∀ s : Finset (weierstrass_model A B),
    (∀ P ∈ s, P.naiveHeight ≤ H) → s.card ≤ weierstrass_height_cutoff H

def weierstrass_prime_bound_reduction : Prop :=
  uniform_weierstrass_estimate_1 weierstrass_bound → weierstrass_polynomial_condition_3 → torsion_prime_reduction_condition →
    weierstrass_prime_bound weierstrass_prime_bound_1

def weierstrass_prime_uniformity : Prop :=
  ∀ K : ℕ, curve_prime_height_condition (1 / (weierstrass_threshold : ℝ)) (weierstrass_count_bound_1 K) →
    weierstrass_prime_bound weierstrass_prime_bound_1 → weierstrass_constant_condition (weierstrass_scale K)

def elliptic_prime_condition_1 : Prop :=
  ∀ K : ℕ, weierstrass_multivariate_condition_2 → uniform_weierstrass_estimate_1 weierstrass_bound → weierstrass_prime_bound_condition elliptic_degree_bound_1 →
    finite_prime_weierstrass_polynomial_condition → weierstrass_relation_condition → weierstrass_height_condition →
      weierstrass_log_prime_sum_lower_bound (weierstrass_degree_bound_2 K) → torsion_prime_reduction_condition →
        weierstrass_prime_threshold (elliptic_complexity_bound K)

def weierstrass_level_of_prime_threshold : Prop :=
  ∀ N : ℕ, weierstrass_multivariate_condition → szpiro_pair_scaling_spec → weierstrass_prime_threshold N →
    weierstrass_level_condition N

def weierstrass_level_transfer : Prop :=
  ∀ N : ℕ, weierstrass_polynomial_condition_11 → weierstrass_level_condition N →
    weierstrass_level_condition_1 (2 * ((N + 1) * (N + 1) * (2 * 4 ^ N)) + 1)

def weierstrass_reduction_condition_17 : Prop :=
  ∀ c D τ : ℕ, polynomial_bound_at_constant c → weierstrass_constant_condition (1 / (D : ℝ)) →
    uniform_weierstrass_estimate_1 weierstrass_bound → elliptic_curve_condition_1 → weierstrass_polynomial_condition_3 →
      weierstrass_level_condition_1 τ →
        effective_curve_bound (max (4 * (c + weierstrass_bound) * D + 1) (τ ^ 2))

def weierstrass_prime_condition_17 : Prop :=
  ∀ c : ℝ, weierstrass_constant_condition c → real_curve_bound (c / 6)

def weierstrass_local_condition_15 : Prop :=
  finite_place_order_hypothesis → weierstrass_variable_change_affine_x → weierstrass_prime_constant (12 * Real.log 36)

def weierstrass_prime_bound_8 : Prop :=
  ∀ c : ℝ, weierstrass_constant_condition c → weierstrass_prime_constant (12 * Real.log 36) → weierstrass_polynomial_condition_12 →
    rat_affine_log_height_difference_bound → curve_growth_condition (c / 78)

end Corollaries_1
