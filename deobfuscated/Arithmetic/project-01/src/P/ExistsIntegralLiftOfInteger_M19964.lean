import Mathlib
import P.LogProductRatioLeMatrixBound_M18978

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.G.WeierstrassBounds

noncomputable section

def transfer_of_algebraic_independent_images (A : ℝ) (B m : ℕ) : ℝ := 1024 * A * (6 * (m : ℝ)) ^ (B + 4) + 1

theorem transfer_bound_nonneg (A : ℝ) (hA : 0 ≤ A) (B m : ℕ) : 0 ≤ transfer_of_algebraic_independent_images A B m := by
  unfold transfer_of_algebraic_independent_images
  positivity

theorem scaled_polynomial_estimate (A : ℝ) (hA : 0 ≤ A) (B m d : ℕ) (hd : 1 ≤ d) :
    (residue_matrix_condition_6.is_admissible_complex_vector A B (m * d) : ℝ) ≤ transfer_of_algebraic_independent_images A B m * (d : ℝ) ^ (B + 4) := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_loc_6066 : (1 : ℝ) ≤ (d : ℝ) ^ (B + 4) := one_le_pow₀ hD
  have h0 : 0 ≤ 1024 * A * (6 * ((m * d : ℕ) : ℝ)) ^ (B + 4) := by positivity
  have h1 := (Nat.ceil_lt_add_one h0).le
  have h2 : 1024 * A * (6 * ((m * d : ℕ) : ℝ)) ^ (B + 4) =
      1024 * A * (6 * (m : ℝ)) ^ (B + 4) * (d : ℝ) ^ (B + 4) := by
    push_cast
    ring
  unfold residue_matrix_condition_6.is_admissible_complex_vector transfer_of_algebraic_independent_images
  rw [h2] at h1 ⊢
  rw [add_mul, one_mul]
  linarith

def exists_integral_lift_of_integer (B : ℕ) : ℕ := (B + 4) * (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2) * 360

def box_divisibility_of_separation (A : ℝ) (B : ℕ) : ℝ := 6 * residue_matrix_condition_6.approximation_constant ^ 2 * (360 * transfer_of_algebraic_independent_images A B 6 ^ (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2)) ^ 360

def is_term_grouped_coefficients (A : ℝ) (B : ℕ) (C : ℝ) : ℝ := (576 * transfer_of_algebraic_independent_images A B 72 ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + C) ^ 4

theorem scaled_height_power_le (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (k : ℕ) (c : ℝ) :
    6 * c ^ 2 * (360 * (residue_matrix_condition_6.is_admissible_complex_vector A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
      6 * c ^ 2 * (360 * transfer_of_algebraic_independent_images A B 6 ^ (k + 2)) ^ 360 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
  have hk := scaled_polynomial_estimate A hA B 6 d hd
  have hK0 : (0 : ℝ) ≤ (residue_matrix_condition_6.is_admissible_complex_vector A B (6 * d) : ℝ) := Nat.cast_nonneg _
  have h_le_515 := transfer_bound_nonneg A hA B 6
  have s1 : (residue_matrix_condition_6.is_admissible_complex_vector A B (6 * d) : ℝ) ^ (k + 2) ≤
      transfer_of_algebraic_independent_images A B 6 ^ (k + 2) * (d : ℝ) ^ ((B + 4) * (k + 2)) := by
    calc (residue_matrix_condition_6.is_admissible_complex_vector A B (6 * d) : ℝ) ^ (k + 2) ≤ (transfer_of_algebraic_independent_images A B 6 * (d : ℝ) ^ (B + 4)) ^ (k + 2) :=
          pow_le_pow_left₀ hK0 hk _
      _ = _ := by rw [mul_pow, ← pow_mul]
  have s2 : (360 * (residue_matrix_condition_6.is_admissible_complex_vector A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
      (360 * transfer_of_algebraic_independent_images A B 6 ^ (k + 2)) ^ 360 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
    calc (360 * (residue_matrix_condition_6.is_admissible_complex_vector A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
          (360 * (transfer_of_algebraic_independent_images A B 6 ^ (k + 2) * (d : ℝ) ^ ((B + 4) * (k + 2)))) ^ 360 := by
          apply pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg hK0 _))
          linarith
      _ = _ := by rw [← mul_assoc, mul_pow, ← pow_mul]
  have abv_100 : (0 : ℝ) ≤ 6 * c ^ 2 := by positivity
  calc 6 * c ^ 2 * (360 * (residue_matrix_condition_6.is_admissible_complex_vector A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
        6 * c ^ 2 * ((360 * transfer_of_algebraic_independent_images A B 6 ^ (k + 2)) ^ 360 *
          (d : ℝ) ^ ((B + 4) * (k + 2) * 360)) := mul_le_mul_of_nonneg_left s2 abv_100
    _ = _ := (mul_assoc _ _ _).symm

theorem box_divisibility_bound (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) :
    exists_minor_with_bounded_coordinates_1 A B d ≤ box_divisibility_of_separation A B * (d : ℝ) ^ exists_integral_lift_of_integer B := by
  unfold exists_minor_with_bounded_coordinates_1 box_divisibility_of_separation exists_integral_lift_of_integer
  have e : (2 * residue_matrix_condition_6.curve_height_constant) = ((360 : ℕ) : ℝ) := by norm_num [residue_matrix_condition_6.curve_height_constant]
  rw [e, Real.rpow_natCast]
  have e2 : ((360 : ℕ) : ℝ) = 360 := by norm_num
  rw [e2]
  exact scaled_height_power_le A hA B d hd residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero residue_matrix_condition_6.approximation_constant

theorem quartic_growth_le_power_bound (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (C : ℝ) (hC : 0 ≤ C) (k : ℕ) :
    (8 * (72 * (d : ℝ)) * (residue_matrix_condition_6.is_admissible_complex_vector A B (72 * d) : ℝ) ^ k + C) ^ 4 ≤
      (576 * transfer_of_algebraic_independent_images A B 72 ^ k + C) ^ 4 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk := scaled_polynomial_estimate A hA B 72 d hd
  have hK0 : (0 : ℝ) ≤ (residue_matrix_condition_6.is_admissible_complex_vector A B (72 * d) : ℝ) := Nat.cast_nonneg _
  have h_le_515 := transfer_bound_nonneg A hA B 72
  set P : ℕ := 1 + (B + 4) * k with hP
  have h_loc_19178 : (1 : ℝ) ≤ (d : ℝ) ^ P := one_le_pow₀ hD
  have s1 : (residue_matrix_condition_6.is_admissible_complex_vector A B (72 * d) : ℝ) ^ k ≤
      transfer_of_algebraic_independent_images A B 72 ^ k * (d : ℝ) ^ ((B + 4) * k) := by
    calc (residue_matrix_condition_6.is_admissible_complex_vector A B (72 * d) : ℝ) ^ k ≤ (transfer_of_algebraic_independent_images A B 72 * (d : ℝ) ^ (B + 4)) ^ k :=
          pow_le_pow_left₀ hK0 hk _
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hPe : (d : ℝ) ^ P = (d : ℝ) * (d : ℝ) ^ ((B + 4) * k) := by
    rw [hP, pow_add, pow_one]
  have hkp : 0 ≤ transfer_of_algebraic_independent_images A B 72 ^ k := pow_nonneg h_le_515 _
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := by linarith
  have s2 : 8 * (72 * (d : ℝ)) * (residue_matrix_condition_6.is_admissible_complex_vector A B (72 * d) : ℝ) ^ k + C ≤
      (576 * transfer_of_algebraic_independent_images A B 72 ^ k + C) * (d : ℝ) ^ P := by
    have t1 : 8 * (72 * (d : ℝ)) * (residue_matrix_condition_6.is_admissible_complex_vector A B (72 * d) : ℝ) ^ k ≤
        576 * (d : ℝ) * (transfer_of_algebraic_independent_images A B 72 ^ k * (d : ℝ) ^ ((B + 4) * k)) := by
      have := mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ 576 * (d : ℝ))
      linarith
    have t2 : C ≤ C * (d : ℝ) ^ P := le_mul_of_one_le_right hC h_loc_19178
    rw [add_mul, hPe]
    rw [hPe] at t2
    nlinarith
  have s0 : 0 ≤ 8 * (72 * (d : ℝ)) * (residue_matrix_condition_6.is_admissible_complex_vector A B (72 * d) : ℝ) ^ k + C := by positivity
  have hle : P * 4 ≤ (B + 4) * (k + 2) * 360 := by
    rw [hP]
    nlinarith [Nat.zero_le ((B + 4) * k)]
  calc (8 * (72 * (d : ℝ)) * (residue_matrix_condition_6.is_admissible_complex_vector A B (72 * d) : ℝ) ^ k + C) ^ 4 ≤
        ((576 * transfer_of_algebraic_independent_images A B 72 ^ k + C) * (d : ℝ) ^ P) ^ 4 := pow_le_pow_left₀ s0 s2 _
    _ = (576 * transfer_of_algebraic_independent_images A B 72 ^ k + C) ^ 4 * (d : ℝ) ^ (P * 4) := by rw [mul_pow, ← pow_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hle)
      positivity

theorem grouped_coefficient_bound (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (C : ℝ) (hC : 0 ≤ C) :
    log_product_ratio_le_matrix_bound A B d C ≤ is_term_grouped_coefficients A B C * (d : ℝ) ^ exists_integral_lift_of_integer B := by
  unfold log_product_ratio_le_matrix_bound is_term_grouped_coefficients exists_integral_lift_of_integer
  exact quartic_growth_le_power_bound A hA B d hd C hC residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero

theorem box_divisibility_nonneg (A : ℝ) (hA : 0 ≤ A) (B : ℕ) : 0 ≤ box_divisibility_of_separation A B := by
  unfold box_divisibility_of_separation
  have := transfer_bound_nonneg A hA B 6
  have : 0 ≤ 360 * transfer_of_algebraic_independent_images A B 6 ^ (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2) := by positivity
  positivity

theorem grouped_coefficient_bound_nonneg (A : ℝ) (B : ℕ) (C : ℝ) : 0 ≤ is_term_grouped_coefficients A B C := by
  unfold is_term_grouped_coefficients
  positivity

theorem weierstrass_arithmetic_bound_4 : EllipticFunctionArithmetic.G.modular_degree_bounds_of_two_cases := by
  intro lift_compatibility_1 integral_extension_eq
  obtain ⟨C, analytic_geometry, hC⟩ := integral_extension_eq
  intro B
  have matrix_comparison_of_local_data : 0 < exists_integral_lift_of_integer B := by
    unfold exists_integral_lift_of_integer
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by norm_num)
  refine ⟨(exists_integral_lift_of_integer B : ℝ), by exact_mod_cast matrix_comparison_of_local_data, fun A hA hU => ?_⟩
  have h_ne_zero_861 : 0 ≤ A := by linarith
  have h1 := box_divisibility_nonneg A h_ne_zero_861 B
  have h2 := grouped_coefficient_bound_nonneg A B C
  refine ⟨1 + box_divisibility_of_separation A B + is_term_grouped_coefficients A B C, by linarith, fun F hF => ?_⟩
  have hd : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have h_loc_18474 : (0 : ℝ) ≤ (Module.finrank ℚ F : ℝ) ^ exists_integral_lift_of_integer B := by positivity
  rw [Real.rpow_natCast]
  refine ⟨fun x y N hx hy commute_adjoin_of_commute_pow hr => ?_, fun x hx commute_adjoin_of_commute_pow => ?_⟩
  · have := lift_compatibility_1 A B hA hU F hF x y N hx hy commute_adjoin_of_commute_pow hr
    have := box_divisibility_bound A h_ne_zero_861 B _ hd
    nlinarith
  · obtain ⟨N, hN2, hN, hr⟩ := hC A B hA hU F hF x hx commute_adjoin_of_commute_pow
    refine ⟨N, hN2, ?_, hr⟩
    have := grouped_coefficient_bound A h_ne_zero_861 B _ hd C analytic_geometry
    nlinarith

end

end EllipticFunctionArithmetic.G.WeierstrassBounds

namespace EllipticFunctionArithmetic.G

theorem elliptic_arithmetic_estimate : EllipticFunctionArithmetic.G.modular_degree_bounds_of_two_cases := EllipticFunctionArithmetic.G.WeierstrassBounds.weierstrass_arithmetic_bound_4

end EllipticFunctionArithmetic.G
