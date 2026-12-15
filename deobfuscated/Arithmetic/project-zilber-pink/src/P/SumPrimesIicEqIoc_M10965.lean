module
public import P.LocalExponentSumSubCorrection_M52190
public import P.PrimeSumScaleBound_M17167
public import P.LogFourLtTwo_M28970
public import P.PrimeScaleNonneg_M64688

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

namespace com_125

open Real Filter

theorem sum_primes_iic_eq_ioc (n : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Finset.Iic n with p.Prime, f p = ∑ p ∈ Finset.Ioc 0 n with p.Prime, f p := by
  congr 1

theorem prime_scale_difference_le {x x' Z : ℝ} {m : ℕ} (hx : 1 ≤ x) (eval2_smul_of_is_homogeneous : √x ≤ m) (hms : (m : ℝ) < √x + 1)
    (int_109 : 1 ≤ Z) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, log p *
        (prime_scale_1 (x / p) / x - prime_scale_1 (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, log p *
        (prime_scale_1 ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
          prime_scale_1 (x' / p) / x') + 24 * (2 * log Z + 2) / √x := by
  have hs1 : 1 ≤ √x := one_le_sqrt.mpr hx
  have hxx : √x * √x = x := mul_self_sqrt (by linarith)
  have hx0 : 0 < x := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlo : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have h3 : x * (3 / √x) = 3 * √x := by
    rw [show x * (3 / √x) = 3 * (x / √x) by ring, div_sqrt]
  have hhi : (m : ℝ) ^ 2 ≤ x * (1 + 3 / √x) := by
    rw [mul_add, mul_one, h3]
    nlinarith [mul_lt_mul'' hms hms hm0 hm0]
  have homogeneous_component_mem_move := prime_sum_log_lipschitz_bound (κ := prime_scale_1)
    (fun y₀ y₁ h₀ h₁ => normalized_prime_scale_log_lipschitz h₀ h₁) hx0 hlo hhi int_109
  rw [sum_primes_iic_eq_ioc, sum_primes_iic_eq_ioc, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) homogeneous_component_mem_move
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (log_natCast_nonneg p)
  rw [abs_sub_comm]
  exact le_trans (le_of_eq (by ring)) (le_abs_self _)

theorem prime_measure_of_galois : galois_field_estimate := by
  unfold galois_field_estimate prime_measure_tolerance
  intro hW hH h_le_1259 hC hR δ hδ
  obtain ⟨c, c', block_matrix_complexity_bound, cH, hc, C, h_le_13⟩ := prime_sum_scale_bound hW hH h_le_1259 hC hR
  obtain ⟨D, m₀, hP⟩ := length_le_log c c' block_matrix_complexity_bound cH hc
  have hb : 0 < 1 / 2 - δ := by linarith
  have exh_100 := (isLittleO_log_rpow_rpow_atTop ((2 * c + 4 : ℕ) : ℝ) hb).bound one_pos
  refine ⟨(|C| + 96) * |D| ^ (2 * c + 4), ?_⟩
  filter_upwards [exh_100, eventually_ge_atTop (max 4 ((m₀ : ℝ) ^ 2))] with x hxl hx
  have h_le_4468 : 4 ≤ x := le_trans (le_max_left _ _) hx
  have h_loc_18813 : (m₀ : ℝ) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hs0 : 0 ≤ √x := sqrt_nonneg x
  have det_eq_weight_two_minor : 2 ≤ √x := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt h_le_4468
  have hxx : √x * √x = x := mul_self_sqrt hx0.le
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈√x⌉₊ := ⟨_, rfl⟩
  have eval2_smul_of_is_homogeneous : √x ≤ m := hm ▸ Nat.le_ceil _
  have hms : (m : ℝ) < √x + 1 := hm ▸ Nat.ceil_lt_add_one hs0
  have hm0 : (0 : ℝ) < m := by linarith
  have h_le_8669 : (m : ℝ) ≤ x := by nlinarith
  have h_le_5121 : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have h_le_1495 : m₀ ≤ m := by
    have h : (m₀ : ℝ) ≤ √x := by
      rw [← sqrt_sq (Nat.cast_nonneg m₀)]
      exact sqrt_le_sqrt h_loc_18813
    exact_mod_cast h.trans eval2_smul_of_is_homogeneous
  obtain ⟨P, h_arg_4644⟩ := hP m h_le_1495
  have h_le_8677 : 2 ≤ Real.exp (P.L * P.g.η) := P.two_le_exp_mul_eta
  have h_lt_741 : 0 < Real.exp (P.L * P.g.η) := exp_pos _
  have map_zeta_ratio : 1 ≤ (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2 := by
    have : 1 ≤ Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 := by nlinarith
    nlinarith
  refine ⟨Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2, ?_, (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2, le_rfl, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 h_le_8677) (sq_nonneg (m : ℝ))]
  have homogeneous_component_mem_move := prime_scale_difference_le (x' := Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) (by linarith) eval2_smul_of_is_homogeneous hms map_zeta_ratio
  have hat := h_le_13 m P
  have h_loc_3471 : (P.L : ℝ) * P.g.η ≤ log (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 / x) := by
    have h : Real.exp (P.L * P.g.η) ≤ Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 / x := by
      rw [le_div_iff₀ hx0]
      exact mul_le_mul_of_nonneg_left h_le_5121 h_lt_741.le
    calc (P.L : ℝ) * P.g.η = log (Real.exp (P.L * P.g.η)) := (log_exp _).symm
      _ ≤ _ := log_le_log h_lt_741 h
  have h_le_7047 : 2 ≤ P.ℓ := P.two_le_level
  have h_le_2774 : 0 ≤ P.ℓ ^ (2 * c + 4) := pow_nonneg (by linarith) _
  have h_le_2478 : P.ℓ ≤ P.ℓ ^ (2 * c + 4) := le_self_pow₀ (by linarith) (by omega)
  have hlm : 0 ≤ log (m : ℝ) := log_nonneg (by linarith)
  have h_loc_16959 : P.ℓ ≤ |D| * log x :=
    h_arg_4644.trans ((mul_le_mul_of_nonneg_right (le_abs_self D) hlm).trans
      (mul_le_mul_of_nonneg_left (log_le_log hm0 h_le_8669) (abs_nonneg D)))
  have hL : log x ^ (2 * c + 4) ≤ x ^ (1 / 2 - δ) := by
    have h_le_2154 : 0 ≤ log x := log_nonneg (by linarith)
    rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (pow_nonneg h_le_2154 _), abs_of_nonneg (rpow_nonneg hx0.le _)] at hxl
    exact hxl
  have ten_101 : P.ℓ ^ (2 * c + 4) ≤ |D| ^ (2 * c + 4) * x ^ (1 / 2 - δ) := by
    calc P.ℓ ^ (2 * c + 4) ≤ (|D| * log x) ^ (2 * c + 4) := pow_le_pow_left₀ (by linarith) h_loc_16959 _
      _ = |D| ^ (2 * c + 4) * log x ^ (2 * c + 4) := mul_pow _ _ _
      _ ≤ |D| ^ (2 * c + 4) * x ^ (1 / 2 - δ) := mul_le_mul_of_nonneg_left hL (by positivity)
  have hZT : log ((Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2) ≤ P.ℓ :=
    (log_le_log (by linarith) P.generated_space_le_of_mem).trans P.log_scale_le_2
  have h_ne_zero_1215 : 0 < √x := by linarith
  have number_field_polynomial_4 : C * P.ℓ ^ (2 * c + 4) / m ≤ |C| * P.ℓ ^ (2 * c + 4) / √x :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) h_le_2774) hm0.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg C) h_le_2774) h_ne_zero_1215 eval2_smul_of_is_homogeneous)
  have double_block_equiv_1 : 24 * (2 * log ((Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
      96 * P.ℓ ^ (2 * c + 4) / √x :=
    div_le_div_of_nonneg_right (by linarith) hs0
  have hE : C * P.ℓ ^ (2 * c + 4) / m +
      24 * (2 * log ((Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
      (|C| + 96) * |D| ^ (2 * c + 4) * x ^ (-δ) := by
    calc _ ≤ |C| * P.ℓ ^ (2 * c + 4) / √x + 96 * P.ℓ ^ (2 * c + 4) / √x := add_le_add number_field_polynomial_4 double_block_equiv_1
      _ = (|C| + 96) * P.ℓ ^ (2 * c + 4) / √x := by ring
      _ ≤ (|C| + 96) * (|D| ^ (2 * c + 4) * x ^ (1 / 2 - δ)) / √x := by
        gcongr
      _ = (|C| + 96) * |D| ^ (2 * c + 4) * x ^ (-δ) := by
        rw [sqrt_eq_rpow, mul_div_assoc, mul_div_assoc, ← rpow_sub hx0,
          show (1 : ℝ) / 2 - δ - 1 / 2 = -δ by ring]
        ring
  linarith

end com_125
