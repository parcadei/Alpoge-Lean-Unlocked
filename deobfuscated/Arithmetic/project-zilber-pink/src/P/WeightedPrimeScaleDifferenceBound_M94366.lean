module
public import P.SumPrimesIicEqIoc_M10965

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Real
noncomputable section
namespace com_125.Field.Quantitative_1

theorem weighted_prime_scale_difference_bound_1 {x x' Z : ℝ} {m : ℕ} {sh : ℕ → ℝ} (h_loc_20222 : ∀ p, 0 ≤ sh p ∧ sh p ≤ 1) (hx : 1 ≤ x)
    (eval2_smul_of_is_homogeneous : √x ≤ m) (hms : (m : ℝ) < √x + 1) (int_109 : 1 ≤ Z) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh p * log p *
        (prime_scale_1 (x / p) / x - prime_scale_1 (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh p * log p *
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
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  obtain ⟨h_ne_zero_710, h_loc_10928⟩ := h_loc_20222 p
  set A := prime_scale_1 (x / p) / x
  set B := prime_scale_1 ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2
  set C := prime_scale_1 (x' / p) / x'
  have hT : 0 ≤ log (p : ℝ) * |B - A| := mul_nonneg hl (abs_nonneg _)
  have hy : log (p : ℝ) * (A - B) ≤ log (p : ℝ) * |B - A| := by
    refine mul_le_mul_of_nonneg_left ?_ hl
    rw [abs_sub_comm]
    exact le_abs_self _
  calc sh p * log (p : ℝ) * (A - C) - sh p * log (p : ℝ) * (B - C)
      = sh p * (log (p : ℝ) * (A - B)) := by ring
    _ ≤ sh p * (log (p : ℝ) * |B - A|) := mul_le_mul_of_nonneg_left hy h_ne_zero_710
    _ ≤ 1 * (log (p : ℝ) * |B - A|) := mul_le_mul_of_nonneg_right h_loc_10928 hT
    _ = log (p : ℝ) * |B - A| := one_mul _

end com_125.Field.Quantitative_1
