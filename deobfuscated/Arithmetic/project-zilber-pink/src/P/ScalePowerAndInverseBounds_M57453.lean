module
public import P.ExistsRightInverseMinorBound_M08549
import P.ScaleIndexLe_M03445

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped BigOperators
noncomputable section
namespace com_125.Field.Quantitative_1.GaloisFamily
open com_125

theorem scale_power_and_inverse_bounds {T β Λ : ℝ} {a cH aH c : ℕ} (h_loc_22210 : 100 ≤ T) (h_loc_22088 : T ^ c ≤ β) (hΛ : (β * T) ^ c ≤ Λ)
    (h_mem_2390 : aH = a * cH) (ha : 1 ≤ a) (hc : 20 * (aH + 2 * a) ≤ c) (hlo_110 : 4 * (a + 1) ≤ c) :
    T ≤ (β * T ^ a) ^ (cH + 1) ∧ (T ^ a)⁻¹ ≤ 1 / T ∧ β⁻¹ ≤ ((T ^ a)⁻¹ / T) ^ 4 ∧
      ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ^ 20 ≤ Λ ∧ (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
  have pol_110 : 1 ≤ T := by linarith
  have adj_101 : 0 < T := by linarith
  have h_le_1699 : 1 ≤ β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_mem_2083 : 1 ≤ β * T := by nlinarith
  have h_loc_7910 : ∀ m, m ≤ c → T ^ m ≤ β := fun m hm => (pow_le_pow_right₀ pol_110 hm).trans h_loc_22088
  have h_le_4924 : T ≤ T ^ a := le_self_pow₀ pol_110 (by omega)
  have h_le_131 : β * T ^ a ≤ (β * T) ^ a := GaloisFamily.mul_pow_le_pow_of_lt h_le_1699 adj_101.le (by omega)
  have h_le_829 : 1 ≤ β * T ^ a := one_le_mul_of_one_le_of_one_le h_le_1699 (pol_110.trans h_le_4924)
  have h_loc_137 : (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
    calc (β * T ^ a) ^ (cH + 1) ≤ ((β * T) ^ a) ^ (cH + 1) := by gcongr
      _ = (β * T) ^ (aH + a) := by rw [← pow_mul, h_mem_2390]; ring_nf
  have h_le_5425 : (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + 2 * a) := by
    have h2 : T ^ a ≤ (β * T) ^ a := by
      gcongr; exact le_mul_of_one_le_left adj_101.le h_le_1699
    calc (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + a) * (β * T) ^ a := by gcongr
      _ = (β * T) ^ (aH + 2 * a) := by rw [← pow_add]; ring_nf
  refine ⟨(h_le_4924.trans (le_mul_of_one_le_left (by positivity) h_le_1699)).trans (le_self_pow₀ h_le_829 (by omega)),
    by rw [one_div]; exact inv_anti₀ adj_101 h_le_4924, ?_, ?_, h_loc_137⟩
  · have h : ((T ^ a)⁻¹ / T) ^ 4 = (T ^ (4 * (a + 1)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) (h_loc_7910 _ hlo_110)
  · rw [div_inv_eq_mul]
    calc ((β * T ^ a) ^ (cH + 1) * T ^ a) ^ 20 ≤ ((β * T) ^ (aH + 2 * a)) ^ 20 := by gcongr
      _ = (β * T) ^ (20 * (aH + 2 * a)) := by rw [← pow_mul]; ring_nf
      _ ≤ (β * T) ^ c := pow_le_pow_right₀ h_mem_2083 hc
      _ ≤ Λ := hΛ

theorem small_error_power_estimate {T β Λ G e : ℝ} {has_scaled_derivative_denominators exists_continuous_polynomial_divided_difference c : ℕ} (h_loc_22210 : 100 ≤ T) (h_loc_22088 : T ^ c ≤ β)
    (hΛ : (β * T) ^ c ≤ Λ) (hG : T ≤ G) (he0 : 0 < e) (h_arg_13836 : (G / e) ^ 20 ≤ Λ) (hee : e ≤ (T ^ (20 * has_scaled_derivative_denominators))⁻¹)
    (h_diff_20 : 20 ≤ exists_continuous_polynomial_divided_difference) (hc : 20 * (exists_continuous_polynomial_divided_difference + 20 * has_scaled_derivative_denominators) ≤ c) (hlo_110 : 4 * (20 * has_scaled_derivative_denominators + 20) ≤ c) (h_loc_4856 : 1 ≤ has_scaled_derivative_denominators) :
    T ^ 20 ≤ max G ((β * T) ^ exists_continuous_polynomial_divided_difference) ∧ (T ^ (20 * has_scaled_derivative_denominators))⁻¹ ≤ 1 / T ^ 20 ∧
      β⁻¹ ≤ ((T ^ (20 * has_scaled_derivative_denominators))⁻¹ / T ^ 20) ^ 4 ∧ (max G ((β * T) ^ exists_continuous_polynomial_divided_difference) / (T ^ (20 * has_scaled_derivative_denominators))⁻¹) ^ 20 ≤ Λ := by
  have pol_110 : 1 ≤ T := by linarith
  have adj_101 : 0 < T := by linarith
  have h_le_1699 : 1 ≤ β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_mem_2083 : 1 ≤ β * T := by nlinarith
  have h_lt_592 : 0 < T ^ 20 := by positivity
  have h_lt_1099 : T ^ 20 ≤ T ^ (20 * has_scaled_derivative_denominators) := pow_le_pow_right₀ pol_110 (by omega)
  refine ⟨?_, by rw [one_div]; exact inv_anti₀ h_lt_592 h_lt_1099, ?_, ?_⟩
  · refine le_max_of_le_right ?_
    calc T ^ 20 ≤ (β * T) ^ 20 := by gcongr; exact le_mul_of_one_le_left adj_101.le h_le_1699
      _ ≤ (β * T) ^ exists_continuous_polynomial_divided_difference := pow_le_pow_right₀ h_mem_2083 h_diff_20
  · have h : ((T ^ (20 * has_scaled_derivative_denominators))⁻¹ / T ^ 20) ^ 4 = (T ^ (4 * (20 * has_scaled_derivative_denominators + 20)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_add, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ pol_110 hlo_110).trans h_loc_22088)
  · rcases le_total G ((β * T) ^ exists_continuous_polynomial_divided_difference) with h | h
    · rw [max_eq_right h, div_inv_eq_mul]
      have h2 : T ^ (20 * has_scaled_derivative_denominators) ≤ (β * T) ^ (20 * has_scaled_derivative_denominators) := by
        gcongr; exact le_mul_of_one_le_left adj_101.le h_le_1699
      calc ((β * T) ^ exists_continuous_polynomial_divided_difference * T ^ (20 * has_scaled_derivative_denominators)) ^ 20 ≤ ((β * T) ^ exists_continuous_polynomial_divided_difference * (β * T) ^ (20 * has_scaled_derivative_denominators)) ^ 20 := by gcongr
        _ = (β * T) ^ (20 * (exists_continuous_polynomial_divided_difference + 20 * has_scaled_derivative_denominators)) := by rw [← pow_add, ← pow_mul]; ring_nf
        _ ≤ (β * T) ^ c := pow_le_pow_right₀ h_mem_2083 hc
        _ ≤ Λ := hΛ
    · rw [max_eq_left h]
      refine le_trans ?_ h_arg_13836
      have hne_106 : 0 ≤ G := by linarith
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hne_106 he0 hee) 20

end com_125.Field.Quantitative_1.GaloisFamily
