import P.EventuallyNormSubMulComparable_M51275
import P.ParametrizingPolynomialEvalZero_M49625
import P.ProdPairwiseDistSqEqProdDist_M24284

noncomputable section

open NumberField Module Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.weighted_order_bound
open DenseRationalPlaceSystem

open number_field_integrality_condition_10 in
theorem number_field_integrality_15 : number_field_integrality_condition_10 := by
  intro e he
  have hn : 0 < 2 * e := by omega
  obtain ⟨B, hB, hB'⟩ := quadratic_product_comparable_to_square hn
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 4 ^ (2 * (2 * e) + 1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (2 ^ (2 * e + 1)) ^ (2 * e + 1) := ⟨_, rfl⟩
  have harnack_imaginary_part : 1 ≤ a := ha ▸ one_le_pow₀ (by norm_num)
  have hb1 : 1 ≤ b := hb ▸ one_le_pow₀ (one_le_pow₀ one_le_two)
  have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le harnack_imaginary_part hb1
  have hle : B ≤ a * b * B := le_mul_of_one_le_left (by linarith) hab
  refine ⟨a * b * B, hB.trans hle, fun t ht => ?_⟩
  have exc_101 : 0 < t := by linarith
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast exc_101.ne'
  obtain ⟨z, hz⟩ := exists_lift_linear_factorization hn (t : ℂ)
  obtain ⟨h1, h2⟩ := hB' t (hle.trans ht) z hz
  have h3 := vandermonde_norm_sq_product hn (even_two_mul e) htc hz
  rw [Complex.norm_real, Real.norm_of_nonneg exc_101.le, ← ha, ← hb] at h3
  have hP : 0 ≤ ∏ i, ∏ j ∈ Finset.Ioi i, ‖complex_polynomial_value (z i) - complex_polynomial_value (z j)‖ ^ 2 := by positivity
  have hQ : 0 ≤ ∏ i, ‖((2 * e : ℕ) : ℂ) + 2 * z i - (2 * e : ℕ) * z i ^ 2‖ := by positivity
  have hei_109 : t ≤ a * b * B * ∏ i, ∏ j ∈ Finset.Ioi i, ‖complex_polynomial_value (z i) - complex_polynomial_value (z j)‖ ^ 2 := by
    generalize ∏ i, ∏ j ∈ Finset.Ioi i, ‖complex_polynomial_value (z i) - complex_polynomial_value (z j)‖ ^ 2 = P at *
    generalize ∏ i, ‖((2 * e : ℕ) : ℂ) + 2 * z i - (2 * e : ℕ) * z i ^ 2‖ = Q at *
    refine le_of_mul_le_mul_left ?_ exc_101
    calc t * t = t ^ 2 := (sq t).symm
      _ ≤ B * Q := h1
      _ ≤ B * (b * Q) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hQ hb1) (by linarith)
      _ = t * (a * B * P) := by rw [← h3]; ring
      _ ≤ t * (a * b * B * P) := by gcongr; exact le_mul_of_one_le_right (by linarith) hb1
  refine ⟨fun i => complex_polynomial_value (z i), factorization_of_transformed_roots htc hz fun i j hij => ?_, hei_109, ?_⟩
  · by_contra eva_108
    have h0 : ‖complex_polynomial_value (z i) - complex_polynomial_value (z j)‖ = 0 := norm_eq_zero.2 (sub_eq_zero.2 hij)
    rw [prod_pairwise_dist_sq_eq_prod_dist fun i => complex_polynomial_value (z i), Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm eva_108, Finset.mem_univ j⟩) h0)] at hei_109
    linarith
  · generalize ∏ i, ∏ j ∈ Finset.Ioi i, ‖complex_polynomial_value (z i) - complex_polynomial_value (z j)‖ ^ 2 = P at *
    generalize ∏ i, ‖((2 * e : ℕ) : ℂ) + 2 * z i - (2 * e : ℕ) * z i ^ 2‖ = Q at *
    refine le_of_mul_le_mul_left ?_ exc_101
    calc t * P ≤ t * a * P := by gcongr; exact le_mul_of_one_le_right exc_101.le harnack_imaginary_part
      _ = b * Q := h3
      _ ≤ b * (B * t ^ 2) := by gcongr
      _ ≤ a * (b * (B * t ^ 2)) := le_mul_of_one_le_left (by positivity) harnack_imaginary_part
      _ = t * (a * b * B * t) := by ring

end w_arith.PolynomialLinearAlgebra_1.weighted_order_bound
