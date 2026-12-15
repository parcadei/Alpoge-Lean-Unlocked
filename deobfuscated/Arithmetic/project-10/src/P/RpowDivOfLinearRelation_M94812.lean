module

public import P.NumberFieldExtensionProperty_M49231

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Real

private theorem rpow_div_of_linear_relation {q : ℝ} (hq : 0 < q) {k m n : ℕ}
    (h : n + 5 * k = 6 * m) : (q ^ k) ^ ((5 : ℝ) / 6) / q ^ m = (q ^ (-(1 : ℝ) / 6)) ^ n := by
  have hy : (q ^ ((1 : ℝ) / 6)) ^ 6 = q := by
    rw [← rpow_natCast, ← rpow_mul hq.le]; norm_num
  have ten_101 : (q ^ k) ^ ((5 : ℝ) / 6) = (q ^ ((1 : ℝ) / 6)) ^ (5 * k) := by
    rw [← rpow_natCast q k, ← rpow_mul hq.le, ← rpow_natCast _ (5 * k), ← rpow_mul hq.le]
    congr 1
    push_cast
    ring
  have hy0 : 0 < q ^ ((1 : ℝ) / 6) := rpow_pos_of_pos hq _
  rw [ten_101, neg_div, rpow_neg hq.le, inv_pow]
  nth_rw 2 [← hy]
  rw [← pow_mul, show 6 * m = 5 * k + n by omega, pow_add]
  field_simp

private theorem local_weight_expansion {p : ℕ} (hp : (0 : ℝ) < p) {x : ℝ}
    (hx : x = (p : ℝ) ^ (-(1 : ℝ) / 6)) (k : ℕ) :
    prime_weight_at_index p k * ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) =
      if k = 0 then 0 else
        (1 - x ^ 6) ^ 2 * x ^ (k + 6) + (if 5 ≤ k then (1 - x ^ 6) ^ 2 * x ^ (k + 6) else 0) +
        (if k = 1 ∨ k = 2 then (1 - x ^ 6) * x ^ (k + 12)
          else if k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 then (1 - x ^ 6) * x ^ (k + 6) else 0) := by
  have abv_100 : 1 / (p : ℝ) = x ^ 6 := by
    rw [hx, ← rpow_natCast, ← rpow_mul hp.le]; norm_num [rpow_neg_one]
  have e1 : ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) / (p : ℝ) ^ (k + 1) = x ^ (k + 6) := by
    rw [hx]; exact rpow_div_of_linear_relation hp (by omega)
  have e2 : ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) / (p : ℝ) ^ (k + 2) = x ^ (k + 12) := by
    rw [hx]; exact rpow_div_of_linear_relation hp (by omega)
  unfold prime_weight_at_index
  rw [abv_100]
  split_ifs <;> simp only [add_mul, zero_mul, div_mul_eq_mul_div, mul_div_assoc, e1, e2]

private theorem local_weight_bounds {p : ℕ} (hp : (1 : ℝ) ≤ p) (k : ℕ) :
    0 ≤ prime_weight_at_index p k ∧ prime_weight_at_index p k ≤ 3 / (p : ℝ) ^ (k + 1) := by
  have hinv : 0 ≤ 1 / (p : ℝ) := by positivity
  have hu0 : 0 ≤ 1 - 1 / (p : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hp
  have hu1 : 1 - 1 / (p : ℝ) ≤ 1 := by linarith
  have hP : 0 < (p : ℝ) ^ (k + 1) := by positivity
  have hsq : (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ (k + 1) ≤ 1 / (p : ℝ) ^ (k + 1) := by
    gcongr; exact pow_le_one₀ hu0 hu1
  have coefficient_linear_map_3 : (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 1) ≤ 1 / (p : ℝ) ^ (k + 1) := by gcongr
  have h_loc_16926 : (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 2) ≤ 1 / (p : ℝ) ^ (k + 1) :=
    calc (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 2) ≤ 1 / (p : ℝ) ^ (k + 2) := by gcongr
      _ ≤ 1 / (p : ℝ) ^ (k + 1) := by gcongr; omega
  have n1 : 0 ≤ (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ (k + 1) := by positivity
  have power_growth_estimate_of_le_pow : 0 ≤ (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 1) := div_nonneg hu0 hP.le
  have polynomial_bound_by_sixth_power : 0 ≤ (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 2) := div_nonneg hu0 (by positivity)
  have eight_mul_sq_le_add_three_cube : 0 ≤ 3 / (p : ℝ) ^ (k + 1) := by positivity
  have h3 : 3 / (p : ℝ) ^ (k + 1) = 1 / (p : ℝ) ^ (k + 1) * 3 := by ring
  unfold prime_weight_at_index
  split_ifs <;> constructor <;> linarith

theorem algebraic_finiteness_criterion : number_field_extension_property_3 := by
  intro p five_le_prime_1
  have h_lt_426 : (5 : ℝ) ≤ p := by exact_mod_cast five_le_prime_1
  have hp : (0 : ℝ) < p := by linarith
  set x := (p : ℝ) ^ (-(1 : ℝ) / 6) with hx
  have hx0 : 0 < x := rpow_pos_of_pos hp _
  have h_le_2389 : x ^ 6 = 1 / (p : ℝ) := by
    rw [hx, ← rpow_natCast, ← rpow_mul hp.le]; norm_num [rpow_neg_one]
  have h_le_5118 : x ^ 6 ≤ 1 / 5 := by
    rw [h_le_2389]; exact one_div_le_one_div_of_le (by norm_num) h_lt_426
  have hx1 : x < 1 := by
    by_contra h
    have := one_le_pow₀ (n := 6) (not_lt.mp h)
    linarith
  have h_loc_5629 := local_weight_expansion hp hx
  refine ⟨local_weight_bounds (by linarith), ?_, ?_⟩
  · have htail : HasSum (fun k ↦ prime_weight_at_index p (k + 9) * ((p : ℝ) ^ (k + 9)) ^ ((5 : ℝ) / 6))
        (2 * (1 - x ^ 6) ^ 2 * x ^ 15 * (1 - x)⁻¹) := by
      convert (hasSum_geometric_of_lt_one hx0.le hx1).mul_left (2 * (1 - x ^ 6) ^ 2 * x ^ 15)
        using 1
      funext k
      rw [h_loc_5629]
      simp only [show k + 9 ≠ 0 by omega, show 5 ≤ k + 9 by omega,
        show ¬(k + 9 = 1 ∨ k + 9 = 2) by omega,
        show ¬(k + 9 = 4 ∨ k + 9 = 6 ∨ k + 9 = 7 ∨ k + 9 = 8) by omega, ↓reduceIte]
      ring
    rw [← hasSum_nat_add_iff' 9]
    convert htail using 1
    have h_loc_3325 : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h_loc_5629]
    norm_num
    rw [prime_inverse_sixth_weight, ← hx, ← h_le_2389, prime_sum_weight,
      show ((p : ℝ) ^ 2)⁻¹ = (x ^ 6) ^ 2 by rw [h_le_2389, one_div, inv_pow]]
    field_simp
    ring
  · have h_loc_6051 : x ^ 5 + x ^ 6 ≤ 1 := by
      have hlo_156 : x ^ 10 ≤ x ^ 6 := pow_le_pow_of_le_one hx0.le hx1.le (by norm_num)
      nlinarith
    have h_mem_588 : 0 ≤ x ^ 8 + x ^ 9 + 2 * x ^ 10 + 2 * x ^ 11 + 3 * x ^ 12 + 3 * x ^ 13 +
        3 * x ^ 14 + x ^ 15 + x ^ 16 := by positivity
    have hu : 0 ≤ 1 - x ^ 6 := by linarith
    rw [prime_inverse_sixth_weight, ← hx, ← h_le_2389, prime_sum_weight]
    nlinarith [mul_nonneg (pow_nonneg hx0.le 7) (sub_nonneg.mpr h_loc_6051), mul_nonneg hu h_mem_588]

end Corollaries_1.ConductorCount_1
