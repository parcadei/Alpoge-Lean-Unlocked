module

public import P.NumberFieldExtensionProperty_M49231

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Real

private theorem arithmetic_count_weight_one (f : ℕ → ℤ → ℤ → ℕ) : arithmetic_count_weight f 1 = 1 := by
  simp [arithmetic_count_weight, lattice_pair_sum, integer_pair_expression, counting_estimate]

private theorem six_fifths_le_fifth_power {q : ℝ} (hq : 1 ≤ q) (h : 5 ≤ q ^ 36) :
    6 / 5 ≤ q ^ 5 := by
  by_contra! hlt
  have tan_101 : 0 ≤ q := zero_le_one.trans hq
  have h_le_491 : q ≤ 6 / 5 := (le_self_pow₀ hq (by norm_num)).trans hlt.le
  have : q ^ 36 ≤ (6 / 5) ^ 7 * (6 / 5) :=
    calc q ^ 36 = (q ^ 5) ^ 7 * q := by ring
      _ ≤ (6 / 5) ^ 7 * (6 / 5) := by gcongr
  norm_num at this
  linarith

private theorem geometric_sum_le_six {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 5 / 6) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ 6 := by
  have hr : r < 1 := by linarith
  calc ∑ j ∈ Finset.range n, r ^ j ≤ ∑' j, r ^ j :=
        Summable.sum_le_tsum _ (fun j _ => pow_nonneg h0 j) (summable_geometric_of_lt_one h0 hr)
    _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one h0 hr
    _ ≤ 6 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

theorem prime_geometric_sum_bound : prime_geometric_sum_condition := by
  intro hcoeff h_arg_13259 f p hp five_le_prime_1
  obtain ⟨hc1, h_loc_24255⟩ := hcoeff f p hp five_le_prime_1
  obtain ⟨hd, hsum, -⟩ := h_arg_13259 p five_le_prime_1
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  refine ⟨?_, fun E => ?_⟩
  · rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, arithmetic_count_weight_one,
      hc1, h_loc_24255]
    convert hsum using 1
    ring
  set q : ℝ := (p : ℝ) ^ ((1 : ℝ) / 36)
  have tangent_size_one_of_height_axioms : 1 ≤ q := one_le_rpow (by exact_mod_cast hp.one_lt.le) (by norm_num)
  have tan_101 : 0 < q := zero_lt_one.trans_le tangent_size_one_of_height_axioms
  have h_le_2393 (n : ℕ) : (p : ℝ) ^ ((1 : ℝ) / 36 * n) = q ^ n := rpow_mul_natCast hp0 _ n
  have hpq : (p : ℝ) = q ^ 36 := by rw [← h_le_2393]; norm_num
  have h_loc_17619 (e : ℕ) : ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) = q ^ e := (rpow_pow_comm hp0 _ e).symm
  have eval_weighted_homogeneous_smul_1 (k : ℕ) : ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) = (q ^ 30) ^ k := by
    rw [← rpow_pow_comm hp0, ← h_le_2393]
    norm_num
  have h_le_4222 : (p : ℝ) ^ (-(13 : ℝ) / 12) = (q ^ 39)⁻¹ := by
    rw [← h_le_2393, ← rpow_neg hp0]
    norm_num
  have hr0 : 0 ≤ (q ^ 5)⁻¹ := by positivity
  have hr1 : (q ^ 5)⁻¹ ≤ 5 / 6 :=
    calc (q ^ 5)⁻¹ ≤ (6 / 5)⁻¹ :=
          inv_anti₀ (by norm_num) (six_fifths_le_fifth_power tangent_size_one_of_height_axioms (by rw [← hpq]; exact_mod_cast five_le_prime_1))
      _ = 5 / 6 := by norm_num
  have house_zero_2 : |arithmetic_count_weight f (p ^ 0)| * q ^ 0 = 1 := by simp [arithmetic_count_weight_one]
  have bounded_field_representation_one : |arithmetic_count_weight f (p ^ (0 + 1))| * q ^ (0 + 1) ≤ (q ^ 39)⁻¹ := by
    rw [zero_add, pow_one, pow_one, hc1, hpq, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
    calc 1 / (q ^ 36) ^ 2 * q = (q ^ 39 * q ^ 32)⁻¹ := by field_simp
      _ ≤ (q ^ 39)⁻¹ :=
        inv_anti₀ (by positivity) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ tangent_size_one_of_height_axioms))
  have htwo : |arithmetic_count_weight f (p ^ (0 + 1 + 1))| * q ^ (0 + 1 + 1) = 0 := by
    have h := h_loc_24255 0
    simp only [prime_weight_at_index, ↓reduceIte, zero_mul] at h
    simp [h]
  have h_loc_5629 (j : ℕ) : |arithmetic_count_weight f (p ^ (j + 1 + 1 + 1))| * q ^ (j + 1 + 1 + 1) ≤
      3 * (q ^ 39)⁻¹ * (q ^ 5)⁻¹ ^ j := by
    obtain ⟨has_matrix_derivative_at_ratio, exists_normalized_moment_derivative⟩ := hd (j + 1)
    rw [hpq] at exists_normalized_moment_derivative
    rw [h_loc_24255, eval_weighted_homogeneous_smul_1, abs_of_nonneg (mul_nonneg has_matrix_derivative_at_ratio (pow_nonneg (pow_nonneg tan_101.le _) _))]
    calc prime_weight_at_index p (j + 1) * (q ^ 30) ^ (j + 1) * q ^ (j + 1 + 1 + 1)
        ≤ 3 / (q ^ 36) ^ (j + 1 + 1) * (q ^ 30) ^ (j + 1) * q ^ (j + 1 + 1 + 1) := by gcongr
      _ = 3 * (q ^ 39)⁻¹ * (q ^ 5)⁻¹ ^ j := by rw [inv_pow]; field_simp; ring
  have htail : ∑ j ∈ Finset.range E, |arithmetic_count_weight f (p ^ (j + 1 + 1 + 1))| * q ^ (j + 1 + 1 + 1) ≤
      18 * (q ^ 39)⁻¹ :=
    calc _ ≤ ∑ j ∈ Finset.range E, 3 * (q ^ 39)⁻¹ * (q ^ 5)⁻¹ ^ j :=
          Finset.sum_le_sum fun j _ => h_loc_5629 j
      _ = 3 * (q ^ 39)⁻¹ * ∑ j ∈ Finset.range E, (q ^ 5)⁻¹ ^ j := by rw [Finset.mul_sum]
      _ ≤ 3 * (q ^ 39)⁻¹ * 6 := by gcongr; exact geometric_sum_le_six hr0 hr1 E
      _ = 18 * (q ^ 39)⁻¹ := by ring
  rw [h_le_4222]
  simp_rw [h_loc_17619]
  calc ∑ e ∈ Finset.range E, |arithmetic_count_weight f (p ^ e)| * q ^ e
      ≤ ∑ e ∈ Finset.range (E + 1 + 1 + 1), |arithmetic_count_weight f (p ^ e)| * q ^ e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
          fun e _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg tan_101.le e)
    _ ≤ 18 * (q ^ 39)⁻¹ + 0 + (q ^ 39)⁻¹ + 1 := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
        exact add_le_add (add_le_add (add_le_add htail htwo.le) bounded_field_representation_one) house_zero_2.le
    _ ≤ 1 + 20 * (q ^ 39)⁻¹ := by
        have : 0 ≤ (q ^ 39)⁻¹ := by positivity
        linarith

end Corollaries_1.ConductorCount_1
