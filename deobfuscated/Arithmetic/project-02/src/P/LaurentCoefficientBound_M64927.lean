import Mathlib

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.archimedean_height_hypothesis.IntSum

private theorem summable_bounded_mul_pow {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    Summable fun k : ℕ => c k * s ^ k := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => ‖s‖ ^ k)
    (summable_geometric_of_lt_one (norm_nonneg _) hs) (fun k => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hc k)

private theorem laurent_sum_shift {a : ℕ} {y : ℂ⸨X⸩} (hy0 : ∀ n < -(a : ℤ), y.coeff n = 0) {s : ℂ}
    (hs : s ≠ 0) :
    ∑' n : ℤ, y.coeff n * s ^ n = s ^ (-(a : ℤ)) * ∑' k : ℕ, y.coeff ((k : ℤ) - a) * s ^ k := by
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) - a := by
    intro i j hij
    simpa using hij
  rw [← hinj.tsum_eq, ← tsum_mul_left]
  · congr 1
    ext k
    rw [sub_eq_neg_add, zpow_add₀ hs, zpow_natCast]
    ring
  · intro n hn
    have hn' : y.coeff n ≠ 0 := left_ne_zero_of_mul hn
    have : -(a : ℤ) ≤ n := by
      by_contra h
      exact hn' (hy0 n (lt_of_not_ge h))
    refine ⟨(n + a).toNat, ?_⟩
    simp only
    rw [Int.toNat_of_nonneg (by omega)]
    ring

private theorem norm_tsum_sub_const_le {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    ‖(∑' k : ℕ, c k * s ^ k) - c 0‖ ≤ ‖s‖ / (1 - ‖s‖) := by
  have hsum := summable_bounded_mul_pow hc hs
  rw [hsum.tsum_eq_zero_add]
  simp only [pow_zero, mul_one, add_sub_cancel_left]
  have hg : HasSum (fun k : ℕ => ‖s‖ * ‖s‖ ^ k) (‖s‖ * (1 - ‖s‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg _) hs).mul_left _
  refine (tsum_of_norm_bounded hg fun k => ?_).trans (le_of_eq (div_eq_mul_inv _ _).symm)
  rw [norm_mul, norm_pow, pow_succ']
  calc ‖c (k + 1)‖ * (‖s‖ * ‖s‖ ^ k) ≤ 1 * (‖s‖ * ‖s‖ ^ k) := by
        gcongr
        exact hc _
    _ = ‖s‖ * ‖s‖ ^ k := one_mul _

private theorem power_series_lipschitz_bound {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) {s t : ℂ}
    (hs : ‖s‖ ≤ 1 / 20) (ht : ‖t‖ ≤ 1 / 20) :
    ‖(∑' k : ℕ, c k * s ^ k) - ∑' k : ℕ, c k * t ^ k‖ ≤ 10 / 9 * ‖s - t‖ := by
  have hs1 : ‖s‖ < 1 := by linarith
  have mem_base_of_mem_dvr_localizations : ‖t‖ < 1 := by linarith
  have hS := summable_bounded_mul_pow hc hs1
  have hT := summable_bounded_mul_pow hc mem_base_of_mem_dvr_localizations
  rw [hS.tsum_eq_zero_add, hT.tsum_eq_zero_add]
  simp only [pow_zero, mul_one]
  rw [add_sub_add_left_eq_sub,
    ← ((summable_nat_add_iff 1).mpr hS).tsum_sub ((summable_nat_add_iff 1).mpr hT)]
  have hg : HasSum (fun k : ℕ => ‖s - t‖ * (1 / 10 : ℝ) ^ k) (‖s - t‖ * (1 - 1 / 10)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine (tsum_of_norm_bounded hg fun k => ?_).trans (le_of_eq (by ring))
  rw [← mul_sub, norm_mul, ← geom_sum₂_mul, norm_mul]
  have h_loc_24468 : ‖∑ i ∈ Finset.range (k + 1), s ^ i * t ^ (k + 1 - 1 - i)‖ ≤ (1 / 10 : ℝ) ^ k := by
    refine (norm_sum_le _ _).trans ?_
    have h_loc_5629 : ∀ i ∈ Finset.range (k + 1), ‖s ^ i * t ^ (k + 1 - 1 - i)‖ ≤ (1 / 20 : ℝ) ^ k := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [norm_mul, norm_pow, norm_pow]
      calc ‖s‖ ^ i * ‖t‖ ^ (k + 1 - 1 - i) ≤ (1 / 20 : ℝ) ^ i * (1 / 20 : ℝ) ^ (k + 1 - 1 - i) := by
            gcongr
        _ = (1 / 20 : ℝ) ^ k := by
            rw [← pow_add]
            congr 1
            omega
    refine (Finset.sum_le_card_nsmul _ _ _ h_loc_5629).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    calc ((k + 1 : ℕ) : ℝ) * (1 / 20 : ℝ) ^ k ≤ 2 ^ k * (1 / 20 : ℝ) ^ k := by gcongr
      _ = (1 / 10 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  calc ‖c (k + 1)‖ * (‖∑ i ∈ Finset.range (k + 1), s ^ i * t ^ (k + 1 - 1 - i)‖ * ‖s - t‖)
      ≤ 1 * ((1 / 10 : ℝ) ^ k * ‖s - t‖) := by
        gcongr
        exact hc _
    _ = ‖s - t‖ * (1 / 10 : ℝ) ^ k := by ring

theorem laurent_sum_ne_zero {k : ℕ} {z : ℂ⸨X⸩} (hz : z.coeff (-(k : ℤ)) = 1) (h_loc_8439 : ∀ n < -(k : ℤ), z.coeff n = 0)
    (coordinate_height_bound_one : ∀ n, ‖z.coeff n‖ ≤ 1) {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 2) :
    ∑' n : ℤ, z.coeff n * s ^ n ≠ 0 := by
  rw [laurent_sum_shift h_loc_8439 hs0]
  refine mul_ne_zero (zpow_ne_zero _ hs0) fun h0 => ?_
  have hb := norm_tsum_sub_const_le (c := fun j : ℕ => z.coeff ((j : ℤ) - k)) (fun j => coordinate_height_bound_one _)
    (s := s) (by linarith)
  simp only [Nat.cast_zero, zero_sub, hz] at hb
  rw [h0, zero_sub, norm_neg, norm_one] at hb
  have hpos : 0 < 1 - ‖s‖ := by linarith
  rw [le_div_iff₀ hpos] at hb
  linarith

theorem laurent_coefficient_bound {a : ℕ} {y z : ℂ⸨X⸩} (hy : y.coeff (-(a : ℤ)) = 1)
    (hy0 : ∀ n < -(a : ℤ), y.coeff n = 0) (hz : z.coeff (-((a + 1 : ℕ) : ℤ)) = 1)
    (h_loc_8439 : ∀ n < -((a + 1 : ℕ) : ℤ), z.coeff n = 0) (hy1 : ∀ n, ‖y.coeff n‖ ≤ 1)
    (coordinate_height_bound_one : ∀ n, ‖z.coeff n‖ ≤ 1) {s t : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 20) (exc_101 : t ≠ 0)
    (ht : ‖t‖ < 1 / 20)
    (h : (∑' n : ℤ, y.coeff n * s ^ n) * (∑' n : ℤ, z.coeff n * t ^ n) =
      (∑' n : ℤ, y.coeff n * t ^ n) * (∑' n : ℤ, z.coeff n * s ^ n)) : s = t := by
  set exists_residue_unit_generator : ℕ → ℂ := fun j => y.coeff ((j : ℤ) - a) with h_mem_2362
  set prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : ℕ → ℂ := fun j => z.coeff ((j : ℤ) - ((a + 1 : ℕ) : ℤ)) with hcz
  have h_le_3325 : ∀ j, ‖exists_residue_unit_generator j‖ ≤ 1 := fun j => hy1 _
  have h_loc_19051 : ∀ j, ‖prime_dvd_of_deriv_eq_zero_of_residue_eq_zero j‖ ≤ 1 := fun j => coordinate_height_bound_one _
  have h_loc_23388 : exists_residue_unit_generator 0 = 1 := by simp [h_mem_2362, hy]
  have h_loc_396 : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero 0 = 1 := by simp only [hcz, Nat.cast_zero, zero_sub]; exact hz
  rw [laurent_sum_shift hy0 hs0, laurent_sum_shift hy0 exc_101, laurent_sum_shift h_loc_8439 hs0,
    laurent_sum_shift h_loc_8439 exc_101] at h
  set signed_indices := ∑' k : ℕ, exists_residue_unit_generator k * s ^ k
  set period_representation_condition_1 := ∑' k : ℕ, exists_residue_unit_generator k * t ^ k
  set integral_matrix_candidates := ∑' k : ℕ, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k * s ^ k
  set complex_valuation_condition := ∑' k : ℕ, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k * t ^ k
  have log_height_le_of_size_bound : s ^ (-(a : ℤ)) = s * s ^ (-((a + 1 : ℕ) : ℤ)) := by
    rw [← zpow_one_add₀ hs0]; congr 1; push_cast; ring
  have h_loc_7232 : t ^ (-(a : ℤ)) = t * t ^ (-((a + 1 : ℕ) : ℤ)) := by
    rw [← zpow_one_add₀ exc_101]; congr 1; push_cast; ring
  rw [log_height_le_of_size_bound, h_loc_7232] at h
  have hu : s ^ (-((a + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hs0
  have wed_100 : t ^ (-((a + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ exc_101
  have key : s * signed_indices * complex_valuation_condition = t * period_representation_condition_1 * integral_matrix_candidates := by
    have : s ^ (-((a + 1 : ℕ) : ℤ)) * t ^ (-((a + 1 : ℕ) : ℤ)) * (s * signed_indices * complex_valuation_condition - t * period_representation_condition_1 * integral_matrix_candidates) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 (mul_ne_zero hu wed_100)
    · exact sub_eq_zero.mp h1
  have hs' : ‖s‖ ≤ 1 / 20 := hs.le
  have ht' : ‖t‖ ≤ 1 / 20 := ht.le
  have h_loc_18716 : ∀ w : ℂ, ‖w‖ ≤ 1 / 20 → ‖w‖ / (1 - ‖w‖) ≤ 1 / 19 := by
    intro w hw
    rw [div_le_iff₀ (by linarith)]
    linarith
  have evr_100 : ‖signed_indices - 1‖ ≤ 1 / 19 := by
    have := norm_tsum_sub_const_le h_le_3325 (s := s) (by linarith); rw [h_loc_23388] at this
    exact this.trans (h_loc_18716 s hs')
  have blm_100 : ‖complex_valuation_condition - 1‖ ≤ 1 / 19 := by
    have := norm_tsum_sub_const_le h_loc_19051 (s := t) (by linarith); rw [h_loc_396] at this
    exact this.trans (h_loc_18716 t ht')
  have def_100 : ‖integral_matrix_candidates - 1‖ ≤ 1 / 19 := by
    have := norm_tsum_sub_const_le h_loc_19051 (s := s) (by linarith); rw [h_loc_396] at this
    exact this.trans (h_loc_18716 s hs')
  have l1 : ‖period_representation_condition_1 - signed_indices‖ ≤ 10 / 9 * ‖s - t‖ := by
    rw [norm_sub_rev]; exact power_series_lipschitz_bound h_le_3325 hs' ht'
  have exists_square_decomposition_of_quartic : ‖integral_matrix_candidates - complex_valuation_condition‖ ≤ 10 / 9 * ‖s - t‖ := power_series_lipschitz_bound h_loc_19051 hs' ht'
  have h_le_7073 : 18 / 19 ≤ ‖signed_indices‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - signed_indices); simp at this
    rw [norm_sub_rev] at evr_100; linarith [norm_sub_rev (1 : ℂ) signed_indices]
  have h_le_8492 : ‖signed_indices‖ ≤ 20 / 19 := by
    have := norm_le_insert' signed_indices 1; simp at this; linarith
  have h_le_3111 : 18 / 19 ≤ ‖complex_valuation_condition‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - complex_valuation_condition); simp at this
    linarith [norm_sub_rev (1 : ℂ) complex_valuation_condition]
  have h_le_1606 : ‖integral_matrix_candidates‖ ≤ 20 / 19 := by
    have := norm_le_insert' integral_matrix_candidates 1; simp at this; linarith
  have scaled_matrix_intertwining : (s - t) * (signed_indices * complex_valuation_condition) = t * ((period_representation_condition_1 - signed_indices) * integral_matrix_candidates + signed_indices * (integral_matrix_candidates - complex_valuation_condition)) := by
    linear_combination key
  have hn := congrArg norm scaled_matrix_intertwining
  rw [norm_mul, norm_mul, norm_mul] at hn
  have hd : ‖(period_representation_condition_1 - signed_indices) * integral_matrix_candidates + signed_indices * (integral_matrix_candidates - complex_valuation_condition)‖ ≤ 10 / 9 * ‖s - t‖ * (20 / 19) * 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have e1 : ‖period_representation_condition_1 - signed_indices‖ * ‖integral_matrix_candidates‖ ≤ 10 / 9 * ‖s - t‖ * (20 / 19) :=
      mul_le_mul l1 h_le_1606 (norm_nonneg _) (by positivity)
    have e2 : ‖signed_indices‖ * ‖integral_matrix_candidates - complex_valuation_condition‖ ≤ 20 / 19 * (10 / 9 * ‖s - t‖) :=
      mul_le_mul h_le_8492 exists_square_decomposition_of_quartic (norm_nonneg _) (by norm_num)
    linarith
  have height_bound_prod : 18 / 19 * (18 / 19) ≤ ‖signed_indices‖ * ‖complex_valuation_condition‖ :=
    mul_le_mul h_le_7073 h_le_3111 (by norm_num) (norm_nonneg _)
  have hst : ‖s - t‖ * (18 / 19 * (18 / 19)) ≤ 1 / 20 * (10 / 9 * ‖s - t‖ * (20 / 19) * 2) := by
    calc ‖s - t‖ * (18 / 19 * (18 / 19)) ≤ ‖s - t‖ * (‖signed_indices‖ * ‖complex_valuation_condition‖) :=
          mul_le_mul_of_nonneg_left height_bound_prod (norm_nonneg _)
      _ = ‖t‖ * ‖(period_representation_condition_1 - signed_indices) * integral_matrix_candidates + signed_indices * (integral_matrix_candidates - complex_valuation_condition)‖ := hn
      _ ≤ 1 / 20 * (10 / 9 * ‖s - t‖ * (20 / 19) * 2) :=
          mul_le_mul ht' hd (norm_nonneg _) (by norm_num)
  have : ‖s - t‖ = 0 := by nlinarith [norm_nonneg (s - t)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.archimedean_height_hypothesis.IntSum
