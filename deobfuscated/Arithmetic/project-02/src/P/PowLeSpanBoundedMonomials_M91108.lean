import P.TendstoOfFlatValuationTransfer_M08963

noncomputable section

namespace w_arith.ValuativeSubspaces.dedekind_arithmetic_condition

open IntermediateFieldIndependence_2 IntermediateField Module Set
open scoped NNReal Classical

theorem h_arg_3209.pow_le_span_bounded_monomials {a : ℝ} (ha : 0 ≤ a) (r : ℕ) : (a + 1) ^ (r + 1) ≤ a ^ (r + 1) + (r + 1) * (a + 1) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := mul_le_mul_of_nonneg_right ih ha
    simp only [pow_succ] at *
    push_cast
    nlinarith [show 0 ≤ ((r : ℝ) + 1) * (a + 1) ^ r by positivity]

theorem nonnegative_valuation_extension : valuation_normalization_condition_7 := by
  intro exists_integral_regular_representation r
  refine ⟨4 * 2 ^ r + 2, by positivity, fun G _ C valuation_subring_tuple_condition l X w P hP N hN c hc he => ?_⟩
  have co := w.toAnalyticFamilyOnDomain
  obtain ⟨ω, h0, h1, h2⟩ := exists_integral_regular_representation G C valuation_subring_tuple_condition r l X w P hP N hN c hc he
  obtain ⟨a, ha⟩ := exists_nat_ge (max 1 (r * l P N / ω))
  rw [max_le_iff, div_le_iff₀ h0] at ha
  have ha0 : 0 < a := by exact_mod_cast ha.1
  have harnack_imaginary_part := ha.1
  obtain ⟨A, hA, k, hk, h3, h4⟩ := h1 (ω / (2 * a)) (by positivity)
  refine ⟨A, hA, k, hk, h3, ?_⟩
  have m1 := co.nsmul_mem_of_mem_kernel hA ha0
  have dot_product_singleton_words := co.nsmul_mem_of_mem_kernel hP hk
  have ad_cube_apply_eq_ad_apply := co.nsmul_mem_of_mem_kernel hN hk
  have h5 := h2 _ (co.add_residue_representatives _ m1 _ dot_product_singleton_words) _ ad_cube_apply_eq_ad_apply ((a + 1) * k) (by positivity)
    (by convert co.valuation_tuple_nsmul h3 a using 1; module)
  have abv_100 := w.lower _ m1 _ dot_product_singleton_words
  have h7 := w.upper _ m1 _ dot_product_singleton_words _ dot_product_singleton_words _ ad_cube_apply_eq_ad_apply a
    (by convert co.valuation_tuple_nsmul (co.add_mem_1 _ h3 _ (co.sub ad_cube_apply_eq_ad_apply)) a using 1; module) (by simpa using co.zero)
  rw [w.hom A hA A hA a a ha0 ha0, w.hom A hA P hP a k ha0 hk] at abv_100
  rw [w.hom A hA N hN a k ha0 hk, w.hom P hP N hN k k hk hk, ← pow_succ] at h7
  push_cast at h5
  rw [mul_pow] at h5
  have hK : (0 : ℝ) < k ^ (r + 1) := by positivity
  generalize (k : ℝ) ^ (r + 1) = K at *
  have h_loc_9582 : l (a • A + k • P) (k • N) - a ^ r * k * l A N ≤ (a + 1) ^ r * (ω * K) := by
    refine le_of_mul_le_mul_left (h7.trans ?_) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (show r * l P N ≤ (a + 1) * ω by linarith)
      (show (0 : ℝ) ≤ (a + 1) ^ r * K by positivity)]
  have h_loc_102 : ((a : ℝ) + 1) ^ r ≤ 2 ^ r * a ^ r := by rw [← mul_pow]; gcongr; linarith
  have hlo_156 := mul_le_mul_of_nonneg_right (h_arg_3209.pow_le_span_bounded_monomials a.cast_nonneg r) (mul_pos h0 hK).le
  have h_loc_5274 : a * (ω * K) - ω * K / 2 ≤ a * l A A := by
    convert mul_le_mul_of_nonneg_left h4 a.cast_nonneg using 1
    field_simp
  have hW := mul_pos h0 hK
  rw [mul_left_comm] at h5
  generalize ω * K = W at *
  have h12 : W ≤ 2 * l A A := le_of_mul_le_mul_left (by nlinarith) (show (0 : ℝ) < a by positivity)
  have hr : (0 : ℝ) ≤ r := r.cast_nonneg
  have hp : (0 : ℝ) < a ^ r := by positivity
  have h13 : k * (l A P - l A N) ≤ (2 * 2 ^ r + 1) * W := by
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (r + 1) * a ^ r by positivity)
    have e1 := mul_le_mul_of_nonneg_left h_loc_9582 (show (0 : ℝ) ≤ r + 1 by positivity)
    have e2 := mul_le_mul_of_nonneg_left h_loc_5274 hp.le
    have spe_100 := mul_le_mul_of_nonneg_left h_loc_102 (show (0 : ℝ) ≤ (r + 1) * W by positivity)
    have finite_prime_condition_of_max_valuation_diff : 0 ≤ r * (a ^ r * W) := by positivity
    have integral_polynomial_hypothesis_of_aux_conditions := mul_pos hp hW
    rw [pow_succ (a : ℝ)] at hlo_156
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h12 (show (0 : ℝ) ≤ 2 * 2 ^ r + 1 by positivity)]

end w_arith.ValuativeSubspaces.dedekind_arithmetic_condition
