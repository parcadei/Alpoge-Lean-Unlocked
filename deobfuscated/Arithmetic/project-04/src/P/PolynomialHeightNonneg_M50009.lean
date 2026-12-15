module

public import P.WeierstrassBoundConstant_M45620

@[expose] public section

namespace Corollaries_1.WeierstrassArithmetic_3

open Finset Real

private noncomputable def integer_polynomial_height (a : ℤ) : ℝ := (max 1 ((a : ℝ) ^ 2))⁻¹

private lemma polynomial_height_nonneg_1 (a : ℤ) : 0 ≤ integer_polynomial_height a := by
  unfold integer_polynomial_height
  positivity

private lemma height_eq_inv_sq {a : ℤ} (ha : a ≠ 0) : integer_polynomial_height a = 1 / (a : ℝ) ^ 2 := by
  have : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact one_le_pow₀ (by exact_mod_cast Int.one_le_abs ha)
  rw [integer_polynomial_height, max_eq_right this, one_div]

private lemma has_sum_inv_sq : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two

private lemma has_sum_integer_weight : HasSum integer_polynomial_height (1 + π ^ 2 / 6 + π ^ 2 / 6) := by
  refine HasSum.of_nat_of_neg_add_one ((hasSum_nat_add_iff' 1).mp ?_) ?_
  · convert has_sum_inv_sq using 1
    · ext n
      rw [height_eq_inv_sq (by omega)]
      push_cast
      ring
    · simp [integer_polynomial_height]
  · convert has_sum_inv_sq using 1
    ext n
    rw [height_eq_inv_sq (by omega)]
    push_cast
    ring

private lemma inverse_norm_pow_le_product_weights (n : Fin 2 → ℤ) {k : ℕ} (hk : 4 ≤ k) :
    (‖n‖ ^ k)⁻¹ ≤ integer_polynomial_height (n 0) * integer_polynomial_height (n 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [zero_pow (by omega : k ≠ 0)] using
      mul_nonneg (polynomial_height_nonneg_1 0) (polynomial_height_nonneg_1 0)
  have hle (i : Fin 2) : |(n i : ℝ)| ≤ ‖n‖ := by
    simpa [Int.norm_eq_abs] using norm_le_pi_norm n i
  have bounded_field_representation_one : 1 ≤ ‖n‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact (show (1 : ℝ) ≤ |(n i : ℝ)| by exact_mod_cast Int.one_le_abs hi).trans (hle i)
  have hsq (i : Fin 2) : max 1 ((n i : ℝ) ^ 2) ≤ ‖n‖ ^ 2 := by
    refine max_le (one_le_pow₀ bounded_field_representation_one) ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hle i) 2
  have height_bound_prod : max 1 ((n 0 : ℝ) ^ 2) * max 1 ((n 1 : ℝ) ^ 2) ≤ ‖n‖ ^ k :=
    calc _ ≤ ‖n‖ ^ 2 * ‖n‖ ^ 2 := mul_le_mul (hsq 0) (hsq 1) (by positivity) (by positivity)
      _ = ‖n‖ ^ 4 := by ring
      _ ≤ ‖n‖ ^ k := pow_le_pow_right₀ bounded_field_representation_one hk
  rw [integer_polynomial_height, integer_polynomial_height, ← mul_inv]
  exact inv_anti₀ (by positivity) height_bound_prod

private lemma sum_height_le_five (s : Finset ℤ) : ∑ a ∈ s, integer_polynomial_height a ≤ 5 := by
  refine (sum_le_hasSum s (fun a _ ↦ polynomial_height_nonneg_1 a) has_sum_integer_weight).trans ?_
  nlinarith [pi_lt_d2, pi_pos]

theorem finite_index_criterion_4 : local_weierstrass_hypothesis := by
  intro k hk
  refine Real.tsum_le_of_sum_le (fun n ↦ by positivity) fun s ↦ ?_
  let pair : (Fin 2 → ℤ) → ℤ × ℤ := fun n ↦ (n 0, n 1)
  have hinj : Set.InjOn pair s := fun a _ b _ h ↦ by
    simp only [pair, Prod.mk.injEq] at h
    funext i
    fin_cases i
    exacts [h.1, h.2]
  have hsub : s.image pair ⊆ s.image (· 0) ×ˢ s.image (· 1) := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hn, mem_image_of_mem _ hn⟩
  calc ∑ n ∈ s, (‖n‖ ^ k)⁻¹ ≤ ∑ n ∈ s, integer_polynomial_height (n 0) * integer_polynomial_height (n 1) :=
        sum_le_sum fun n _ ↦ inverse_norm_pow_le_product_weights n hk
    _ = ∑ p ∈ s.image pair, integer_polynomial_height p.1 * integer_polynomial_height p.2 := 
        (sum_image (f := fun p : ℤ × ℤ ↦ integer_polynomial_height p.1 * integer_polynomial_height p.2) hinj).symm
    _ ≤ ∑ p ∈ s.image (· 0) ×ˢ s.image (· 1), integer_polynomial_height p.1 * integer_polynomial_height p.2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
          mul_nonneg (polynomial_height_nonneg_1 _) (polynomial_height_nonneg_1 _)
    _ = (∑ a ∈ s.image (· 0), integer_polynomial_height a) * ∑ b ∈ s.image (· 1), integer_polynomial_height b := by
        rw [sum_product, sum_mul_sum]
    _ ≤ 5 * 5 := mul_le_mul (sum_height_le_five _) (sum_height_le_five _)
        (sum_nonneg fun a _ ↦ polynomial_height_nonneg_1 a) (by norm_num)
    _ = 25 := by norm_num

end Corollaries_1.WeierstrassArithmetic_3
