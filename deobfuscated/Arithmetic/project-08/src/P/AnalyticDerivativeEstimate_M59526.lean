module
public import P.ConstantCoeffOfSeparable_M72045

public section

namespace Corollaries_1.zilber_pink_conjecture_1

open Real Complex Finset

open ContinuousDerivative_8 in
theorem analytic_derivative_estimate_3 : analytic_pointwise_lower_bound := by
  intro φ r M ε n hn hr rea_104 hφ hM hε s hs
  obtain ⟨a, ha, hsum⟩ := constant_coeff_of_separable hφ.differentiableOn hM
  have form_nonneg_of_mem : 0 < n := hn
  have hω : IsPrimitiveRoot (cexp (2 * π * I / n)) n := Complex.isPrimitiveRoot_exp n form_nonneg_of_mem.ne'
  set ω : ℂ := cexp (2 * π * I / n) with h_arg_2217
  have ind_103 : ∀ i : ℕ, (r : ℂ) * cexp (2 * π * I * (i : ℕ) / n) = r * ω ^ i := by
    intro i; rw [h_arg_2217, ← Complex.exp_nat_mul]; congr 2; ring
  have hr1 : r < 1 := by linarith
  have hme_111 : ∀ i : ℕ, ‖(r : ℂ) * ω ^ i‖ = r := by
    intro i; rw [norm_mul, norm_pow, hω.norm'_eq_one form_nonneg_of_mem.ne', one_pow, mul_one,
      Complex.norm_of_nonneg hr.le]
  have h_loc_5504 : ∀ i < n, ‖φ (r * ω ^ i)‖ ≤ ε := fun i hi ↦ ind_103 i ▸ hε i hi
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (h_loc_5504 0 form_nonneg_of_mem)
  have first_period_eq : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have hsr : ‖s‖ < 1 := by linarith
  set Q : ℂ := ∑ k ∈ range n, s ^ k / n * ∑ i ∈ range n, φ (r * ω ^ i) / (r * ω ^ i) ^ k
  have hQ : ‖Q‖ ≤ n * ε := by
    have h_loc_5629 : ∀ k ∈ range n,
        ‖s ^ k / n * ∑ i ∈ range n, φ (r * ω ^ i) / (r * ω ^ i) ^ k‖ ≤ ε := by
      intro k _
      have h1 : ‖∑ i ∈ range n, φ (r * ω ^ i) / (r * ω ^ i) ^ k‖ ≤ n * (ε / r ^ k) := by
        have hi : ∀ i ∈ range n, ‖φ (r * ω ^ i) / (r * ω ^ i) ^ k‖ ≤ ε / r ^ k := by
          intro i hi
          rw [norm_div, norm_pow, hme_111]
          exact div_le_div_of_nonneg_right (h_loc_5504 i (mem_range.1 hi)) (by positivity)
        exact (norm_sum_le_of_le _ hi).trans (by simp)
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      have hrk : 0 < r ^ k := by positivity
      have hnr : (0 : ℝ) < n := by exact_mod_cast form_nonneg_of_mem
      calc ‖s‖ ^ k / n * ‖∑ i ∈ range n, φ (r * ω ^ i) / (r * ω ^ i) ^ k‖
          ≤ r ^ k / n * (n * (ε / r ^ k)) := by gcongr
        _ = ε := by field_simp
    exact (norm_sum_le_of_le _ h_loc_5629).trans (by simp)
  have h_le_6457 : HasSum (fun m ↦ a m * (s ^ (m % n) * ((r : ℂ) ^ m / (r : ℂ) ^ (m % n)))) Q := by
    have h : HasSum (fun m ↦ ∑ k ∈ range n, ∑ i ∈ range n,
        s ^ k / n * (a m * ((r : ℂ) * ω ^ i) ^ m / ((r : ℂ) * ω ^ i) ^ k))
        (∑ k ∈ range n, ∑ i ∈ range n, s ^ k / n * (φ (r * ω ^ i) / ((r : ℂ) * ω ^ i) ^ k)) :=
      hasSum_sum fun k _ ↦ hasSum_sum fun i _ ↦
        ((hsum ((r : ℂ) * ω ^ i) (by rw [hme_111]; exact hr1)).div_const _).mul_left _
    convert h using 1
    · funext m
      rw [← roots_of_unity_filter_remainder hω form_nonneg_of_mem (r : ℂ) s m, mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun i _ ↦ by ring
    · simp only [Q, mul_sum]
  have h_loc_874 : HasSum (fun m ↦ a m * (s ^ m - s ^ (m % n) * ((r : ℂ) ^ m / (r : ℂ) ^ (m % n))))
      (φ s - Q) := by
    simpa only [mul_sub] using (hsum s hsr).sub h_le_6457
  have hei_109 : ∑ m ∈ range n,
      a m * (s ^ m - s ^ (m % n) * ((r : ℂ) ^ m / (r : ℂ) ^ (m % n))) = 0 := by
    refine sum_eq_zero fun m hm ↦ ?_
    have hr0 : (r : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hr.ne')
    rw [Nat.mod_eq_of_lt (mem_range.1 hm), div_self hr0, mul_one, sub_self, mul_zero]
  rw [← hasSum_nat_add_iff' n, hei_109, sub_zero] at h_loc_874
  have h_loc_5629 : ∀ m, ‖a m * (s ^ m - s ^ (m % n) * ((r : ℂ) ^ m / (r : ℂ) ^ (m % n)))‖ ≤
      2 * M * r ^ m := by
    intro m
    have hk : ‖(r : ℂ) ^ m / (r : ℂ) ^ (m % n)‖ = r ^ m / r ^ (m % n) := by
      rw [norm_div, norm_pow, norm_pow, Complex.norm_of_nonneg hr.le]
    have hrk : 0 < r ^ (m % n) := by positivity
    calc ‖a m * (s ^ m - s ^ (m % n) * ((r : ℂ) ^ m / (r : ℂ) ^ (m % n)))‖
        ≤ M * (‖s‖ ^ m + ‖s‖ ^ (m % n) * (r ^ m / r ^ (m % n))) := by
          rw [norm_mul]
          refine mul_le_mul (ha m) ((norm_sub_le _ _).trans (le_of_eq ?_)) (norm_nonneg _) first_period_eq
          rw [norm_mul, hk, norm_pow, norm_pow]
      _ ≤ M * (r ^ m + r ^ (m % n) * (r ^ m / r ^ (m % n))) := by gcongr
      _ = 2 * M * r ^ m := by rw [mul_div_cancel₀ _ hrk.ne']; ring
  have h_loc_24468 := (hasSum_geometric_of_lt_one hr.le hr1).mul_left (2 * M * r ^ n)
  have hbound : ‖φ s - Q‖ ≤ 2 * M * r ^ n * (1 - r)⁻¹ := by
    refine h_loc_874.norm_le_of_bounded h_loc_24468 fun j ↦ ?_
    exact (h_loc_5629 (j + n)).trans_eq (by rw [pow_add]; ring)
  have hinv : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h4 : 2 * M * r ^ n * (1 - r)⁻¹ ≤ 4 * M * r ^ n := by
    have : 0 ≤ 2 * M * r ^ n := mul_nonneg (by linarith) (by positivity)
    nlinarith
  have h_loc_21925 : 0 ≤ (n : ℝ) * ε := mul_nonneg (Nat.cast_nonneg n) hε0
  calc ‖φ s‖ = ‖Q + (φ s - Q)‖ := by rw [add_sub_cancel]
    _ ≤ ‖Q‖ + ‖φ s - Q‖ := norm_add_le _ _
    _ ≤ 5 * n * ε + 4 * M * r ^ n := by linarith

end Corollaries_1.zilber_pink_conjecture_1
