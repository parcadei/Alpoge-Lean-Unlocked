module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.ComplexLogarithm

theorem le_exp_of_log_le_1 {P E : ℝ} (hP : 0 < P) (h : Real.log P ≤ E) : P ≤ Real.exp E := by
  rw [← Real.exp_log hP]
  exact Real.exp_le_exp.2 h

theorem two_pow_eq_exp_log (k : ℕ) : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
  rw [← Real.log_pow, Real.exp_log (by positivity)]

theorem auxiliary_product_pow_le_exp {y E : ℝ} (hy : 0 ≤ y) {k : ℕ} (hE : 0 ≤ E) (h : k * Real.log y ≤ E) :
    y ^ k ≤ Real.exp E := by
  rcases hy.eq_or_lt with h0 | h0
  · subst h0
    rcases k with _ | k
    · rw [pow_zero]
      exact Real.one_le_exp hE
    · rw [zero_pow (Nat.succ_ne_zero _)]
      exact (Real.exp_pos _).le
  · exact le_exp_of_log_le_1 (pow_pos h0 _) (by rw [Real.log_pow]; exact h)

theorem auxiliary_exponent_bounds {a₁ A h_arg_4863 : ℝ} {K c₀ c : ℕ} (h_lt_236 : 0 < h_arg_4863) (hA : 0 ≤ A) (ha : 3 ≤ a₁)
    (hc : c = (⌈a₁⌉₊ * (2 * K + 1) + 1) * c₀ + ⌈a₁⌉₊ + ⌈A + 8⌉₊ + ⌈h_arg_4863⌉₊ + 2000) :
    (2000 : ℝ) ≤ c ∧ a₁ * c₀ ≤ c ∧ (c₀ : ℝ) + h_arg_4863 + 1 ≤ c ∧ A + 8 ≤ c ∧ a₁ + 1 ≤ c ∧ c₀ ≤ c := by
  have hcR : (c : ℝ) = ((⌈a₁⌉₊ : ℝ) * (2 * K + 1) + 1) * c₀ + ⌈a₁⌉₊ + ⌈A + 8⌉₊ + ⌈h_arg_4863⌉₊ + 2000 := by
    rw [hc]; push_cast; ring
  have harnack_imaginary_part : a₁ ≤ (⌈a₁⌉₊ : ℝ) := Nat.le_ceil _
  have h_loc_20418 : A + 8 ≤ (⌈A + 8⌉₊ : ℝ) := Nat.le_ceil _
  have h_le_3378 : h_arg_4863 ≤ (⌈h_arg_4863⌉₊ : ℝ) := Nat.le_ceil _
  have h_le_5496 : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg c₀
  have tan_101 : 0 ≤ (⌈a₁⌉₊ : ℝ) * (2 * K + 1) * c₀ := by positivity
  have tangent_size_one_of_height_axioms : 0 ≤ (⌈a₁⌉₊ : ℝ) * K * c₀ := by positivity
  have h1 := mul_le_mul_of_nonneg_right harnack_imaginary_part h_le_5496
  have hc0 : (c₀ : ℝ) ≤ c := by rw [hcR]; linarith
  refine ⟨by rw [hcR]; linarith, by rw [hcR]; linarith, by rw [hcR]; linarith, by rw [hcR]; linarith,
    by rw [hcR]; linarith, by exact_mod_cast hc0⟩

theorem log_and_parameter_bounds {M x : ℝ} (hx : 100 ≤ x) (hM : 10 ≤ M) (h5 : M * Real.log x + 3 ≤ x) :
    1 ≤ Real.log x ∧ M ≤ x := by
  have h_le_2899 : 1 ≤ Real.log x := by
    have h_lt_382 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_log (by norm_num) (show (16 : ℝ) ≤ x by linarith)
    have := Real.log_two_gt_d9
    linarith
  exact ⟨h_le_2899, by have := le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ M) h_le_2899; linarith⟩

theorem integer_scale_log_bounds {ϑ M x : ℝ} {n : ℕ} (theta_pos_1 : 0 < ϑ) (hx : 1 ≤ x) (hn1 : x ^ ϑ ≤ n) (hn2 : (n : ℝ) ≤ x ^ (0.95 : ℝ))
    (spe_100 : M ≤ x ^ ϑ) (finite_prime_condition_of_max_valuation_diff : M ≤ ϑ * Real.log x) :
    (0 : ℝ) < n ∧ M ≤ n ∧ (n : ℝ) ≤ x ∧ ϑ * Real.log x ≤ Real.log n ∧ M ≤ Real.log n ∧
      Real.log n ≤ Real.log x := by
  have hx0 : 0 < x := by linarith
  have form_nonneg_of_mem : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 ϑ) hn1
  have hnx : (n : ℝ) ≤ x :=
    hn2.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hx (show (0.95 : ℝ) ≤ 1 by norm_num))
  have h_le_4045 : ϑ * Real.log x ≤ Real.log n := by
    rw [← Real.log_rpow hx0]; exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hn1
  exact ⟨form_nonneg_of_mem, spe_100.trans hn1, hnx, h_le_4045, finite_prime_condition_of_max_valuation_diff.trans h_le_4045, Real.log_le_log form_nonneg_of_mem hnx⟩

theorem negative_rpow_log_bounds {h_arg_4863 : ℝ} {n : ℕ} (h_lt_236 : 0 < h_arg_4863) (form_nonneg_of_mem : (0 : ℝ) < n) (hL : Real.log 10 / h_arg_4863 ≤ Real.log n) :
    ((n : ℝ) ^ (-h_arg_4863))⁻¹ = (n : ℝ) ^ h_arg_4863 ∧ 0 < (n : ℝ) ^ (-h_arg_4863) ∧
      Real.log ((n : ℝ) ^ (-h_arg_4863))⁻¹ = h_arg_4863 * Real.log n ∧ 10 ≤ ((n : ℝ) ^ (-h_arg_4863))⁻¹ ∧ (n : ℝ) ^ (-h_arg_4863) ≤ 1 / 10 := by
  have h_loc_18351 : ((n : ℝ) ^ (-h_arg_4863))⁻¹ = (n : ℝ) ^ h_arg_4863 := by rw [Real.rpow_neg form_nonneg_of_mem.le, inv_inv]
  have hε0 : 0 < (n : ℝ) ^ (-h_arg_4863) := Real.rpow_pos_of_pos form_nonneg_of_mem _
  have h_le_1705 : Real.log ((n : ℝ) ^ (-h_arg_4863))⁻¹ = h_arg_4863 * Real.log n := by rw [h_loc_18351, Real.log_rpow form_nonneg_of_mem]
  have h_le_2125 : 10 ≤ ((n : ℝ) ^ (-h_arg_4863))⁻¹ := by
    have h1 : Real.log 10 ≤ Real.log ((n : ℝ) ^ (-h_arg_4863))⁻¹ := by
      rw [h_le_1705]; rw [div_le_iff₀ h_lt_236] at hL; linarith
    have h3 := Real.exp_le_exp.2 h1
    rwa [Real.exp_log (by norm_num), Real.exp_log (inv_pos.2 hε0)] at h3
  refine ⟨h_loc_18351, hε0, h_le_1705, h_le_2125, ?_⟩
  have := mul_inv_cancel₀ hε0.ne'
  nlinarith

theorem one_le_ceil_inv {ε h_arg_4863 x : ℝ} {n : ℕ} (form_nonneg_of_mem : (0 : ℝ) < n) (hε0 : 0 < ε) (h_le_2125 : 10 ≤ ε⁻¹)
    (h_le_1705 : Real.log ε⁻¹ = h_arg_4863 * Real.log n) (h_le_4045 : 1 ≤ Real.log n) (hx : 16 ≤ x) (h_le_4204 : ε⁻¹ ≤ x ^ h_arg_4863) :
    (1 : ℝ) ≤ ⌈ε⁻¹ ^ 2⌉₊ ∧ Real.log (⌈ε⁻¹ ^ 2⌉₊ * n) ≤ (2 * h_arg_4863 + 2) * Real.log n ∧
      (⌈ε⁻¹ ^ 2⌉₊ : ℝ) ≤ x ^ (2 * h_arg_4863 + 1) := by
  have hx0 : 0 < x := by linarith
  have h_lt_274 : 0 < ε⁻¹ := inv_pos.2 hε0
  have h_le_1871 : (⌈ε⁻¹ ^ 2⌉₊ : ℝ) ≤ ε⁻¹ ^ 2 + 1 := (Nat.ceil_lt_add_one (sq_nonneg _)).le
  have h_le_8383 : ε⁻¹ ^ 2 ≤ ⌈ε⁻¹ ^ 2⌉₊ := Nat.le_ceil _
  have h_le_1469 : (1 : ℝ) ≤ ⌈ε⁻¹ ^ 2⌉₊ := by nlinarith
  have h_loc_17468 : (⌈ε⁻¹ ^ 2⌉₊ : ℝ) ≤ 2 * ε⁻¹ ^ 2 := by nlinarith
  have hL2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  refine ⟨h_le_1469, ?_, ?_⟩
  · have h1 : Real.log (⌈ε⁻¹ ^ 2⌉₊ * n) ≤ Real.log (2 * ε⁻¹ ^ 2 * n) :=
      Real.log_le_log (mul_pos (by linarith) form_nonneg_of_mem) (mul_le_mul_of_nonneg_right h_loc_17468 form_nonneg_of_mem.le)
    rw [Real.log_mul (mul_pos two_pos (pow_pos h_lt_274 2)).ne' form_nonneg_of_mem.ne', Real.log_mul (by norm_num) (pow_pos h_lt_274 2).ne',
      Real.log_pow, h_le_1705] at h1
    push_cast at h1
    linarith
  · have e : x ^ (2 * h_arg_4863) = (x ^ h_arg_4863) ^ 2 := by rw [mul_comm, Real.rpow_mul hx0.le, Real.rpow_two]
    have h1 : ε⁻¹ ^ 2 ≤ x ^ (2 * h_arg_4863) := by rw [e];   exact pow_le_pow_left₀ h_lt_274.le h_le_4204 2
    rw [Real.rpow_add_one hx0.ne']
    have h3 : 0 ≤ x ^ (2 * h_arg_4863) := (Real.rpow_pos_of_pos hx0 _).le
    nlinarith

theorem ceil_log_two_bounds {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ℓ ≤ (⌈ℓ / Real.log 2⌉₊ : ℝ) * Real.log 2 ∧ (⌈ℓ / Real.log 2⌉₊ : ℝ) * Real.log 2 ≤ ℓ + Real.log 2 := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have := Nat.le_ceil (ℓ / Real.log 2)
    rwa [div_le_iff₀ hL2] at this
  · have := Nat.ceil_lt_add_one (div_nonneg hℓ hL2.le)
    have h' := (mul_lt_mul_of_pos_right this hL2).le
    rwa [add_mul, div_mul_cancel₀ _ hL2.ne', one_mul] at h'

end ExtendedRiemannHypothesis_1.Base.ComplexLogarithm
