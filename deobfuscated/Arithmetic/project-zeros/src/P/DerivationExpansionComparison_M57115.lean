module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.RealLogBounds_1

theorem le_of_sq_le_sq_of_both_nonneg {u v : ℝ} (wed_100 : 0 ≤ v) (h : u ^ 2 ≤ v ^ 2) : u ≤ v := by
  by_contra hc
  push_neg at hc
  nlinarith [mul_pos (sub_pos.2 hc) (by linarith : (0 : ℝ) < u + v)]

theorem sqrt_le_of_le_sq {t v : ℝ} (wed_100 : 0 ≤ v) (h : t ≤ v ^ 2) : Real.sqrt t ≤ v := by
  by_cases ht : 0 ≤ t
  · exact le_of_sq_le_sq_of_both_nonneg wed_100 (by rw [Real.sq_sqrt ht]; exact h)
  · rw [Real.sqrt_eq_zero_of_nonpos (not_le.1 ht).le]; exact wed_100

theorem sqrt_le_mul_sqrt {t I x S : ℝ} (hI : 0 ≤ I) (hx : 0 ≤ x) (h : t ≤ I * (x ^ 2 * S)) :
    Real.sqrt t ≤ Real.sqrt I * (x * Real.sqrt S) := by
  have e : Real.sqrt I * (x * Real.sqrt S) = Real.sqrt (I * (x ^ 2 * S)) := by
    rw [Real.sqrt_mul hI, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx]
  rw [e]
  exact Real.sqrt_le_sqrt h

theorem log_le_twice_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_sqrt hx.le
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  linarith

theorem log_sq_le_const_mul_rpow {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 4 * x := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 := log_le_twice_sqrt (by linarith : (0 : ℝ) < x)
  have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
  nlinarith [pow_le_pow_left₀ h0 h1 2]

theorem derivation_expansion_comparison (d CartierOperator exists_nonvanishing_differentiable_multiplier : ℝ) (hd : 0 ≤ d) (h_le_745 : 0 ≤ CartierOperator) (h_loc_21661 : 0 ≤ exists_nonvanishing_differentiable_multiplier) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ lq h_loc_24168 m : ℝ, 0 ≤ lq → lq ≤ Real.log 2 + CartierOperator * Real.log x →
      0 ≤ h_loc_24168 → h_loc_24168 ≤ exists_nonvanishing_differentiable_multiplier * Real.log x → 0 ≤ m → m ≤ x * Real.log x ^ 2 + 1 →
      Real.sqrt (d * m * h_loc_24168 + 1) + x * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x ^ 2 ∧
        2 * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x := by
  have hdi_100 := mul_nonneg hd h_le_745
  have h_loc_13288 := mul_nonneg hd h_loc_21661
  refine ⟨8 * d * (5 + 3 * CartierOperator) + 4 * (5 * d * exists_nonvanishing_differentiable_multiplier + 1) + 1, by nlinarith, ?_⟩
  intro x hx lq h_loc_24168 m h_lt_1202 hlq h_le_6111 h_loc_17006 hm0 hm
  have hx1 : 1 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  have h_le_2154 : Real.log x ≤ x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have exc_100 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have h_loc_5769 : lq ≤ 1 + CartierOperator * x := by have := mul_le_mul_of_nonneg_left h_le_2154 h_le_745; linarith
  have hS1 : x + 3 * lq + 1 ≤ (5 + 3 * CartierOperator) * x := by nlinarith
  have h_le_3716 : 8 * d * (5 + 3 * CartierOperator) ≤ x := by nlinarith
  have h_loc_21712 : 4 * (5 * d * exists_nonvanishing_differentiable_multiplier + 1) ≤ x := by nlinarith
  have hS : 4 * (2 * d * (x + 3 * lq + 1)) ≤ x ^ 2 := by
    have h1 : 2 * d * (x + 3 * lq + 1) ≤ 2 * d * ((5 + 3 * CartierOperator) * x) :=
      mul_le_mul_of_nonneg_left hS1 (by linarith)
    have h2 : 8 * d * (5 + 3 * CartierOperator) * x ≤ x * x := mul_le_mul_of_nonneg_right h_le_3716 hx0.le
    nlinarith
  have hsS : 2 * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x := by
    have : Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x / 2 := sqrt_le_of_le_sq (by linarith) (by nlinarith)
    linarith
  refine ⟨?_, hsS⟩
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
  have h_loc_9908 : m ≤ 5 * x ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (log_sq_le_const_mul_rpow hx1) hx0.le
    nlinarith
  have h_le_3661 : h_loc_24168 ≤ exists_nonvanishing_differentiable_multiplier * x := le_trans h_loc_17006 (mul_le_mul_of_nonneg_left h_le_2154 h_loc_21661)
  have hR : d * m * h_loc_24168 + 1 ≤ (x ^ 2 / 2) ^ 2 := by
    have h1 : d * m * h_loc_24168 ≤ d * (5 * x ^ 2) * (exists_nonvanishing_differentiable_multiplier * x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h_loc_9908 hd) h_le_3661 h_le_6111 (mul_nonneg hd (by positivity))
    have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ hx1
    have h2 : 4 * (5 * d * exists_nonvanishing_differentiable_multiplier + 1) * x ^ 3 ≤ x * x ^ 3 :=
      mul_le_mul_of_nonneg_right h_loc_21712 (pow_nonneg hx0.le 3)
    nlinarith
  have h_loc_13445 : Real.sqrt (d * m * h_loc_24168 + 1) ≤ x ^ 2 / 2 := sqrt_le_of_le_sq (by positivity) hR
  have hxS : x * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left hsS hx0.le
    nlinarith
  linarith

end ExtendedRiemannHypothesis_1.RealLogBounds_1

end
