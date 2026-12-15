module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.PrimeMeasure_10

theorem modular_scale_estimate_1 {y b T β τ Θ : ℝ} {r c : ℕ} (hy : 1 ≤ y) (h_loc_8379 : Real.log y ≤ Θ) (hb : 100 ≤ b)
    (hlb : Real.log b ≤ Θ) (pol_110 : 1 ≤ T) (hle_123 : T ≤ b) (hr : (r : ℝ) ≤ Θ) (hΘ : 100 ≤ Θ)
    (scaled_root_bound : Θ ^ (c + 31) ≤ T ^ (1 / 1000 : ℝ)) (hβ : 0 < β) (h_lt_186 : b = β * T) (hτ : β⁻¹ ≤ τ) :
    ∃ q q' : ℕ, 0 < q ∧ 0 < q' ∧ (q' : ℝ) * 3 ^ r * (r + 1) * T ^ 10 ≤ q ∧ y * b ^ c ≤ q ∧
      Real.log q + Real.log q' ≤ T ^ (1 / 1000 : ℝ) ∧ Real.log q' ≤ 3 * Θ + 1 ∧ 10 * y * T ≤ τ * q' := by
  have adj_101 : 0 < T := by linarith
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by positivity
  have hy0 : y ≠ 0 := by positivity
  have h_le_3767 : 0 < Θ := by linarith
  have exc_100 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  set x' : ℝ := y * b ^ 2 with hx'
  have h_le_4004 : y ≤ x' := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hb1)
  have h_loc_19464 : 1 ≤ x' := hy.trans h_le_4004
  have h_mem_139 : x' ≤ (⌈x'⌉₊ : ℝ) := Nat.le_ceil _
  have h_loc_14699 : (⌈x'⌉₊ : ℝ) ≤ 2 * x' := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have h_loc_17531 : (1 : ℝ) ≤ ⌈x'⌉₊ := h_loc_19464.trans h_mem_139
  set X : ℝ := 3 ^ r * (r + 1) * T ^ 10 * b ^ c with h_mem_1673
  have h_le_3972 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
  have h_le_6257 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have h_ne_zero_1243 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ pol_110
  have hbc : (1 : ℝ) ≤ b ^ c := one_le_pow₀ hb1
  have h_loc_24386 : (1 : ℝ) ≤ 3 ^ r * (r + 1) * T ^ 10 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_le_3972 h_le_6257) h_ne_zero_1243
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le h_loc_24386 hbc
  have h_loc_2332 : 3 ^ r * (r + 1) * T ^ 10 ≤ X := le_mul_of_one_le_right (by linarith) hbc
  have h_le_6741 : b ^ c ≤ X := le_mul_of_one_le_left (by linarith) h_loc_24386
  set q' : ℕ := ⌈x'⌉₊ with h_lt_760
  have h_le_892 : (q' : ℝ) * X ≤ (⌈(q' : ℝ) * X⌉₊ : ℝ) := Nat.le_ceil _
  have h_loc_14381 : (1 : ℝ) ≤ (q' : ℝ) * X := one_le_mul_of_one_le_of_one_le h_loc_17531 hX1
  have h_le_5019 : (⌈(q' : ℝ) * X⌉₊ : ℝ) ≤ 2 * ((q' : ℝ) * X) :=
    (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  set q : ℕ := ⌈(q' : ℝ) * X⌉₊ with h_loc_3709
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := h_loc_14381.trans h_le_892
  have h_loc_5769 : Real.log q' ≤ 3 * Θ + 1 := by
    calc Real.log q' ≤ Real.log (2 * x') := Real.log_le_log (by linarith) h_loc_14699
      _ = Real.log 2 + (Real.log y + 2 * Real.log b) := by
          rw [hx', Real.log_mul (by norm_num) (mul_ne_zero hy0 (pow_ne_zero _ analytic_polynomial_condition_of_special_linear)),
            Real.log_mul hy0 (pow_ne_zero _ analytic_polynomial_condition_of_special_linear), Real.log_pow]
          push_cast
          ring
      _ ≤ 3 * Θ + 1 := by linarith
  have h_le_4030 : 0 ≤ Real.log q' := Real.log_nonneg h_loc_17531
  have h_diff_62 : Real.log X ≤ (c + 13) * Θ := by
    have h_loc_12444 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    have hlr : Real.log ((r : ℝ) + 1) ≤ r := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < r + 1); linarith
    have h_loc_4601 : Real.log T ≤ Θ := (Real.log_le_log adj_101 hle_123).trans hlb
    have e : Real.log X = r * Real.log 3 + Real.log ((r : ℝ) + 1) + 10 * Real.log T + c * Real.log b := by
      have h3 : (3 : ℝ) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
      have hr0 : (r : ℝ) + 1 ≠ 0 := by positivity
      have hT' : T ^ 10 ≠ 0 := pow_ne_zero _ adj_101.ne'
      rw [h_mem_1673, Real.log_mul (mul_ne_zero (mul_ne_zero h3 hr0) hT') (pow_ne_zero _ analytic_polynomial_condition_of_special_linear),
        Real.log_mul (mul_ne_zero h3 hr0) hT', Real.log_mul h3 hr0, Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      ring
    have h1 : (r : ℝ) * Real.log 3 ≤ r * 2 := mul_le_mul_of_nonneg_left h_loc_12444 (Nat.cast_nonneg _)
    have h2 : (c : ℝ) * Real.log b ≤ c * Θ := mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg _)
    rw [e]
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    nlinarith
  have hlq : Real.log q ≤ (c + 18) * Θ := by
    calc Real.log q ≤ Real.log (2 * ((q' : ℝ) * X)) := Real.log_le_log (by linarith) h_le_5019
      _ = Real.log 2 + Real.log q' + Real.log X := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity)]
          ring
      _ ≤ (c + 18) * Θ := by nlinarith
  refine ⟨q, q', by exact_mod_cast (show (0 : ℝ) < q by linarith), by exact_mod_cast (show (0 : ℝ) < q' by linarith),
    ?_, ?_, ?_, h_loc_5769, ?_⟩
  · calc (q' : ℝ) * 3 ^ r * (r + 1) * T ^ 10 = (q' : ℝ) * (3 ^ r * (r + 1) * T ^ 10) := by ring
      _ ≤ (q' : ℝ) * X := mul_le_mul_of_nonneg_left h_loc_2332 (by linarith)
      _ ≤ q := h_le_892
  · calc y * b ^ c ≤ (q' : ℝ) * X :=
          mul_le_mul (h_le_4004.trans h_mem_139) h_le_6741 (by positivity) (by linarith)
      _ ≤ q := h_le_892
  · have hb2 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) (c + 30)
    have h2p : (2 : ℝ) ^ (c + 30) ≤ Θ ^ (c + 30) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have hk : ((c : ℝ) + 30) * Θ ≤ Θ ^ (c + 31) := by
      rw [pow_succ]
      norm_num at hb2
      exact mul_le_mul_of_nonneg_right (by linarith) h_le_3767.le
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    nlinarith
  · have e : β⁻¹ * x' = y * b * T := by rw [hx', h_lt_186]; field_simp
    calc 10 * y * T = y * T * 10 := by ring
      _ ≤ y * T * b := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = β⁻¹ * x' := by rw [e]; ring
      _ ≤ β⁻¹ * q' := mul_le_mul_of_nonneg_left h_mem_139 (inv_nonneg.2 hβ.le)
      _ ≤ τ * q' := mul_le_mul_of_nonneg_right hτ (by linarith)

end ExtendedRiemannHypothesis_1.Full_1.PrimeMeasure_10
