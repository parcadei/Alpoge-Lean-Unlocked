module
public import P.RelativeDegreeBound_M24373

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.ArchimedeanEmbeddings

namespace period_ratio_lattice_norm_bounds

open Complex

private lemma one_le_binary_quadratic_form (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) : (1 : ℤ) ≤ a ^ 2 - |a * b| + b ^ 2 := by
  have h0 : 0 < a ^ 2 - |a * b| + b ^ 2 := by
    rw [abs_mul]
    rcases h with h | h
    · have := abs_pos.mpr h
      nlinarith [abs_nonneg b, sq_abs a, sq_abs b]
    · have := abs_pos.mpr h
      nlinarith [abs_nonneg a, sq_abs a, sq_abs b]
  omega

theorem intermediate_field_condition_119 : period_ratio_lattice_norm_bounds := by
  intro Λ l M finset_spec ν₁ h_loc_10644 hl hτ h0 h1 hν
  obtain ⟨hle, twisted_real_part_cosine_bound⟩ := h_loc_10644
  set τ := Λ.ω₂ / Λ.ω₁ with h_arg_5288
  have hω : Λ.ω₁ ≠ 0 := by
    intro h
    have := Λ.indep.ne_zero 0
    simp [h] at this
  have hτ1 : 1 ≤ ‖τ‖ := by
    rw [h_arg_5288, norm_div, le_div_iff₀ (norm_pos_iff.mpr hω)]
    simpa using hle
  set x := τ.re
  set y := τ.im
  have hnorm : ‖τ‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hx : |x| ≤ 1 / 2 := twisted_real_part_cosine_bound
  have hy2 : 3 / 4 ≤ y ^ 2 := by
    have : x ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg x, sq_abs x]
    nlinarith
  have uniform_points_of_field_descent : |y| ≤ l := le_trans (Complex.abs_im_le_norm τ) hτ
  have wed_100 : ‖(finset_spec : ℂ) + ν₁ * τ‖ ^ 2 = (finset_spec + ν₁ * x) ^ 2 + (ν₁ * y) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, intCast_re, mul_re, intCast_im, zero_mul, sub_zero, add_im, mul_im,
      zero_add]
    ring
  have complex_function_pairing := one_le_binary_quadratic_form finset_spec ν₁ hν
  have h_loc_6303 : (1 : ℝ) ≤ (finset_spec : ℝ) ^ 2 - |(finset_spec : ℝ) * ν₁| + (ν₁ : ℝ) ^ 2 := by exact_mod_cast complex_function_pairing
  have h_loc_4251 : -|(finset_spec : ℝ) * ν₁| ≤ 2 * (finset_spec * ν₁ * x) := by
    have : |2 * ((finset_spec : ℝ) * ν₁ * x)| ≤ |(finset_spec : ℝ) * ν₁| := by
      rw [abs_mul, abs_mul, abs_two]
      nlinarith [abs_nonneg ((finset_spec : ℝ) * ν₁)]
    linarith [neg_abs_le (2 * ((finset_spec : ℝ) * ν₁ * x))]
  have hxy : 1 ≤ x ^ 2 + y ^ 2 := by nlinarith
  have hsq : 1 ≤ ‖(finset_spec : ℂ) + ν₁ * τ‖ ^ 2 := by
    rw [wed_100]
    nlinarith [mul_le_mul_of_nonneg_left hxy (sq_nonneg (ν₁ : ℝ))]
  refine ⟨?_, ?_⟩
  · by_contra hc
    push Not at hc
    nlinarith [norm_nonneg ((finset_spec : ℂ) + ν₁ * τ)]
  · rw [wed_100]
    have first_period_eq : |(finset_spec : ℝ)| ≤ M := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h0
    have hM1 : |(ν₁ : ℝ)| ≤ M := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h1
    have hA : |(finset_spec : ℝ) + ν₁ * x| ≤ 3 / 2 * M := by
      calc |(finset_spec : ℝ) + ν₁ * x| ≤ |(finset_spec : ℝ)| + |(ν₁ : ℝ)| * |x| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ M + M * (1 / 2) := by gcongr
        _ = 3 / 2 * M := by ring
    have hA2 : ((finset_spec : ℝ) + ν₁ * x) ^ 2 ≤ 9 / 4 * (M : ℝ) ^ 2 := by
      have := sq_abs ((finset_spec : ℝ) + ν₁ * x)
      nlinarith [abs_nonneg ((finset_spec : ℝ) + ν₁ * x)]
    have submodule_independence : ((ν₁ : ℝ) * y) ^ 2 ≤ (M : ℝ) ^ 2 * y ^ 2 := by
      rw [mul_pow]
      have : (ν₁ : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hM1 2
      exact mul_le_mul_of_nonneg_right this (sq_nonneg y)
    have h_loc_7969 : y ^ 2 ≤ l * |y| := by
      rw [← sq_abs]; nlinarith [abs_nonneg y]
    have hM2 : (0 : ℝ) ≤ (M : ℝ) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h_loc_7969 hM2, mul_le_mul_of_nonneg_left hy2 hM2]

end period_ratio_lattice_norm_bounds

end Corollaries_1.zilber_pink_conjecture_1.ArchimedeanEmbeddings
