module
public import P.ExistsQuadraticValueNotSquare_M18284
public import P.TripleIndicesEqHeckeRepresentatives_M38910
public import P.PeriodPairOfScale_M97211

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane

theorem modular_value_integral_of_lattice_endomorphism {τ : ℍ} {μ : ℂ} (hμ : μ ≠ 0) {α : ℂ}
    (hα : ∀ n : ℤ, α ≠ n)
    (h : ∀ ω ∈ (period_pair_of_scale τ μ hμ).lattice, α * ω ∈ (period_pair_of_scale τ μ hμ).lattice) :
    IsIntegral ℤ (modular_discriminant τ) := by
  obtain ⟨p, q, hpq⟩ := PeriodPair.mem_lattice.mp (h _ (period_pair_of_scale τ μ hμ).ω₁_mem_lattice)
  obtain ⟨r, s, hrs⟩ := PeriodPair.mem_lattice.mp (h _ (period_pair_of_scale τ μ hμ).ω₂_mem_lattice)
  simp only [period_pair_of_scale] at hpq hrs
  have h_loc_8669 : α = p + q * τ := mul_right_cancel₀ hμ (by linear_combination -hpq)
  have h_loc_20932 : α * τ = r + s * τ := mul_left_cancel₀ hμ (by linear_combination -hrs)
  have hq : q ≠ 0 := by
    rintro rfl
    exact hα p (by simpa using h_loc_8669)
  have h_loc_13741 : (q : ℂ) * τ ^ 2 + (p - s) * τ - r = 0 := by
    rw [h_loc_8669] at h_loc_20932
    linear_combination h_loc_20932
  have hdisc : (p + s) ^ 2 < 4 * (p * s - q * r) := by
    have hy := τ.im_pos
    have twisted_real_part_cosine_bound : (q : ℝ) * (τ.re * τ.re - τ.im * τ.im) + (p - s) * τ.re - r = 0 := by
      simpa [pow_two] using congrArg Complex.re h_loc_13741
    have has_fderiv_at_im_of_has_deriv_at : (q : ℝ) * (τ.re * τ.im + τ.im * τ.re) + (p - s) * τ.im = 0 := by
      simpa [pow_two] using congrArg Complex.im h_loc_13741
    have hx : 2 * (q : ℝ) * τ.re + (p - s) = 0 := by
      have : τ.im * (2 * (q : ℝ) * τ.re + (p - s)) = 0 := by linear_combination has_fderiv_at_im_of_has_deriv_at
      exact (mul_eq_zero.mp this).resolve_left hy.ne'
    have hlo_102 : ((p : ℝ) - s) ^ 2 + 4 * q * r + 4 * (q * τ.im) ^ 2 = 0 := by
      linear_combination (-4 * (q : ℝ)) * twisted_real_part_cosine_bound + (2 * (q : ℝ) * τ.re + (p - s)) * hx
    have hpos : 0 < ((q : ℝ) * τ.im) ^ 2 := by
      have : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
      positivity
    have hR : ((p : ℝ) + s) ^ 2 < 4 * (p * s - q * r) := by nlinarith
    exact_mod_cast hR
  obtain ⟨n, hn⟩ := exists_quadratic_value_not_square hdisc
  refine integral_matrix_property_1 !![s + n, r; q, p + n] ?_ τ ?_
  · rw [Matrix.det_fin_two_of]
    convert hn using 2
    ring
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_add]
    linear_combination -h_loc_13741

end Corollaries_1
