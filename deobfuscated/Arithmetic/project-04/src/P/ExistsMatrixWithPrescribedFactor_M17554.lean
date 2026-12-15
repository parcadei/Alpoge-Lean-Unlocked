module
public import P.MatrixFactorNeZero_M33486

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {X X' : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ}

private lemma lattice_coefficients_unique {τ : ℍ} {a b a' b' : ℤ}
    (h : (a : ℂ) + b * τ = a' + b' * τ) : a = a' ∧ b = b' := by
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h
  have twisted_real_part_cosine_bound := congrArg Complex.re h
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, coe_re, coe_im, zero_mul, add_zero, zero_add, sub_zero] at has_fderiv_at_im_of_has_deriv_at twisted_real_part_cosine_bound
  have hb : (b : ℝ) = b' := mul_right_cancel₀ τ.im_pos.ne' has_fderiv_at_im_of_has_deriv_at
  have ha : (a : ℝ) = a' := by rw [hb] at twisted_real_part_cosine_bound; linarith
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

private lemma local_factor_denom_ne_zero (hX : PrescribedLocalFactors X τ₁ τ₂) : (X 1 0 : ℂ) * τ₁ + X 1 1 ≠ 0 := by
  intro h0
  obtain ⟨hd, hc⟩ := lattice_coefficients_unique (τ := τ₁) (a := X 1 1) (b := X 1 0) (a' := 0) (b' := 0)
    (by push_cast; linear_combination h0)
  have dif_105 := hX.1
  rw [Matrix.det_fin_two, hd, hc] at dif_105
  simp at dif_105

private lemma matrix_factor_eq_sub_mul (hX : PrescribedLocalFactors X τ₁ τ₂) :
    matrix_factor X τ₁ = X 0 0 - X 1 0 * τ₂ := by
  rw [matrix_factor, div_eq_iff (local_factor_denom_ne_zero hX), Matrix.det_fin_two]
  push_cast
  linear_combination (-(X 1 0 : ℂ)) * hX.2

private lemma matrix_factor_mul_tau_1 (hX : PrescribedLocalFactors X τ₁ τ₂) :
    matrix_factor X τ₁ * τ₁ = X 1 1 * τ₂ - X 0 1 := by
  rw [matrix_factor, div_mul_eq_mul_div, div_eq_iff (local_factor_denom_ne_zero hX),
    Matrix.det_fin_two]
  push_cast
  linear_combination (X 1 1 : ℂ) * hX.2

theorem exists_matrix_with_prescribed_factor {τ₁ τ₂ : ℍ} {β : ℂ}
    (hβ : β ∈ root_relation_subgroup (period_pair_of_tau τ₁) (period_pair_of_tau τ₂)) (h_ne_zero_1056 : β ≠ 0) :
    ∃ X, PrescribedLocalFactors X τ₁ τ₂ ∧ matrix_factor X τ₁ = β := by
  obtain ⟨m, n, h₁⟩ := PeriodPair.mem_lattice.1 (hβ 1 (period_pair_of_tau τ₁).ω₁_mem_lattice)
  obtain ⟨m', n', h₂⟩ := PeriodPair.mem_lattice.1 (hβ _ (period_pair_of_tau τ₁).ω₂_mem_lattice)
  simp only [period_pair_of_tau, mul_one] at h₁ h₂
  have dif_105 : ((n' : ℂ) - n * τ₁) * β = m * n' - m' * n := by
    linear_combination (-(n' : ℂ)) * h₁ + (n : ℂ) * h₂
  have h_loc_3012 : (m : ℂ) * τ₁ - m' = ((n' : ℂ) - n * τ₁) * τ₂ := by
    linear_combination (τ₁ : ℂ) * h₁ - h₂
  have hw : (n' : ℂ) - n * τ₁ ≠ 0 := by
    intro h0
    obtain ⟨hn', hn⟩ := lattice_coefficients_unique (τ := τ₁) (a := n') (b := -n) (a' := 0) (b' := 0)
      (by push_cast; linear_combination h0)
    have form_nonneg_of_mem : n = 0 := by omega
    subst form_nonneg_of_mem hn'
    obtain ⟨-, hm⟩ := lattice_coefficients_unique (τ := τ₁) (a := m') (b := 0) (a' := 0) (b' := m)
      (by push_cast at h₁ h₂ ⊢; linear_combination h₂ - (τ₁ : ℂ) * h₁)
    subst hm
    exact h_ne_zero_1056 (by rw [← h₁]; simp)
  have hpos : 0 < ((n' : ℝ) - n * τ₁.re) ^ 2 + (n * τ₁.im) ^ 2 := by
    have h := Complex.normSq_pos.2 hw
    rw [Complex.normSq_apply] at h
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, coe_re, coe_im, zero_mul, sub_zero, add_zero, zero_sub] at h
    nlinarith
  have h_loc_17422 : ((m : ℝ) * n' - m' * n) * τ₁.im =
      τ₂.im * (((n' : ℝ) - n * τ₁.re) ^ 2 + (n * τ₁.im) ^ 2) := by
    have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h_loc_3012
    have twisted_real_part_cosine_bound := congrArg Complex.re h_loc_3012
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, coe_re, coe_im, zero_mul, sub_zero, add_zero, zero_sub] at has_fderiv_at_im_of_has_deriv_at twisted_real_part_cosine_bound
    linear_combination ((n' : ℝ) - n * τ₁.re) * has_fderiv_at_im_of_has_deriv_at + (n * τ₁.im) * twisted_real_part_cosine_bound
  have h_lt_871 : (0 : ℝ) < m * n' - m' * n :=
    pos_of_mul_pos_left (h_loc_17422 ▸ mul_pos τ₂.im_pos hpos) τ₁.im_pos.le
  refine ⟨!![m, -m'; -n, n'], ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.det_fin_two_of]
    have : (0 : ℤ) < m * n' - m' * n := by exact_mod_cast h_lt_871
    linarith
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    linear_combination h_loc_3012
  · rw [matrix_factor, div_eq_iff, Matrix.det_fin_two_of]
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      linear_combination -dif_105
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      contrapose! hw
      linear_combination hw

theorem matrix_factor_injective {X X' : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (hX : PrescribedLocalFactors X τ₁ τ₂)
    (hX' : PrescribedLocalFactors X' τ₁ τ₂) (h : matrix_factor X τ₁ = matrix_factor X' τ₁) : X = X' := by
  have h₁ : (X 0 0 : ℂ) - X 1 0 * τ₂ = X' 0 0 - X' 1 0 * τ₂ := by
    rw [← matrix_factor_eq_sub_mul hX, ← matrix_factor_eq_sub_mul hX', h]
  have h₂ : (X 1 1 : ℂ) * τ₂ - X 0 1 = X' 1 1 * τ₂ - X' 0 1 := by
    rw [← matrix_factor_mul_tau_1 hX, ← matrix_factor_mul_tau_1 hX', h]
  obtain ⟨ha, hc⟩ := lattice_coefficients_unique (τ := τ₂) (a := X 0 0) (b := -X 1 0) (a' := X' 0 0)
    (b' := -X' 1 0) (by push_cast; linear_combination h₁)
  obtain ⟨hb, hd⟩ := lattice_coefficients_unique (τ := τ₂) (a := -X 0 1) (b := X 1 1) (a' := -X' 0 1)
    (b' := X' 1 1) (by push_cast; linear_combination h₂)
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · simpa using hb
  · simpa using hc
  · exact hd

end Corollaries_1.SubspaceDegree
