module

public import P.ModularHeight_M44093

@[expose] public section

open UpperHalfPlane Complex

open scoped MatrixGroups

noncomputable section

namespace PolynomialMinor

private lemma one_le_eisenstein_norm {c d : ℤ} (h : c ≠ 0 ∨ d ≠ 0) :
    1 ≤ c ^ 2 - |c| * |d| + d ^ 2 := by
  have hpos : 0 < c ^ 2 + d ^ 2 := by
    rcases h with h | h
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg d]
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg c]
  have h2 : 0 < 2 * (c ^ 2 - |c| * |d| + d ^ 2) := by
    have e1 : |c| ^ 2 = c ^ 2 := sq_abs c
    have e2 : |d| ^ 2 = d ^ 2 := sq_abs d
    nlinarith [sq_nonneg (|c| - |d|)]
  omega

private lemma one_le_denom_norm_sq_on_domain {w : ℍ} (hw : w ∈ ModularGroup.fd)
    (g : SL(2, ℤ)) : 1 ≤ normSq (denom g w) := by
  have hcd : g 1 0 ≠ 0 ∨ g 1 1 ≠ 0 := by
    by_contra! h
    have hc := ModularGroup.bottom_row_coprime g
    rw [h.1, h.2] at hc
    exact not_isCoprime_zero_zero hc
  have hint := one_le_eisenstein_norm hcd
  set c : ℤ := g 1 0
  set d : ℤ := g 1 1
  have h_loc_17422 : (1 : ℝ) ≤ (c : ℝ) ^ 2 - |(c : ℝ)| * |(d : ℝ)| + (d : ℝ) ^ 2 := by
    exact_mod_cast hint
  have hN : 1 ≤ normSq (w : ℂ) := hw.1
  have twisted_real_part_cosine_bound : |w.re| ≤ 1 / 2 := hw.2
  have hden : normSq (denom g w) =
      (c : ℝ) ^ 2 * normSq (w : ℂ) + 2 * c * d * w.re + (d : ℝ) ^ 2 := by
    simp only [denom, normSq_apply]
    simp [c, d]
    ring
  have h_loc_4251 : -(|(c : ℝ)| * |(d : ℝ)|) ≤ 2 * c * d * w.re := by
    have h1 : |2 * (c : ℝ) * d * w.re| ≤ |(c : ℝ)| * |(d : ℝ)| := by
      rw [show 2 * (c : ℝ) * d * w.re = (c * d) * (2 * w.re) by ring, abs_mul, abs_mul,
        abs_mul]
      have : |(2 : ℝ)| * |w.re| ≤ 1 := by rw [abs_two]; linarith
      nlinarith [abs_nonneg (c : ℝ), abs_nonneg (d : ℝ),
        mul_nonneg (abs_nonneg (c : ℝ)) (abs_nonneg (d : ℝ))]
    linarith [neg_abs_le (2 * (c : ℝ) * d * w.re)]
  have nor_101 : (c : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * normSq (w : ℂ) :=
    le_mul_of_one_le_right (sq_nonneg _) hN
  rw [hden]
  linarith

private lemma im_smul_le_on_domain {w : ℍ} (hw : w ∈ ModularGroup.fd) (g : SL(2, ℤ)) :
    (g • w).im ≤ w.im := by
  rw [ModularGroup.im_smul_eq_div_normSq]
  exact div_le_self w.im_pos.le (one_le_denom_norm_sq_on_domain hw g)

theorem exists_maximal_imaginary_translate (τ : ℍ) : ∃ γ : SL(2, ℤ), (γ • τ).im = modular_height_1 τ := by
  obtain ⟨γ₀, h_loc_18427⟩ := ModularGroup.exists_smul_mem_fd τ
  have hle : ∀ γ : SL(2, ℤ), (γ • τ).im ≤ (γ₀ • τ).im := fun γ => by
    have := im_smul_le_on_domain h_loc_18427 (γ * γ₀⁻¹)
    rwa [mul_smul, inv_smul_smul] at this
  exact ⟨γ₀, le_antisymm (le_ciSup ⟨_, Set.forall_mem_range.2 hle⟩ γ₀) (ciSup_le hle)⟩

end PolynomialMinor
