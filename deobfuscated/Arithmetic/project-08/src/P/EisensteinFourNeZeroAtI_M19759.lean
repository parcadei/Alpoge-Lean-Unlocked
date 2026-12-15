module
public import P.ScaledPeriodGTwoEqEisenstein_M84541
public import P.ModularDiscriminantRhoEqZero_M94054
public import P.PrimeComplexSubring_M07643

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane

theorem eisenstein_six_at_i_eq_zero_1 : ModularForm.E₆ UpperHalfPlane.I = 0 := by
  have h := j_sub_exceptional_value UpperHalfPlane.I
  rw [modular_discriminant_at_i, sub_self, eq_comm, div_eq_zero_iff] at h
  rcases h with h | h
  · exact pow_eq_zero_iff (two_ne_zero) |>.mp h
  · exact absurd h (ModularForm.discriminant_ne_zero _)

theorem eisenstein_four_ne_zero_at_i : ModularForm.E₄ UpperHalfPlane.I ≠ 0 := by
  intro h
  have h1 := modular_discriminant_at_i
  rw [modular_discriminant, h] at h1
  norm_num at h1

theorem special_curve_not_admissible : ¬ weierstrass_curve_condition_1 (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ) := by
  intro h
  set c : ℂ := (2 * (Real.pi : ℂ)) ^ 4 * ModularForm.E₄ UpperHalfPlane.I / 48 with hc
  have hc0 : c ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hc]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hpi)) eisenstein_four_ne_zero_at_i)
      (by norm_num)
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 4)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact hc0 (by simpa using hμ.symm)
  set L := period_pair_of_scale UpperHalfPlane.I μ hμ0 with hL
  have hper : is_period_pair
      ((⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).map (algebraMap ℚ ℂ)) L := by
    refine ⟨?_, ?_⟩
    · rw [hL, scaled_period_g_two_eq_eisenstein, WeierstrassCurve.map_c₄, hμ, hc]
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hE := eisenstein_four_ne_zero_at_i
      push_cast
      field_simp
      norm_num
    · rw [hL, scaled_period_g_three_eq_eisenstein, WeierstrassCurve.map_c₆, eisenstein_six_at_i_eq_zero_1]
      simp [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  have hmul : ∀ ω ∈ L.lattice, Complex.I * ω ∈ L.lattice := by
    intro ω hω
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
    refine PeriodPair.mem_lattice.mpr ⟨-n, m, ?_⟩
    have h1 : L.ω₁ = μ := rfl
    have h2 : L.ω₂ = μ * Complex.I := rfl
    rw [h1, h2]
    push_cast
    linear_combination -(n : ℂ) * μ * Complex.I_sq
  obtain ⟨n, hn⟩ := h (algebraMap ℚ ℂ) L hper Complex.I hmul
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im hn
  simp at has_fderiv_at_im_of_has_deriv_at

end Corollaries_1
