module
public import P.IsScalarMatrix_M39924
public import P.ScaledPeriodGTwoEqEisenstein_M84541
public import P.ModularDiscriminantRhoEqZero_M94054
public import P.EisensteinFourNeZeroAtI_M19759

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open Corollaries_1 AbcStatement_1 NumberField

private lemma eisenstein_four_at_rho_eq_zero : ModularForm.E₄ UpperHalfPlane.ρ = 0 := by
  have h := modular_discriminant_rho_eq_zero
  rw [modular_discriminant, div_eq_zero_iff] at h
  exact pow_eq_zero_iff three_ne_zero |>.mp (h.resolve_right (ModularForm.discriminant_ne_zero _))

private lemma eisenstein_six_rho_ne_zero : ModularForm.E₆ UpperHalfPlane.ρ ≠ 0 := by
  intro h
  have h1 := j_sub_exceptional_value UpperHalfPlane.ρ
  rw [modular_discriminant_rho_eq_zero, h] at h1
  norm_num at h1

theorem j_invariant_ne_zero {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F}
    (hΔ : W.Δ ≠ 0) (h : weierstrass_curve_condition_1 W) : jInv_1 W ≠ 0 := by
  intro hj
  have hc₄ : W.c₄ = 0 := by
    rw [jInv_1, div_eq_zero_iff] at hj
    exact pow_eq_zero_iff three_ne_zero |>.mp (hj.resolve_right hΔ)
  have h_loc_21644 : W.c₆ ≠ 0 := by
    intro abv_100
    have hrel := W.c_relation
    rw [hc₄, abv_100] at hrel
    have h0 : (1728 : F) * W.Δ = 0 := by simpa using hrel
    exact hΔ ((mul_eq_zero.mp h0).resolve_left (by norm_num))
  let σ : F →+* ℂ := Classical.arbitrary _
  have hσ : σ W.c₆ ≠ 0 := (map_ne_zero σ).mpr h_loc_21644
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set c : ℂ := (2 * (Real.pi : ℂ)) ^ 6 * ModularForm.E₆ UpperHalfPlane.ρ / σ W.c₆ with hc
  have hc0 : c ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hpi)) eisenstein_six_rho_ne_zero) hσ
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 6)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact hc0 (by simpa using hμ.symm)
  set L := period_pair_of_scale UpperHalfPlane.ρ μ hμ0 with hL
  have hper : is_period_pair (W.map σ) L := by
    refine ⟨?_, ?_⟩
    · rw [hL, scaled_period_g_two_eq_eisenstein, eisenstein_four_at_rho_eq_zero, WeierstrassCurve.map_c₄, hc₄, map_zero]
      simp
    · rw [hL, scaled_period_g_three_eq_eisenstein, WeierstrassCurve.map_c₆, hμ, hc]
      have hE := eisenstein_six_rho_ne_zero
      field_simp
  have hmul : ∀ ω ∈ L.lattice, (UpperHalfPlane.ρ : ℂ) * ω ∈ L.lattice := by
    intro ω hω
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
    refine PeriodPair.mem_lattice.mpr ⟨-n, m - n, ?_⟩
    have h1 : L.ω₁ = μ := rfl
    have h2 : L.ω₂ = μ * UpperHalfPlane.ρ := rfl
    rw [h1, h2]
    push_cast
    linear_combination (-(n : ℂ) * μ) * UpperHalfPlane.ρ_sq
  obtain ⟨k, hk⟩ := h σ L hper _ hmul
  have has_fderiv_at_im_of_has_deriv_at : (UpperHalfPlane.ρ : ℂ).im = 0 := by rw [hk]; simp
  exact UpperHalfPlane.ρ.im_pos.ne' has_fderiv_at_im_of_has_deriv_at

theorem j_invariant_ne_exceptional_value {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F}
    (hΔ : W.Δ ≠ 0) (h : weierstrass_curve_condition_1 W) : jInv_1 W ≠ 1728 := by
  intro hj
  rw [jInv_1, div_eq_iff hΔ] at hj
  have h_loc_21644 : W.c₆ = 0 := by
    have hrel := W.c_relation
    have h2 : W.c₆ ^ 2 = 0 := by linear_combination hj + hrel
    exact pow_eq_zero_iff two_ne_zero |>.mp h2
  have hc₄ : W.c₄ ≠ 0 := by
    intro h4
    rw [h4] at hj
    have h0 : (1728 : F) * W.Δ = 0 := by simpa using hj.symm
    exact hΔ ((mul_eq_zero.mp h0).resolve_left (by norm_num))
  let σ : F →+* ℂ := Classical.arbitrary _
  have hσ : σ W.c₄ ≠ 0 := (map_ne_zero σ).mpr hc₄
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set c : ℂ := (2 * (Real.pi : ℂ)) ^ 4 * ModularForm.E₄ UpperHalfPlane.I / σ W.c₄ with hc
  have hc0 : c ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hpi)) eisenstein_four_ne_zero_at_i) hσ
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 4)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact hc0 (by simpa using hμ.symm)
  set L := period_pair_of_scale UpperHalfPlane.I μ hμ0 with hL
  have hper : is_period_pair (W.map σ) L := by
    refine ⟨?_, ?_⟩
    · rw [hL, scaled_period_g_two_eq_eisenstein, WeierstrassCurve.map_c₄, hμ, hc]
      have hE := eisenstein_four_ne_zero_at_i
      field_simp
    · rw [hL, scaled_period_g_three_eq_eisenstein, eisenstein_six_at_i_eq_zero_1, WeierstrassCurve.map_c₆, h_loc_21644, map_zero]
      simp
  have hmul : ∀ ω ∈ L.lattice, Complex.I * ω ∈ L.lattice := by
    intro ω hω
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
    refine PeriodPair.mem_lattice.mpr ⟨-n, m, ?_⟩
    have h1 : L.ω₁ = μ := rfl
    have h2 : L.ω₂ = μ * Complex.I := rfl
    rw [h1, h2]
    push_cast
    linear_combination -(n : ℂ) * μ * Complex.I_sq
  obtain ⟨k, hk⟩ := h σ L hper Complex.I hmul
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im hk
  simp at has_fderiv_at_im_of_has_deriv_at

end Corollaries_1.SubspaceDegree
