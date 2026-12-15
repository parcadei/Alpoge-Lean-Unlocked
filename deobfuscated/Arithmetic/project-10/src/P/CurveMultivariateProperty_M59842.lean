module
public import P.GaloisApproximationBound_M15497

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma gamma_zero_has_period_one (N : ℕ) :
    (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp

private lemma has_sum_fourier_coefficients {N : ℕ} (f : CuspForm (Gamma0 N) 2) (a : ℕ → ℤ)
    (hf : has_fourier_coefficients f a) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (a m : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ m) (f τ) := by
  have h1 := gamma_zero_has_period_one N
  have : Fact (IsCusp OnePoint.infty (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  have hf' : ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ) := hf
  simpa [hf'] using ModularForm.hasSum_qExpansion f one_pos h1 τ

private lemma eq_of_fourier_coefficients {M N : ℕ} (f : CuspForm (Gamma0 M) 2)
    (g : CuspForm (Gamma0 N) 2) (a : ℕ → ℤ) (hf : has_fourier_coefficients f a) (hg : has_fourier_coefficients g a) (τ : ℍ) :
    f τ = g τ :=
  (has_sum_fourier_coefficients f a hf τ).unique (has_sum_fourier_coefficients g a hg τ)

private lemma modular_matrix_mem_gamma_zero (N : ℕ) : modular_matrix_2 N ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp [modular_matrix_2]

private lemma invariant_under_negative_fractional_translation {M p : ℕ} (hM : 1 ≤ M) (h_loc_18412 : p ∣ M)
    (f : CuspForm (Gamma0 M) 2) (hfr : cusp_form_condition f)
    (hinv : ∀ τ : ℍ, f (modular_matrix_2 (M / p) • τ) =
      denom (modular_matrix_2 (M / p)) τ ^ (2 : ℤ) * f τ) (τ : ℍ) :
    f ((-(1 / p : ℝ)) +ᵥ τ) = f τ := by
  obtain ⟨w, hw⟩ := hfr
  set c := M / p with hc
  have h_loc_24419 : (M : ℂ) = p * c := by
    rw [hc]; exact_mod_cast (Nat.mul_div_cancel' h_loc_18412).symm
  have hp0 : (p : ℂ) ≠ 0 := by
    rintro h
    have : p = 0 := by exact_mod_cast h
    subst this
    simp at h_loc_18412
    omega
  have first_period_eq : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hz : (τ : ℂ) ≠ 0 := τ.ne_zero
  have h_loc_5860 : 0 < ((M : ℂ) * τ).im := by
    simpa using mul_pos (by exact_mod_cast (by omega : 0 < M)) τ.im_pos
  have hu : 0 < (-((M : ℂ) * τ))⁻¹.im := by
    rw [Complex.inv_im, Complex.neg_im, neg_neg]
    exact div_pos h_loc_5860 (Complex.normSq_pos.mpr (neg_ne_zero.mpr (by
      intro h; rw [h] at h_loc_5860; simp at h_loc_5860)))
  set u : ℍ := UpperHalfPlane.mk _ hu
  have h_loc_19988 : (u : ℂ) = (-((M : ℂ) * τ))⁻¹ := rfl
  have hden : denom (modular_matrix_2 c) u = c * u + 1 := by
    have h1 : (modular_matrix_2 c : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = c := by simp [modular_matrix_2]
    have h2 : (modular_matrix_2 c : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by simp [modular_matrix_2]
    simp [denom, h1, h2]
  have h_ne_zero_861 : (c : ℂ) * u + 1 ≠ 0 := hden ▸ denom_ne_zero _ u
  have h_lt_1224 : ((modular_matrix_2 c • u : ℍ) : ℂ) = u / (c * u + 1) := by
    rw [coe_specialLinearGroup_apply]
    simp [modular_matrix_2]
  set v : ℍ := (-(1 / p : ℝ)) +ᵥ τ with h_arg_12360
  have h_loc_16111 : (v : ℂ) = τ - 1 / p := by
    rw [h_arg_12360, coe_vadd]; push_cast; ring
  have height_cons_one_le_sum : (v : ℂ) ≠ 0 := v.ne_zero
  have h_loc_7099 : ((c : ℂ) * u + 1) * τ = v := by
    rw [h_loc_16111, h_loc_19988]
    field_simp
    rw [h_loc_24419]
    field_simp
    ring
  have constraint_indicator_product : f u = (w : ℤ) * M * (τ : ℂ) ^ 2 * f τ := hw τ u (by
    rw [h_loc_19988]; field_simp)
  have joint_observable_filtration : f (modular_matrix_2 c • u) = (w : ℤ) * M * (v : ℂ) ^ 2 * f v := hw v _ (by
    rw [h_lt_1224, ← h_loc_7099]
    calc (M : ℂ) * (((c : ℂ) * u + 1) * τ) * (u / ((c : ℂ) * u + 1)) = M * τ * u := by
          field_simp
      _ = -1 := by rw [h_loc_19988]; field_simp)
  have S : f (modular_matrix_2 c • u) = ((c : ℂ) * u + 1) ^ 2 * f u := by
    rw [hinv u, hden]; norm_cast
  have hw0 : ((w : ℤ) : ℂ) ≠ 0 := by exact_mod_cast w.ne_zero
  have key : ((w : ℤ) * M * (v : ℂ) ^ 2) * f v = ((w : ℤ) * M * (v : ℂ) ^ 2) * f τ := by
    rw [← joint_observable_filtration, S, constraint_indicator_product, ← h_loc_7099]; ring
  exact mul_left_cancel₀ (by simp [hw0, first_period_eq, height_cons_one_le_sum]) key

theorem curve_multivariate_property : weierstrass_uniformity := by
  intro M f a hM period_pairing_add_left_1 harnack_imaginary_part hfr
  refine ⟨hM, ⟨f, period_pairing_add_left_1⟩, fun p hp h_loc_18412 ⟨g, hga⟩ ↦ ?_⟩
  have hinv : ∀ τ : ℍ, f (modular_matrix_2 (M / p) • τ) =
      denom (modular_matrix_2 (M / p)) τ ^ (2 : ℤ) * f τ := fun τ ↦ by
    rw [eq_of_fourier_coefficients f g a period_pairing_add_left_1 hga, eq_of_fourier_coefficients f g a period_pairing_add_left_1 hga]
    exact SlashInvariantForm.slash_action_eqn_SL'' g (modular_matrix_mem_gamma_zero _) τ
  have hper : ∀ τ : ℍ, f ((1 / p : ℝ) +ᵥ τ) = f τ := fun τ ↦ by
    have := invariant_under_negative_fractional_translation hM h_loc_18412 f hfr hinv ((1 / p : ℝ) +ᵥ τ)
    rw [vadd_vadd, neg_add_cancel, zero_vadd] at this
    exact this.symm
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p) with hζ
  have hq : ∀ τ : ℍ, Function.Periodic.qParam 1 ((((1 / p : ℝ) +ᵥ τ : ℍ)) : ℂ) =
      ζ * Function.Periodic.qParam 1 (τ : ℂ) := fun τ ↦ by
    rw [coe_vadd, hζ, Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsum : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ ((a m : ℂ) * ζ ^ m) •
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (f τ) := fun τ ↦ by
    have := has_sum_fourier_coefficients f a period_pairing_add_left_1 ((1 / p : ℝ) +ᵥ τ)
    rw [hper, hq] at this
    convert this using 2 with m
    rw [smul_eq_mul, mul_pow]
    ring
  have h1 := ModularFormClass.qExpansion_coeff_unique one_pos
    (gamma_zero_has_period_one M) hsum 1
  rw [period_pairing_add_left_1 1, pow_one] at h1
  have hζ1 : ζ = 1 := by
    have ha : (a 1 : ℂ) ≠ 0 := by exact_mod_cast harnack_imaginary_part
    exact mul_left_cancel₀ ha (h1.trans (mul_one _).symm)
  exact (Complex.isPrimitiveRoot_exp p hp.ne_zero).ne_one hp.one_lt hζ1

end Corollaries_1
