module
public import P.HasDerivAtModularJ_M27299

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma analytic_at_eisenstein_four (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => ModularForm.E₄ (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo ModularForm.E₄)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

private lemma analytic_at_eisenstein_six (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => ModularForm.E₆ (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo ModularForm.E₆)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

private lemma analytic_at_modular_discriminant_2 (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => ModularForm.discriminant (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.mp (CuspFormClass.holo CuspForm.discriminant)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

private lemma analytic_order_sub_eq_one {g : ℂ → ℂ} {x c : ℂ} (hg : AnalyticAt ℂ g x)
    (hd : HasDerivAt g c x) (hc : c ≠ 0) : analyticOrderAt (fun z => g z - g x) x = 1 :=
  hg.analyticOrderAt_sub_eq_one_of_deriv_ne_zero (hd.deriv ▸ hc)

theorem analytic_valuation_bound_1 : valuation_bound_condition_7 := by
  intro τ₀
  have hΔ : ModularForm.discriminant τ₀ ≠ 0 := ModularForm.discriminant_ne_zero τ₀
  have h_loc_24839 := (analytic_at_modular_discriminant_2 τ₀).inv (ModularForm.discriminant_ne_zero _)
  have hinv :
      analyticOrderAt (fun z : ℂ => ModularForm.discriminant (ofComplex z))⁻¹ (τ₀ : ℂ) = 0 :=
    h_loc_24839.analyticOrderAt_eq_zero.2 (by simp [ModularForm.discriminant_ne_zero])
  split_ifs with h0 h1
  · have submodule_criterion_eq : ModularForm.E₄ τ₀ = 0 := by
      simpa [modular_discriminant, hΔ] using h0
    have h_le_8454 : ModularForm.E₆ τ₀ ≠ 0 := by
      intro abv_100
      apply hΔ
      rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, submodule_criterion_eq, abv_100]
      ring
    have h_loc_24996 : (fun z : ℂ => modular_discriminant (ofComplex z) - modular_discriminant τ₀) =
        (fun z : ℂ => ModularForm.E₄ (ofComplex z)) ^ 3 *
          (fun z : ℂ => ModularForm.discriminant (ofComplex z))⁻¹ := by
      funext z
      rw [h0]
      simp only [sub_zero, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, modular_discriminant, div_eq_mul_inv]
    have h4 : analyticOrderAt (fun z : ℂ => ModularForm.E₄ (ofComplex z)) (τ₀ : ℂ) = 1 := by
      have := analytic_order_sub_eq_one (analytic_at_eisenstein_four τ₀) (has_deriv_at_eisenstein_four_zero submodule_criterion_eq)
        (by simp [h_le_8454, Real.pi_ne_zero, Complex.I_ne_zero])
      simpa [ofComplex_apply, submodule_criterion_eq] using this
    rw [h_loc_24996, analyticOrderAt_mul ((analytic_at_eisenstein_four τ₀).pow 3) h_loc_24839,
      analyticOrderAt_pow (analytic_at_eisenstein_four τ₀), h4, hinv]
    norm_num
  · have submodule_criterion_eq : ModularForm.E₄ τ₀ ≠ 0 := fun h => h0 (by simp [modular_discriminant, h])
    have h_le_8454 : ModularForm.E₆ τ₀ = 0 := by
      have h := j_sub_exceptional_value τ₀
      rw [h1, sub_self, eq_comm, div_eq_zero_iff] at h
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (h.resolve_right hΔ)
    have h_loc_24996 : (fun z : ℂ => modular_discriminant (ofComplex z) - modular_discriminant τ₀) =
        (fun z : ℂ => ModularForm.E₆ (ofComplex z)) ^ 2 *
          (fun z : ℂ => ModularForm.discriminant (ofComplex z))⁻¹ := by
      funext z
      rw [h1, j_sub_exceptional_value]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, div_eq_mul_inv]
    have abv_100 : analyticOrderAt (fun z : ℂ => ModularForm.E₆ (ofComplex z)) (τ₀ : ℂ) = 1 := by
      have := analytic_order_sub_eq_one (analytic_at_eisenstein_six τ₀) (has_deriv_at_eisenstein_six_zero h_le_8454)
        (by simp [submodule_criterion_eq, Real.pi_ne_zero, Complex.I_ne_zero])
      simpa [ofComplex_apply, h_le_8454] using this
    rw [h_loc_24996, analyticOrderAt_mul ((analytic_at_eisenstein_six τ₀).pow 2) h_loc_24839,
      analyticOrderAt_pow (analytic_at_eisenstein_six τ₀), abv_100, hinv]
    norm_num
  · have submodule_criterion_eq : ModularForm.E₄ τ₀ ≠ 0 := fun h => h0 (by simp [modular_discriminant, h])
    have h_le_8454 : ModularForm.E₆ τ₀ ≠ 0 := by
      intro h
      apply h1
      have h' := j_sub_exceptional_value τ₀
      rw [h] at h'
      simpa [sub_eq_zero] using h'
    have hj : AnalyticAt ℂ (fun z : ℂ => modular_discriminant (ofComplex z)) τ₀ :=
      ((analytic_at_eisenstein_four τ₀).pow 3).div (analytic_at_modular_discriminant_2 τ₀)
        (ModularForm.discriminant_ne_zero _)
    have := analytic_order_sub_eq_one hj (has_deriv_at_modular_j τ₀)
      (by simp [submodule_criterion_eq, h_le_8454, hΔ, Real.pi_ne_zero, Complex.I_ne_zero])
    simpa [ofComplex_apply] using this

end Corollaries_1
