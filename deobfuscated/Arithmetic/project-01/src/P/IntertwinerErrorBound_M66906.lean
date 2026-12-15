import P.Space_M11240

noncomputable section

open MeasureTheory Complex ComplexConjugate
open scoped ContDiff

namespace w_arith.Hyperbolic_1.CompactSupportIntegration

open w_arith.Hyperbolic_1

variable {n : ℕ}

theorem intertwiner_error_bound {φ : Space_1 n → ℝ} {A G : Space_1 n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hA : ContDiff ℝ ∞ A) (h_loc_13737 : HasCompactSupport A) (hG : ContDiff ℝ ∞ G) (u : Space_1 n) :
    ∫ y, (exists_real_invertible_intertwiner A y u - exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y u * A y) * conj (G y) * (Real.exp (-φ y) : ℂ) =
      -∫ y, A y * conj (directional_derivative G y u) * (Real.exp (-φ y) : ℂ) := by
  set W : Space_1 n → ℂ := fun y => ((Real.exp (-φ y) : ℝ) : ℂ) with hW
  set F : Space_1 n → ℂ := fun y => A y * W y with hF
  set g : Space_1 n → ℂ := fun y => conjCLE (G y) with hg
  have h_diff_31 : ∀ y, HasFDerivAt φ (fderiv ℝ φ y) y := fun y =>
    (hφ.differentiable (by simp) y).hasFDerivAt
  have h_loc_9690 : ∀ y, HasFDerivAt W (ofRealCLM.comp (Real.exp (-φ y) • -(fderiv ℝ φ y))) y := fun y =>
    ofRealCLM.hasFDerivAt.comp y ((h_diff_31 y).neg.exp)
  have h_loc_8034 : ∀ y, HasFDerivAt A (fderiv ℝ A y) y := fun y =>
    (hA.differentiable (by simp) y).hasFDerivAt
  have h_loc_577 : ∀ y, HasFDerivAt F (A y • ofRealCLM.comp (Real.exp (-φ y) • -(fderiv ℝ φ y)) +
      W y • fderiv ℝ A y) y := fun y => (h_loc_8034 y).mul (h_loc_9690 y)
  have hgh : ∀ y, HasFDerivAt g ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ G y)) y := fun y =>
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp y ((hG.differentiable (by simp) y).hasFDerivAt)
  have hφc : ∀ y v, fderiv ℝ (fun z => (φ z : ℂ)) y v = (fderiv ℝ φ y v : ℂ) := fun y v => by
    have h : HasFDerivAt (fun z => (φ z : ℂ)) (ofRealCLM.comp (fderiv ℝ φ y)) y :=
      ofRealCLM.hasFDerivAt.comp y (h_diff_31 y)
    rw [h.fderiv]; rfl
  have h_loc_10630 : ∀ y v, fderiv ℝ F y v = fderiv ℝ A y v * W y - A y * (fderiv ℝ φ y v : ℂ) * W y := by
    intro y v; rw [(h_loc_577 y).fderiv]; simp [hW]; ring
  have con_105 : ∀ y v, fderiv ℝ g y v = conj (fderiv ℝ G y v) := by
    intro y v; rw [(hgh y).fderiv]; simp
  have h_loc_999 : ContDiff ℝ ∞ W := ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hφ.neg)
  have h_diff_80 : ContDiff ℝ ∞ F := hA.mul h_loc_999
  have hgd : ContDiff ℝ ∞ g := (conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hG
  have hFc : HasCompactSupport F := h_loc_13737.mul_right
  have h_cont_7 : Continuous (fderiv ℝ F) := h_diff_80.continuous_fderiv (by simp)
  have h_cont_32 : Continuous (fderiv ℝ g) := hgd.continuous_fderiv (by simp)
  have h_loc_12709 : ∀ v, ∫ y, F y * fderiv ℝ g y v = -∫ y, fderiv ℝ F y v * g y := fun v =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((h_cont_7.clm_apply continuous_const).mul hgd.continuous).integrable_of_hasCompactSupport
        ((hFc.fderiv_apply (𝕜 := ℝ) v).mul_right))
      ((h_diff_80.continuous.mul (h_cont_32.clm_apply continuous_const)).integrable_of_hasCompactSupport
        hFc.mul_right)
      ((h_diff_80.continuous.mul hgd.continuous).integrable_of_hasCompactSupport hFc.mul_right)
      (fun x _ => (h_loc_577 x).differentiableAt) (fun x _ => (hgh x).differentiableAt)
  have e1 : ∀ y, (exists_real_invertible_intertwiner A y u - exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y u * A y) * conj (G y) * ((Real.exp (-φ y) : ℝ) : ℂ) =
      (fderiv ℝ F y u * g y - I * (fderiv ℝ F y (I • u) * g y)) / 2 := by
    intro y; simp only [exists_real_invertible_intertwiner, hφc, h_loc_10630, hg, hW, conjCLE_apply]; ring
  have e2 : ∀ y, A y * conj (directional_derivative G y u) * ((Real.exp (-φ y) : ℝ) : ℂ) =
      (F y * fderiv ℝ g y u - I * (F y * fderiv ℝ g y (I • u))) / 2 := by
    intro y; simp only [directional_derivative, con_105, hF, hW, map_div₀, map_add, map_mul, conj_I, map_ofNat]; ring
  have ist_101 : ∀ v, Integrable (fun y => fderiv ℝ F y v * g y) :=  fun v =>
    ((h_cont_7.clm_apply continuous_const).mul hgd.continuous).integrable_of_hasCompactSupport
        ((hFc.fderiv_apply (𝕜 := ℝ) v).mul_right)
  have ite_101 : ∀ v, Integrable (fun y => F y * fderiv ℝ g y v) := fun v =>
    (h_diff_80.continuous.mul (h_cont_32.clm_apply continuous_const)).integrable_of_hasCompactSupport
        hFc.mul_right
  simp_rw [e1, e2]
  rw [integral_div, integral_div, integral_sub (ist_101 u) ((ist_101 _).const_mul I),
    integral_sub (ite_101 u) ((ite_101 _).const_mul I), integral_const_mul, integral_const_mul, h_loc_12709, h_loc_12709]
  ring

end w_arith.Hyperbolic_1.CompactSupportIntegration
