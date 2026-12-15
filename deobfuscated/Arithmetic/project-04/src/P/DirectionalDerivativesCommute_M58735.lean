import P.Space_M11240

noncomputable section

open Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.ComplexSmoothness

open w_arith.Hyperbolic_1

variable {n : ℕ}

private lemma differentiable_fderiv_apply {B : Space_1 n → ℂ} (hB : ContDiff ℝ ∞ B) (w : Space_1 n) :
    Differentiable ℝ (fun z => fderiv ℝ B z w) :=
  ((hB.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).clm_apply (differentiable_const w)

private lemma fderiv_apply_const {B : Space_1 n → ℂ} (hB : ContDiff ℝ ∞ B) (y w a : Space_1 n) :
    fderiv ℝ (fun z => fderiv ℝ B z w) y a = fderiv ℝ (fderiv ℝ B) y a w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ B) y :=
    ((hB.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) y
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

private lemma fderiv_half_add_smul {f g : Space_1 n → ℂ} {y : Space_1 n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (c : ℂ) (a : Space_1 n) :
    fderiv ℝ (fun z => (f z + c * g z) / 2) y a = (fderiv ℝ f y a + c * fderiv ℝ g y a) / 2 := by
  have h : HasFDerivAt (fun z => (f z + c * g z) * 2⁻¹) _ y :=
    ((hf.hasFDerivAt.add (hg.hasFDerivAt.const_mul c)).mul_const ((2 : ℂ)⁻¹))
  simp only [div_eq_mul_inv]
  rw [h.fderiv]
  simp
  ring

private lemma fderiv_half_sub_smul {f g : Space_1 n → ℂ} {y : Space_1 n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (c : ℂ) (a : Space_1 n) :
    fderiv ℝ (fun z => (f z - c * g z) / 2) y a = (fderiv ℝ f y a - c * fderiv ℝ g y a) / 2 := by
  have h : HasFDerivAt (fun z => (f z - c * g z) * 2⁻¹) _ y :=
    ((hf.hasFDerivAt.sub (hg.hasFDerivAt.const_mul c)).mul_const ((2 : ℂ)⁻¹))
  simp only [div_eq_mul_inv]
  rw [h.fderiv]
  simp
  ring

private lemma directional_operator_differentiable {B : Space_1 n → ℂ} (hB : ContDiff ℝ ∞ B) (u : Space_1 n) :
    Differentiable ℝ (fun z => exists_real_invertible_intertwiner B z u) := by
  have h1 := differentiable_fderiv_apply hB u
  have h2 := differentiable_fderiv_apply hB (I • u)
  unfold exists_real_invertible_intertwiner
  fun_prop

private lemma differentiable_directional_derivative {B : Space_1 n → ℂ} (hB : ContDiff ℝ ∞ B) (v : Space_1 n) :
    Differentiable ℝ (fun z => directional_derivative B z v) := by
  have h1 := differentiable_fderiv_apply hB v
  have h2 := differentiable_fderiv_apply hB (I • v)
  unfold directional_derivative
  fun_prop

theorem directional_derivatives_commute_1 {B : Space_1 n → ℂ} (hB : ContDiff ℝ ∞ B) (y u v : Space_1 n) :
    directional_derivative (fun z => exists_real_invertible_intertwiner B z u) y v = exists_real_invertible_intertwiner (fun z => directional_derivative B z v) y u := by
  have hs := (hB.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
  have h1 := differentiable_fderiv_apply hB u y
  have h2 := differentiable_fderiv_apply hB (I • u) y
  have h3 := differentiable_fderiv_apply hB v y
  have h4 := differentiable_fderiv_apply hB (I • v) y
  simp only [directional_derivative, exists_real_invertible_intertwiner]
  rw [fderiv_half_sub_smul h1 h2, fderiv_half_sub_smul h1 h2, fderiv_half_add_smul h3 h4, fderiv_half_add_smul h3 h4]
  simp only [fderiv_apply_const hB]
  rw [hs v u, hs v (I • u), hs (I • v) u, hs (I • v) (I • u)]
  ring

theorem directional_derivative_twisted_difference {P B : Space_1 n → ℂ} (hP : ContDiff ℝ ∞ P) (hB : ContDiff ℝ ∞ B)
    (y u v : Space_1 n) :
    directional_derivative (fun z => exists_real_invertible_intertwiner B z u - exists_real_invertible_intertwiner P z u * B z) y v =
      exists_real_invertible_intertwiner (fun z => directional_derivative B z v) y u - exists_real_invertible_intertwiner P y u * directional_derivative B y v - directional_derivative (fun z => exists_real_invertible_intertwiner P z u) y v * B y := by
  have h_ne_zero_1238 := directional_operator_differentiable hB u y
  have h_loc_14659 := directional_operator_differentiable hP u y
  have h_le_2249 := (hB.differentiable (by simp)) y
  rw [← directional_derivatives_commute_1 hB]
  unfold directional_derivative
  have h : HasFDerivAt (fun z => exists_real_invertible_intertwiner B z u - exists_real_invertible_intertwiner P z u * B z) _ y :=
    h_ne_zero_1238.hasFDerivAt.sub (h_loc_14659.hasFDerivAt.mul h_le_2249.hasFDerivAt)
  rw [h.fderiv]
  simp
  ring

theorem directional_derivatives_commute_2 {φ : Space_1 n → ℝ} {B : Space_1 n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hB : ContDiff ℝ ∞ B)
    (y u v : Space_1 n) :
    directional_derivative (fun z => exists_real_invertible_intertwiner B z u - exists_real_invertible_intertwiner (fun x => (φ x : ℂ)) z u * B z) y v =
      exists_real_invertible_intertwiner (fun z => directional_derivative B z v) y u - exists_real_invertible_intertwiner (fun x => (φ x : ℂ)) y u * directional_derivative B y v -
        directional_derivative (fun z => exists_real_invertible_intertwiner (fun x => (φ x : ℂ)) z u) y v * B y :=
  directional_derivative_twisted_difference (ofRealCLM.contDiff.comp hφ) hB y u v

end w_arith.Hyperbolic_1.ComplexSmoothness
