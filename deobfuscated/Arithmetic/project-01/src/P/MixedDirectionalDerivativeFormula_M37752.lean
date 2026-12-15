import P.Space_M11240

noncomputable section

open Complex ComplexConjugate
open scoped ContDiff

namespace w_arith.Hyperbolic_1.FiniteCoordinateDerivatives

open w_arith.Hyperbolic_1

variable {n : ℕ}

private lemma complex_smul_eq_re_add_im_2 (c : ℂ) (w : Space_1 n) : c • w = c.re • w + c.im • (I • w) := by
  conv_lhs => rw [← re_add_im c]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

private lemma imaginary_unit_smul_complex_smul (c : ℂ) (w : Space_1 n) : I • (c • w) = (-c.im) • w + c.re • (I • w) := by
  rw [smul_smul, complex_smul_eq_re_add_im_2 (I * c) w]
  simp

private lemma complex_linear_part_smul (ℓ : Space_1 n →L[ℝ] ℂ) (c : ℂ) (w : Space_1 n) :
    (ℓ (c • w) - I * ℓ (I • (c • w))) / 2 = c * ((ℓ w - I * ℓ (I • w)) / 2) := by
  rw [imaginary_unit_smul_complex_smul, complex_smul_eq_re_add_im_2 c w]
  simp only [map_add, map_smul, Complex.real_smul, ofReal_neg]
  conv_rhs => rw [← re_add_im c]
  ring_nf
  rw [I_sq]
  ring

private lemma conj_linear_part_smul (ℓ : Space_1 n →L[ℝ] ℂ) (c : ℂ) (w : Space_1 n) :
    (ℓ (c • w) + I * ℓ (I • (c • w))) / 2 = conj c * ((ℓ w + I * ℓ (I • w)) / 2) := by
  rw [imaginary_unit_smul_complex_smul, complex_smul_eq_re_add_im_2 c w]
  simp only [map_add, map_smul, Complex.real_smul, ofReal_neg]
  conv_rhs => rw [← re_add_im c]
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  ring_nf
  rw [I_sq]
  ring

private lemma complex_linear_part_sum (ℓ : Space_1 n →L[ℝ] ℂ) (c : Fin n → ℂ) (e : Fin n → Space_1 n) :
    (ℓ (∑ k, c k • e k) - I * ℓ (I • ∑ k, c k • e k)) / 2 =
      ∑ k, c k * ((ℓ (e k) - I * ℓ (I • e k)) / 2) := by
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => complex_linear_part_smul ℓ (c k) (e k)

private lemma conj_linear_part_sum (ℓ : Space_1 n →L[ℝ] ℂ) (c : Fin n → ℂ) (e : Fin n → Space_1 n) :
    (ℓ (∑ k, c k • e k) + I * ℓ (I • ∑ k, c k • e k)) / 2 =
      ∑ k, conj (c k) * ((ℓ (e k) + I * ℓ (I • e k)) / 2) := by
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => conj_linear_part_smul ℓ (c k) (e k)

private lemma directional_derivative_sum_smul_1 (f : Space_1 n → ℂ) (y : Space_1 n) (c : Fin n → ℂ) (e : Fin n → Space_1 n) :
    directional_derivative f y (∑ k, c k • e k) = ∑ k, conj (c k) * directional_derivative f y (e k) :=
  conj_linear_part_sum (fderiv ℝ f y) c e

private lemma complex_linear_part_derivative {φ : Space_1 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (w y b : Space_1 n) :
    fderiv ℝ (fun z => exists_real_invertible_intertwiner (fun x => (φ x : ℂ)) z w) y b =
      ((fderiv ℝ (fderiv ℝ φ) y b w : ℂ) - I * (fderiv ℝ (fderiv ℝ φ) y b (I • w) : ℂ)) / 2 := by
  have h1 : ∀ z, fderiv ℝ (fun x => (φ x : ℂ)) z = ofRealCLM.comp (fderiv ℝ φ z) := fun z =>
    (ofRealCLM.hasFDerivAt.comp z ((hφ.differentiable (by simp)) z).hasFDerivAt).fderiv
  have h_loc_24996 : (fun z => exists_real_invertible_intertwiner (fun x => (φ x : ℂ)) z w) =
      fun z => (2 : ℂ)⁻¹ * ((fderiv ℝ φ z w : ℂ) - I * (fderiv ℝ φ z (I • w) : ℂ)) := by
    funext z; simp [exists_real_invertible_intertwiner, h1]; ring
  have hD : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) y) y :=
    ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y).hasFDerivAt
  have hw : ∀ v, HasFDerivAt (fun z => ((fderiv ℝ φ z v : ℝ) : ℂ))
      (ofRealCLM.comp ((fderiv ℝ φ y).comp 0 + (fderiv ℝ (fderiv ℝ φ) y).flip v)) y := fun v =>
    ofRealCLM.hasFDerivAt.comp y (hD.clm_apply (hasFDerivAt_const v y))
  have hh : HasFDerivAt (fun z => (2 : ℂ)⁻¹ * ((fderiv ℝ φ z w : ℂ) - I * (fderiv ℝ φ z (I • w) : ℂ))) _ y :=
    ((hw w).sub ((hw (I • w)).const_mul I)).const_mul (2 : ℂ)⁻¹
  rw [h_loc_24996, hh.fderiv]
  simp
  ring

private lemma complex_hessian_expansion {φ : Space_1 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (w y b : Space_1 n) :
    directional_derivative (fun z => exists_real_invertible_intertwiner (fun x => (φ x : ℂ)) z w) y b =
      (((fderiv ℝ (fderiv ℝ φ) y b w : ℂ) - I * (fderiv ℝ (fderiv ℝ φ) y b (I • w) : ℂ)) / 2 +
        I * (((fderiv ℝ (fderiv ℝ φ) y (I • b) w : ℂ) -
          I * (fderiv ℝ (fderiv ℝ φ) y (I • b) (I • w) : ℂ)) / 2)) / 2 := by
  simp only [directional_derivative]
  rw [complex_linear_part_derivative hφ, complex_linear_part_derivative hφ]

private lemma real_mixed_derivative_identity {φ : Space_1 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y a : Space_1 n) :
    (mem_weight_subgroup_of_block_diagonal φ y a : ℂ) = directional_derivative (fun z => exists_real_invertible_intertwiner (fun x => (φ x : ℂ)) z a) y a := by
  rw [complex_hessian_expansion hφ]
  have hs := (hφ.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
  rw [hs (I • a) a]
  simp only [mem_weight_subgroup_of_block_diagonal]
  push_cast
  ring_nf
  rw [I_sq]
  ring

private lemma mixed_derivative_sum_smul {φ : Space_1 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y b : Space_1 n) (c : Fin n → ℂ)
    (e : Fin n → Space_1 n) :
    directional_derivative (fun z => exists_real_invertible_intertwiner (fun x => (φ x : ℂ)) z (∑ k, c k • e k)) y b =
      ∑ k, c k * directional_derivative (fun z => exists_real_invertible_intertwiner (fun x => (φ x : ℂ)) z (e k)) y b := by
  simp only [complex_hessian_expansion hφ]
  have h1 := complex_linear_part_sum (ofRealCLM.comp (fderiv ℝ (fderiv ℝ φ) y b)) c e
  have h2 := complex_linear_part_sum (ofRealCLM.comp (fderiv ℝ (fderiv ℝ φ) y (I • b))) c e
  simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply] at h1 h2
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem mixed_directional_derivative_formula {φ : Space_1 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y a : Space_1 n) :
    (mem_weight_subgroup_of_block_diagonal φ y a : ℂ) = ∑ j, ∑ k, conj (a j) * a k *
      directional_derivative (fun z => exists_real_invertible_intertwiner (fun x => (φ x : ℂ)) z (drop_nonpos_of_zero_direction k)) y (drop_nonpos_of_zero_direction j) := by
  have ha : a = ∑ j, a j • drop_nonpos_of_zero_direction j := by
    ext i
    simp [drop_nonpos_of_zero_direction, Pi.single_apply]
  rw [real_mixed_derivative_identity hφ]
  conv_lhs => rw [ha]
  rw [directional_derivative_sum_smul_1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mixed_derivative_sum_smul hφ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end w_arith.Hyperbolic_1.FiniteCoordinateDerivatives
