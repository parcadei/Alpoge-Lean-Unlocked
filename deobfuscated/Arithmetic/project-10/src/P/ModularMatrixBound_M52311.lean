module
public import P.ModularTransform_M58719

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup Matrix.GeneralLinearGroup
open scoped MatrixGroups ModularForm

private lemma slash_upper_right_eq_translate (F : ℍ → ℂ) (x : ℝ) (τ : ℍ) :
    (F ∣[(2 : ℤ)] upperRightHom x) τ = F (x +ᵥ τ) := by
  have aeval_smul_of_homogeneous_2 : upperRightHom x • τ = x +ᵥ τ := by
    ext
    simp [σ, num, denom, coe_vadd, UpperHalfPlane.coe_smul, add_comm]
  simp_rw [ModularForm.slash_def, aeval_smul_of_homogeneous_2]
  simp [σ, denom, val_det_apply]

private lemma one_mem_gamma_zero_strict_periods (M : ℕ) :
    (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  refine ⟨ModularGroup.T, Gamma0_mem.mpr (by simp [ModularGroup.T]), ?_⟩
  rw [Units.ext_iff, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
    Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, ModularGroup.coe_T]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma has_sum_fourier_coefficients {M : ℕ} [NeZero M] (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ}
    (ha : has_fourier_coefficients f a) (τ : ℍ) :
    HasSum (fun n ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ) := by
  have hs := ModularForm.hasSum_qExpansion (f := f) one_pos (one_mem_gamma_zero_strict_periods M) τ
  convert hs using 2 with n
  rw [ha n]

private lemma q_param_pow_translate {h : ℕ} [NeZero h] (j : ZMod h) (n : ℕ) (τ : ℍ) :
    Function.Periodic.qParam 1 (((j.val : ℝ) / h +ᵥ τ : ℍ) : ℂ) ^ n =
      Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar (j * (n : ZMod h)) := by
  rw [coe_vadd, show j * (n : ZMod h) = n • j by rw [nsmul_eq_mul, mul_comm],
    AddChar.map_nsmul_eq_pow, ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← mul_pow]
  congr 1
  simp only [Function.Periodic.qParam]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma additive_character_orthogonality {h : ℕ} [NeZero h] (x y : ZMod h) (c : ℂ) :
    (h : ℂ)⁻¹ * ∑ j : ZMod h, ZMod.stdAddChar (-(j * x)) * (c * ZMod.stdAddChar (j * y)) =
      if y = x then c else 0 := by
  have hj : ∀ j : ZMod h, ZMod.stdAddChar (-(j * x)) * (c * ZMod.stdAddChar (j * y)) =
      c * ZMod.stdAddChar (j * (y - x)) := by
    intro j
    rw [mul_left_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [hj, ← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar h),
    sub_eq_zero, ZMod.card]
  have hh : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
  split_ifs
  · field_simp
  · simp

theorem modular_matrix_bound_1 : prime_residue_condition_115 := by
  intro M h _ f a x hM ha
  have : NeZero M := ⟨by omega⟩
  funext τ
  have h_loc_5629 : ∀ j : ZMod h, HasSum (fun n : ℕ ↦ ZMod.stdAddChar (-(j * x)) *
      ((a n : ℂ) * Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar (j * (n : ZMod h))))
      (ZMod.stdAddChar (-(j * x)) *
        ((f : ℍ → ℂ) ∣[(2 : ℤ)] upperRightHom ((j.val : ℝ) / h)) τ) := by
    intro j
    refine HasSum.mul_left _ ?_
    rw [slash_upper_right_eq_translate]
    have hs := has_sum_fourier_coefficients f ha (((j.val : ℝ) / h) +ᵥ τ)
    simp_rw [q_param_pow_translate, ← mul_assoc] at hs
    exact hs
  have hsum := (hasSum_sum (s := Finset.univ) fun j _ ↦ h_loc_5629 j).mul_left (h : ℂ)⁻¹
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [twisted_series]
  refine HasSum.tsum_eq ?_
  convert hsum using 1
  funext n
  rw [additive_character_orthogonality]

end Corollaries_1
