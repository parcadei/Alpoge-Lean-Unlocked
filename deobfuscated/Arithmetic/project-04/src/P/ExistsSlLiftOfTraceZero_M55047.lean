module
public import P.IsScalarMatrix_M39924
import all P.ExistsIntegralSpecialLinearLift_M96763

@[expose] public section

namespace Corollaries_1.SubspaceDegree


open UpperHalfPlane
open scoped MatrixGroups

private theorem trace_mul_adjugate_eq {R : Type*} [CommRing R] (S ψ : Matrix (Fin 2) (Fin 2) R) :
    (S * ψ.adjugate).trace = (S.adjugate * ψ).trace := by
  simp only [Matrix.trace_fin_two, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

theorem exists_sl_lift_of_trace_zero {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p)
    (ψ S : Matrix (Fin 2) (Fin 2) (ZMod p)) (hS : S.det = 1) (trace_bound_of_entry_bounds : (S.adjugate * ψ).trace = 0) :
    ∃ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = S ∧ ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ),
      s.card = ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ ∧
        ∀ X ∈ s, is_matrix_lift ψ X ∧ -X ∉ s ∧ ∀ τ : ℍ, PrescribedLocalFactors X τ (γ • τ) := by
  obtain ⟨γ, hγ⟩ := exists_integral_special_linear_lift (p := p) hS
  refine ⟨γ, hγ, ?_⟩
  set K := ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ with hK
  have polynomial_extension : K ^ 4 ≤ p := by
    have h0 : (0 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have h1 : (K : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le h0
    have h2 : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = p := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      norm_num
    have h3 : (K : ℝ) ^ 4 ≤ p := h2 ▸ pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4
    exact_mod_cast h3
  have h_loc_14874 : γ.1.det = 1 := γ.2
  have dif_105 : ∀ k : ℤ, (k • γ.1).det = k ^ 2 := fun k => by
    rw [Matrix.det_smul, h_loc_14874, Fintype.card_fin, mul_one]
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) • γ.1 := by
    intro a b hab
    have h := congrArg Matrix.det hab
    simp only [dif_105] at h
    exact Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) (by exact_mod_cast h)
  refine ⟨(Finset.Icc 1 K).image fun k : ℕ => (k : ℤ) • γ.1, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc, Nat.add_sub_cancel]
  intro X hX
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hX
  obtain ⟨val_151, h_le_8571⟩ := Finset.mem_Icc.1 hk
  have h_le_8537 : k ^ 4 ≤ p := (Nat.pow_le_pow_left h_le_8571 4).trans polynomial_extension
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hkp : k < p := by
    by_contra h
    push Not at h
    have h1 : k ^ 2 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : 2 * k ≤ k ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have h_loc_22265 : ((k : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have is_unit_of_matrix_base_change : ((k : ℤ) • γ.1).map ((↑) : ℤ → ZMod p) = ((k : ℤ) : ZMod p) • S := by
    rw [← hγ]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  have h_lt_871 : 0 < ((k : ℤ) • γ.1).det := by
    rw [dif_105]
    positivity
  refine ⟨⟨?_, h_lt_871, Or.inl ⟨?_, ?_⟩⟩, ?_, fun τ => ⟨h_lt_871, ?_⟩⟩
  · rw [is_unit_of_matrix_base_change]
    intro h0
    have h := congrArg Matrix.det h0
    rw [Matrix.det_smul, hS, Matrix.det_zero] at h
    simp at h
    exact h_loc_22265 (by exact_mod_cast h)
  · rw [is_unit_of_matrix_base_change, Matrix.smul_mul, Matrix.trace_smul, trace_mul_adjugate_eq S ψ, trace_bound_of_entry_bounds, smul_zero]
  · rw [dif_105, ← pow_mul]
    exact_mod_cast h_le_8537
  · intro hneg
    obtain ⟨k', hk', h_loc_6550⟩ := Finset.mem_image.1 hneg
    have h_loc_4498 := (Finset.mem_Icc.1 hk').1
    have hsum : ((k' : ℤ) + k) • γ.1 = 0 := by
      rw [add_smul, h_loc_6550, neg_add_cancel]
    have h := congrArg Matrix.det hsum
    rw [dif_105, Matrix.det_zero] at h
    have : (0 : ℤ) < (k' : ℤ) + k := by omega
    nlinarith
  · have aeval_smul_of_homogeneous_2 := UpperHalfPlane.coe_specialLinearGroup_apply γ τ
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at aeval_smul_of_homogeneous_2
    have hD : (γ 1 0 : ℂ) * τ + γ 1 1 ≠ 0 := by
      intro hD
      have has_fderiv_at_im_of_has_deriv_at := (γ • τ).im_pos
      rw [← UpperHalfPlane.coe_im, aeval_smul_of_homogeneous_2, hD, div_zero] at has_fderiv_at_im_of_has_deriv_at
      simp at has_fderiv_at_im_of_has_deriv_at
    rw [aeval_smul_of_homogeneous_2]
    simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    rw [mul_div_assoc', eq_div_iff hD]
    ring

end Corollaries_1.SubspaceDegree
