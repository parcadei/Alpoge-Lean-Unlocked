module
public import P.MatrixFourierTransform_M19468

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma sum_symplectic_char (u : Fin 2 → ZMod p) :
    ∑ b : Fin 2 → ZMod p, ZMod.stdAddChar (u 0 * b 1 - u 1 * b 0) =
      if u = 0 then ((p : ℂ) ^ 2) else 0 := by
  split_ifs with hu
  · subst hu
    simp [Finset.card_univ, ZMod.card]
  · obtain ⟨c, hc⟩ : ∃ c : Fin 2 → ZMod p, u 0 * c 1 - u 1 * c 0 = 1 := by
      by_cases h0 : u 0 = 0
      · have h1 : u 1 ≠ 0 := by
          intro h1
          apply hu
          ext i
          fin_cases i <;> simp [h0, h1]
        exact ⟨![-(u 1)⁻¹, 0], by simp [h1]⟩
      · exact ⟨![0, (u 0)⁻¹], by simp [h0]⟩
    have hshift : ∑ b : Fin 2 → ZMod p, ZMod.stdAddChar (u 0 * b 1 - u 1 * b 0) =
        ZMod.stdAddChar (1 : ZMod p) *
          ∑ b : Fin 2 → ZMod p, ZMod.stdAddChar (u 0 * b 1 - u 1 * b 0) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight c)
        (fun b : Fin 2 → ZMod p => ZMod.stdAddChar (u 0 * b 1 - u 1 * b 0))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← AddChar.map_add_eq_mul]
      congr 1
      simp only [Equiv.coe_addRight, Pi.add_apply]
      linear_combination hc
    have eva_108 : ZMod.stdAddChar (1 : ZMod p) ≠ 1 := by
      intro h
      exact one_ne_zero (ZMod.injective_stdAddChar (by rw [h, AddChar.map_zero_eq_one]))
    have hmul : (1 - ZMod.stdAddChar (1 : ZMod p)) *
        ∑ b : Fin 2 → ZMod p, ZMod.stdAddChar (u 0 * b 1 - u 1 * b 0) = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    rcases mul_eq_zero.1 hmul with h | h
    · exact absurd (sub_eq_zero.1 h).symm eva_108
    · exact h

private def vector_pair_matrix_equiv : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) ≃ Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun norm_bound_operator_action := !![norm_bound_operator_action.1 0, norm_bound_operator_action.2 0; norm_bound_operator_action.1 1, norm_bound_operator_action.2 1]
  invFun Y := (fun i => Y i 0, fun i => Y i 1)
  left_inv norm_bound_operator_action := by
    ext i <;> fin_cases i <;> rfl
  right_inv Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

private lemma matrix_pairing_columns (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) :
    zmod_two_by_two_matrix_pairing X (vector_pair_matrix_equiv (a, b)) = X 0 0 * b 1 - X 0 1 * a 1 - X 1 0 * b 0 + X 1 1 * a 0 := by
  simp [zmod_two_by_two_matrix_pairing, vector_pair_matrix_equiv, adjugate_fin_two, trace_fin_two, mul_apply, Fin.sum_univ_two]
  ring

private lemma fourier_sum_columns (Φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) (a : Fin 2 → ZMod p) :
    ∑ b : Fin 2 → ZMod p, ZMod.stdAddChar (zmod_two_by_two_matrix_pairing X (vector_pair_matrix_equiv (a, b))) *
        matrix_fourier_transform (fun Z => Φ Z τ) (vector_pair_matrix_equiv (a, b)) =
      (p : ℂ) * (Φ !![a 0, -X 0 0; a 1, -X 1 0] τ *
        ZMod.stdAddChar (a 0 * X 1 1 - a 1 * X 0 1)) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 : ∀ b : Fin 2 → ZMod p, ZMod.stdAddChar (zmod_two_by_two_matrix_pairing X (vector_pair_matrix_equiv (a, b))) *
      matrix_fourier_transform (fun Z => Φ Z τ) (vector_pair_matrix_equiv (a, b)) =
      ∑ w : Fin 2 → ZMod p, (p : ℂ)⁻¹ * Φ !![a 0, w 0; a 1, w 1] τ *
        ZMod.stdAddChar (a 0 * X 1 1 - a 1 * X 0 1) *
        ZMod.stdAddChar ((X 0 0 + w 0) * b 1 - (X 1 0 + w 1) * b 0) := by
    intro b
    rw [matrix_fourier_transform, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hψ : ZMod.stdAddChar (zmod_two_by_two_matrix_pairing X (vector_pair_matrix_equiv (a, b))) *
        ZMod.stdAddChar (w 0 * (vector_pair_matrix_equiv (a, b)) 1 1 - w 1 * (vector_pair_matrix_equiv (a, b)) 0 1) =
        ZMod.stdAddChar (a 0 * X 1 1 - a 1 * X 0 1) *
          ZMod.stdAddChar ((X 0 0 + w 0) * b 1 - (X 1 0 + w 1) * b 0) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, matrix_pairing_columns]
      congr 1
      simp [vector_pair_matrix_equiv]
      ring
    have hΦ : Φ !![(vector_pair_matrix_equiv (a, b)) 0 0, w 0; (vector_pair_matrix_equiv (a, b)) 1 0, w 1] τ =
        Φ !![a 0, w 0; a 1, w 1] τ := by
      simp [vector_pair_matrix_equiv]
    rw [hΦ]
    linear_combination ((p : ℂ)⁻¹ * Φ !![a 0, w 0; a 1, w 1] τ) * hψ
  rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have h2 : ∀ w : Fin 2 → ZMod p,
      ∑ b : Fin 2 → ZMod p, ZMod.stdAddChar ((X 0 0 + w 0) * b 1 - (X 1 0 + w 1) * b 0) =
        if w = (fun i => -X i 0) then ((p : ℂ) ^ 2) else 0 := by
    intro w
    have h := sum_symplectic_char (fun i => X i 0 + w i)
    beta_reduce at h
    rw [h]
    congr 1
    apply propext
    constructor
    · intro hw
      ext i
      have := congrFun hw i
      simp only [Pi.zero_apply] at this
      linear_combination this
    · intro hw
      ext i
      simp [hw]
  simp_rw [h2, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

theorem matrix_fourier_transform_s (Φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ)
    (hS : ∀ Y τ, Φ Y (ModularGroup.S • τ) = Φ (Y * ModularGroup.S.1.map ((↑) : ℤ → ZMod p)) τ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    matrix_fourier_transform (fun Y => Φ Y (ModularGroup.S • τ)) X =
      matrix_transform (fun Y => matrix_fourier_transform (fun Z => Φ Z τ) Y) X := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [matrix_transform, ← vector_pair_matrix_equiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [fourier_sum_columns Φ X τ]
  rw [← Finset.mul_sum, matrix_fourier_transform]
  simp_rw [hS]
  have hM : ∀ v : Fin 2 → ZMod p,
      !![X 0 0, v 0; X 1 0, v 1] * ModularGroup.S.1.map ((↑) : ℤ → ZMod p) =
        !![v 0, -X 0 0; v 1, -X 1 0] := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.S, mul_apply, Fin.sum_univ_two]
  simp_rw [hM]
  rw [← mul_assoc]
  congr 1
  field_simp

theorem matrix_fourier_transform_t (Φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ)
    (hT : ∀ Y τ, Φ Y (ModularGroup.T • τ) = Φ (Y * ModularGroup.T.1.map ((↑) : ℤ → ZMod p)) τ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    matrix_fourier_transform (fun Y => Φ Y (ModularGroup.T • τ)) X =
      ZMod.stdAddChar (-X.det) * matrix_fourier_transform (fun Y => Φ Y τ) X := by
  rw [matrix_fourier_transform, matrix_fourier_transform, ← Equiv.sum_comp (Equiv.addRight ((fun i => X i 0) : Fin 2 → ZMod p))
    (fun w : Fin 2 → ZMod p => Φ !![X 0 0, w 0; X 1 0, w 1] τ *
      ZMod.stdAddChar (w 0 * X 1 1 - w 1 * X 0 1)), mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hT]
  have hM : !![X 0 0, v 0; X 1 0, v 1] * ModularGroup.T.1.map ((↑) : ℤ → ZMod p) =
      !![X 0 0, (v + fun i => X i 0) 0; X 1 0, (v + fun i => X i 0) 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.T, mul_apply, Fin.sum_univ_two, add_comm]
  have hψ : ZMod.stdAddChar (v 0 * X 1 1 - v 1 * X 0 1) = ZMod.stdAddChar (-X.det) *
      ZMod.stdAddChar ((v + fun i => X i 0) 0 * X 1 1 - (v + fun i => X i 0) 1 * X 0 1) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    simp [det_fin_two]
    ring
  rw [hM, hψ, Equiv.coe_addRight]
  ring

end Corollaries_1
