import P.PointTransferHypotheses_M36082
import P.LogHeightNatCastLeFinrankMulLog_M35698
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate

open MvPolynomial NumberField Module Height

namespace w_arith.dyadic_derivation_condition.IntegralPolynomialBounds

private noncomputable def paired_variable_matrix (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℚ) :=
  Matrix.vandermonde fun k => X (Sum.inl k)

private noncomputable def paired_variable_polynomial (n : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ :=
  (paired_variable_matrix n).det

private noncomputable def paired_coordinate_polynomial_1 (n : ℕ) (j : Fin n) : MvPolynomial (Fin n ⊕ Fin n) ℚ :=
  ((paired_variable_matrix n).updateCol j fun k => X (Sum.inr k)).det

private theorem det_update_col_eq_det_mul_solution {R : Type*} [CommRing R] {n : ℕ} (V : Matrix (Fin n) (Fin n) R)
    (γ s : Fin n → R) (h : V.mulVec γ = s) (j : Fin n) : (V.updateCol j s).det = V.det * γ j := by
  have hadj : V.adjugate.mulVec s = V.det • γ := by
    rw [← h, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have key := congrFun (Matrix.cramer_eq_adjugate_mulVec V s) j
  rw [Matrix.cramer_apply, hadj] at key
  simpa using key

private theorem aeval_vandermonde_det {E : Type} [Field E] [CharZero E] {n : ℕ} (r s : Fin n → E) :
    aeval (Sum.elim r s) (paired_variable_polynomial n) = (Matrix.vandermonde r).det := by
  rw [paired_variable_polynomial, ← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext i k
  simp [paired_variable_matrix, Matrix.vandermonde_apply]

private theorem aeval_vandermonde_update_col_det {E : Type} [Field E] [CharZero E] {n : ℕ} (r s : Fin n → E) (j : Fin n) :
    aeval (Sum.elim r s) (paired_coordinate_polynomial_1 n j) = ((Matrix.vandermonde r).updateCol j s).det := by
  rw [paired_coordinate_polynomial_1, ← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext i k
  by_cases hk : k = j
  · subst hk
    simp
  · simp [paired_variable_matrix, hk, Matrix.vandermonde_apply]

theorem log_height_le_of_vandermonde (n : ℕ) : ∃ A B : ℝ, 0 ≤ B ∧
    ∀ (E : Type) [Field E] [CharZero E] [AdmissibleAbsValues E] (r s γ : Fin n → E), Function.Injective r →
      (∀ k, s k = ∑ j, γ j * r k ^ (j : ℕ)) →
        ∀ j, logHeight₁ (γ j) ≤ totalWeight E * A + B * ∑ k, (logHeight₁ (r k) + logHeight₁ (s k)) := by
  classical
  obtain ⟨AnalyticDomainData, IntegralFieldExtensions_4, h_le_1681, hD⟩ := ArithmeticPolynomial_3.exists_log_height_bound_aeval_1 (paired_variable_polynomial n)
  choose h_arg_4490 EN h_loc_13491 hN using fun j : Fin n => ArithmeticPolynomial_3.exists_log_height_bound_aeval_1 (paired_coordinate_polynomial_1 n j)
  refine ⟨AnalyticDomainData + ∑ j, |h_arg_4490 j|, IntegralFieldExtensions_4 + ∑ j, EN j, add_nonneg h_le_1681 (Finset.sum_nonneg fun j _ => h_loc_13491 j), ?_⟩
  intro E _ _ _ r s γ hr hs j
  set S := ∑ k, (logHeight₁ (r k) + logHeight₁ (s k))
  have hsum : ∑ i, logHeight₁ (Sum.elim r s i) = S := by
    simp [S, Fintype.sum_sum_type, Finset.sum_add_distrib]
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => add_nonneg (zero_le_logHeight₁ _) (zero_le_logHeight₁ _)
  have hmul : (Matrix.vandermonde r).mulVec γ = s := by
    funext k
    simp [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, hs k, mul_comm]
  have dif_105 : (Matrix.vandermonde r).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hr
  have hγ : γ j = aeval (Sum.elim r s) (paired_coordinate_polynomial_1 n j) * (aeval (Sum.elim r s) (paired_variable_polynomial n))⁻¹ := by
    rw [aeval_vandermonde_update_col_det, aeval_vandermonde_det, det_update_col_eq_det_mul_solution _ γ s hmul j]
    field_simp
  have h1 : h_arg_4490 j ≤ ∑ i, |h_arg_4490 i| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (h_arg_4490 i)) (Finset.mem_univ j))
  have h2 : EN j ≤ ∑ i, EN i := Finset.single_le_sum (fun i _ => h_loc_13491 i) (Finset.mem_univ j)
  have hlo_166 : (0 : ℝ) ≤ totalWeight E := Nat.cast_nonneg _
  have h_loc_8813 := hN j E (Sum.elim r s)
  have h_le_2821 := hD E (Sum.elim r s)
  rw [hsum] at h_loc_8813 h_le_2821
  rw [hγ]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  nlinarith [mul_le_mul_of_nonneg_left h1 hlo_166, mul_le_mul_of_nonneg_right h2 hS]

end w_arith.dyadic_derivation_condition.IntegralPolynomialBounds
