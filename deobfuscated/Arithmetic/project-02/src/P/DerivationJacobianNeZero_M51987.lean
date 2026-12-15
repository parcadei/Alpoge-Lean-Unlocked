module
public import P.PoleBoundData_M68380
public import P.ExistsDerivationOnTranscendenceBasis_M98637

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.pole_bound_height_hypothesis
open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

theorem derivation_jacobian_ne_zero (P : Pair) {w : Fin P.n → P.K}
    (hw : IsTranscendenceBasis ℚ w) : P.der_117 w ≠ 0 := by
  classical
  have hw0 : ∀ i, w i ≠ 0 := fun i => hw.1.ne_zero i
  set A : Matrix (Fin P.n) (Fin P.n) P.K := Matrix.of fun i j => P.aev_100 j (w i) with hA
  have hsplit : (Matrix.of fun i j => P.aev_100 j (w i) / w i) =
      Matrix.diagonal (fun i => (w i)⁻¹) * A := by
    ext i j
    simp [hA, Matrix.diagonal_mul, div_eq_inv_mul]
  have hsurj : Function.Surjective A.mulVec := by
    intro v
    obtain ⟨D, hD⟩ := w_arith.V.PolynomialFieldExtensions.exists_derivation_on_transcendence_basis_1 hw v
    refine ⟨P.aev_100.repr D, funext fun i => ?_⟩
    have h := congrArg (fun E : Derivation ℚ P.K P.K => E (w i)) (P.aev_100.sum_repr D)
    have key : ∀ (t : Finset (Fin P.n)) (f : Fin P.n → Derivation ℚ P.K P.K),
        (∑ j ∈ t, f j) (w i) = ∑ j ∈ t, f j (w i) := by
      intro t f
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => simp [Finset.sum_insert ha, ih]
    simp only [key, Derivation.smul_apply, smul_eq_mul] at h
    rw [← hD i, ← h]
    simp [Matrix.mulVec, dotProduct, hA, mul_comm]
  have dif_105 : A.det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det A).1 (Matrix.mulVec_surjective_iff_isUnit.1 hsurj) |>.ne_zero
  unfold Pair.der_117
  rw [hsplit, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hw0 i)) dif_105

end w_arith.NumberFieldProjectiveHeights.pole_bound_height_hypothesis
