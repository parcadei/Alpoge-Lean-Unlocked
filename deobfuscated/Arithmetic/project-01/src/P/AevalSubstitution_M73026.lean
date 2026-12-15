import P.ExistsSIntegerToValuationSubring_M63483

noncomputable section
namespace w_arith.RelativeForm_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

section h_arg_14062
variable {k : Type} [Field k] {d : ℕ} (𝓛 : PointedFieldExtension (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)

def identity_rows_and_jacobian_matrix : Matrix (Fin d) (Fin d) k := Matrix.of fun i l =>
  if i ∈ Finset.univ.map 𝓛.e then (if i = l then 1 else 0)
  else eval_nested_mv_polynomial c a (pderiv (.inr l) (𝓛.R i))

theorem aeval_substitution (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    aeval a (subst c P) = eval_nested_mv_polynomial c a P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst, eval_nested_mv_polynomial]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [eval_nested_mv_polynomial]

theorem pderiv_aeval_sum_inr (l : Fin d) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul, map_add, Derivation.leibniz, smul_eq_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [pderiv_X, Pi.single_apply, apply_ite (aeval _)]

theorem aeval_pderiv_subst (i l : Fin d) :
    aeval a (pderiv l (subst c (𝓛.R i))) = eval_nested_mv_polynomial c a (pderiv (.inr l) (𝓛.R i)) := by
  rw [pderiv_aeval_sum_inr, aeval_substitution]

theorem injective_mul_vec_of_relations (h : coordinate_polynomial_relations 𝓛 c a) :
    Function.Injective (identity_rows_and_jacobian_matrix 𝓛 c a).mulVecLin := by
  unfold coordinate_polynomial_relations polynomial_coordinate_family_condition at h
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  refine h.2 w (fun l hl => ?_) (fun i hi => ?_)
  · have hl' := congrFun hw l
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, identity_rows_and_jacobian_matrix, Matrix.of_apply,
      hl, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      Pi.zero_apply] at hl'
    exact hl'
  · have hi' := congrFun hw i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, identity_rows_and_jacobian_matrix, Matrix.of_apply,
      hi, ↓reduceIte, Pi.zero_apply] at hi'
    rw [← hi']
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [aeval_pderiv_subst, mul_comm]

end h_arg_14062

theorem derivation_basis_indexed_by_triple_card : uniform_polynomial_condition := by
  intro k _ d 𝓛 c a h
  have hs :=
    LinearMap.injective_iff_surjective.mp (injective_mul_vec_of_relations 𝓛 c a h)
  choose v wed_100 using fun b : Fin 𝓛.s => hs (Pi.single (𝓛.e b) 1)
  refine ⟨v, fun i j => ?_, fun b i hi => ?_⟩
  · have hij' := congrFun (wed_100 i) (𝓛.e j)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, identity_rows_and_jacobian_matrix, Matrix.of_apply,
      Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ j), ↓reduceIte, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ] at hij'
    rw [hij']
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [𝓛.e.injective.ne (Ne.symm hij), hij]
  · have eva_108 : i ≠ 𝓛.e b := fun h' =>
      hi (h' ▸ Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ b))
    have hb := congrFun (wed_100 b) i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, identity_rows_and_jacobian_matrix, Matrix.of_apply,
      hi, ↓reduceIte] at hb
    simp [hb, eva_108]

end w_arith.RelativeForm_1
