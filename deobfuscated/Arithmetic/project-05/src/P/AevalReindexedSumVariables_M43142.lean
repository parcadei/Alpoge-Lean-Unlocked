module
public import P.BinaryFormChangeOfVariables_M07793

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open MvPolynomial

namespace exists_binary_map_matrix_expansion

variable {F : Type} [Field F]

def auxiliary_graph_polynomial (B : Matrix (Fin 2) (Fin 2) F) (i : Fin 2) : MvPolynomial (Fin 2) F :=
  ∑ k, C (B i k) * X k

theorem graph_polynomial_homogeneous (B : Matrix (Fin 2) (Fin 2) F) (i : Fin 2) :
    (auxiliary_graph_polynomial B i).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ _ fun k _ => ?_
  simpa using (isHomogeneous_C (Fin 2) (B i k)).mul (isHomogeneous_X F k)

theorem aeval_reindexed_sum_variables {R : Type} [CommRing R] [Algebra F R] (B : Matrix (Fin 2) (Fin 2) F)
    (x : Fin 2 → R) (i : Fin 2) :
    aeval x (auxiliary_graph_polynomial B i) = ((B.map (algebraMap F R)).mulVec x) i := by
  simp [auxiliary_graph_polynomial, Matrix.mulVec, dotProduct, Matrix.map_apply]

def transform_binary_pair (A B : Matrix (Fin 2) (Fin 2) F) (p : Fin 2 → MvPolynomial (Fin 2) F) (e : Fin 2) :
    MvPolynomial (Fin 2) F :=
  ∑ j, C (A e j) * bind₁ (auxiliary_graph_polynomial B) (p j)

theorem is_homogeneous_matrix_transform {δ : ℕ} (A B : Matrix (Fin 2) (Fin 2) F)
    {p : Fin 2 → MvPolynomial (Fin 2) F} (hp : ∀ j, (p j).IsHomogeneous δ) (e : Fin 2) :
    (transform_binary_pair A B p e).IsHomogeneous δ := by
  refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  have h : (bind₁ (auxiliary_graph_polynomial B) (p j)).IsHomogeneous (1 * δ) :=
    (hp j).aeval _ (graph_polynomial_homogeneous B)
  simpa using (isHomogeneous_C (Fin 2) (A e j)).mul h

theorem aeval_matrix_transform {R : Type} [CommRing R] [Algebra F R] (A B : Matrix (Fin 2) (Fin 2) F)
    (p : Fin 2 → MvPolynomial (Fin 2) F) (y : Fin 2 → R) :
    (fun e => aeval y (transform_binary_pair A B p e)) =
      (A.map (algebraMap F R)).mulVec (fun j => aeval ((B.map (algebraMap F R)).mulVec y) (p j)) := by
  funext e
  simp only [transform_binary_pair, map_sum, map_mul, aeval_C, aeval_bind₁, aeval_reindexed_sum_variables, Matrix.mulVec,
    dotProduct, Matrix.map_apply]
  rfl

end exists_binary_map_matrix_expansion

open exists_binary_map_matrix_expansion in
theorem ideal_factorization_criterion : exists_binary_map_matrix_expansion := by
  intro F _ δ f M
  set A : Matrix (Fin 2) (Fin 2) F := (M : Matrix (Fin 2) (Fin 2) F) with hA
  set B : Matrix (Fin 2) (Fin 2) F := ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) with hB
  have hBA : B * A = 1 := by
    rw [hA, hB, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
  have hAB : A * B = 1 := by
    rw [hA, hB, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
  refine ⟨⟨transform_binary_pair A B f.form, is_homogeneous_matrix_transform A B f.homogeneous, fun y hy => ?_⟩, fun x => ?_⟩
  · set φ := algebraMap F (AlgebraicClosure F)
    have wed_100 : (A.map φ).mulVec (fun j => aeval ((B.map φ).mulVec y) (f.form j)) = 0 := by
      rw [← aeval_matrix_transform]
      exact funext hy
    have hz : (fun j => aeval ((B.map φ).mulVec y) (f.form j)) = 0 := by
      have := congrArg (B.map φ).mulVec wed_100
      rwa [Matrix.mulVec_mulVec, ← Matrix.map_mul, hBA, Matrix.map_one _ φ.map_zero φ.map_one,
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
    have h_loc_8880 := f.coprime _ (fun j => congrFun hz j)
    have := congrArg (A.map φ).mulVec h_loc_8880
    rwa [Matrix.mulVec_mulVec, ← Matrix.map_mul, hAB, Matrix.map_one _ φ.map_zero φ.map_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at this
  · have h := aeval_matrix_transform (R := F) A B f.form (A.mulVec x)
    simp only [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] at h
    rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] at h
    rw [← hA]
    show (fun e => eval (A.mulVec x) (transform_binary_pair A B f.form e)) = A.mulVec (fun j => eval x (f.form j))
    exact h

end w_arith.uniform_boundedness_of_preperiodic_points
