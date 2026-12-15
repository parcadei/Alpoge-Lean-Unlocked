module
public import P.BinaryFormChangeOfVariables_M07793

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

namespace binary_form_change_of_variables

variable {F : Type} [Field F] {δ : ℕ}

theorem iterate_lift_mul_vec {f g : HomogeneousBinaryMap F δ} {M : GL (Fin 2) F} (h : f.FilteredMatrixExpansion g M) (x : Fin 2 → F) (n : ℕ) :
    g.lift^[n] ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) = (M : Matrix (Fin 2) (Fin 2) F).mulVec (f.lift^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h]

theorem alternating_form_mul_vec_eq_det_mul (A : Matrix (Fin 2) (Fin 2) F) (u v : Fin 2 → F) :
    derivation_expansion_comparison (A.mulVec u) (A.mulVec v) = A.det * derivation_expansion_comparison u v := by
  simp only [derivation_expansion_comparison, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

theorem gl_mul_vec_eq_zero_iff (M : GL (Fin 2) F) (x : Fin 2 → F) :
    (M : Matrix (Fin 2) (Fin 2) F).mulVec x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have := congrArg (((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).mulVec) hx
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  · rintro rfl
    exact Matrix.mulVec_zero _

theorem derivation_complement_of_bracket (M : GL (Fin 2) F) : (M : Matrix (Fin 2) (Fin 2) F).det ≠ 0 :=
  (Matrix.isUnit_det_of_invertible _).ne_zero

end binary_form_change_of_variables

open binary_form_change_of_variables in
theorem binary_form_change_of_variables_1 : binary_form_change_of_variables := by
  intro F _ δ f g M h x
  unfold HomogeneousBinaryMap.projective_iterates_proportional
  simp only [iterate_lift_mul_vec h, alternating_form_mul_vec_eq_det_mul, mul_eq_zero, derivation_complement_of_bracket M, false_or, ne_eq,
    gl_mul_vec_eq_zero_iff]

end w_arith.uniform_boundedness_of_preperiodic_points
