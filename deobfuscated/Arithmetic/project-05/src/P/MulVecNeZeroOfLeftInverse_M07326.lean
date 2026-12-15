module
public import P.BinaryFormChangeOfVariables_M07793

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open Matrix

namespace ideal_condition_of_binary_form_change

variable {F : Type} [Field F]

theorem mul_vec_ne_zero_of_left_inverse (M : GL (Fin 2) F) {v : Fin 2 → F} (wed_100 : v ≠ 0) :
    (M : Matrix (Fin 2) (Fin 2) F) *ᵥ v ≠ 0 := by
  intro h
  apply wed_100
  have := congrArg (fun w => ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ w) h
  rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this

def projective_linear_action (M : GL (Fin 2) F) (P : Projectivization F (Fin 2 → F)) : Projectivization F (Fin 2 → F) :=
  Projectivization.mk F ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ P.rep) (mul_vec_ne_zero_of_left_inverse M P.rep_nonzero)

theorem projective_action_mk (M : GL (Fin 2) F) (v : Fin 2 → F) (wed_100 : v ≠ 0) :
    projective_linear_action M (Projectivization.mk F v wed_100) =
      Projectivization.mk F ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ v) (mul_vec_ne_zero_of_left_inverse M wed_100) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v wed_100
  unfold projective_linear_action
  rw [Projectivization.mk_eq_mk_iff]
  exact ⟨a, by rw [← ha, Units.smul_def, Units.smul_def, Matrix.mulVec_smul]⟩

theorem matrix_action_injective (M : GL (Fin 2) F) : Function.Injective (projective_linear_action M) := by
  intro P Q h
  unfold projective_linear_action at h
  rw [Projectivization.mk_eq_mk_iff] at h
  obtain ⟨a, ha⟩ := h
  rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff]
  refine ⟨a, ?_⟩
  rw [Units.smul_def, ← Matrix.mulVec_smul] at ha
  have := congrArg (fun w => ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ w) ha
  simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at this
  rwa [Units.smul_def]

theorem projective_action_surjective (M : GL (Fin 2) F) : Function.Surjective (projective_linear_action M) := by
  intro Q
  refine ⟨projective_linear_action M⁻¹ Q, ?_⟩
  rw [show projective_linear_action M⁻¹ Q = Projectivization.mk F (((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).mulVec Q.rep)
      (mul_vec_ne_zero_of_left_inverse M⁻¹ Q.rep_nonzero) from rfl, projective_action_mk]
  conv_rhs => rw [← Q.mk_rep]
  exact (Projectivization.mk_eq_mk_iff _ _ _ _ _).2 ⟨1, by rw [one_smul, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]⟩

theorem projective_polynomial_condition_action_iff (hC : binary_form_change_of_variables) (hS : polynomial_dependency_condition) {δ : ℕ}
    {f g : HomogeneousBinaryMap F δ} {M : GL (Fin 2) F} (h : f.FilteredMatrixExpansion g M) (P : Projectivization F (Fin 2 → F)) :
    g.projective_iterates_proportional (projective_linear_action M P).rep ↔ f.projective_iterates_proportional P.rep := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F
    ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ P.rep) (mul_vec_ne_zero_of_left_inverse M P.rep_nonzero)
  unfold projective_linear_action
  rw [← ha, Units.smul_def, hS F δ g _ _ a.ne_zero]
  exact hC F δ f g M h P.rep

end ideal_condition_of_binary_form_change

open ideal_condition_of_binary_form_change in
theorem number_field_ideal_condition_18 : ideal_condition_of_binary_form_change := by
  intro hC hS F _ δ f g M B h
  have h_loc_4613 : {P : Projectivization F (Fin 2 → F) | g.projective_iterates_proportional P.rep} =
      projective_linear_action M '' {P | f.projective_iterates_proportional P.rep} := by
    ext Q
    obtain ⟨P, rfl⟩ := projective_action_surjective M Q
    rw [Set.mem_ofPred_eq, (matrix_action_injective M).mem_set_image, Set.mem_ofPred_eq]
    exact projective_polynomial_condition_action_iff hC hS h P
  unfold HomogeneousBinaryMap.binary_map_bound_condition
  rw [h_loc_4613, (matrix_action_injective M).encard_image]

end w_arith.uniform_boundedness_of_preperiodic_points
