import Mathlib
import R.SchemeResolutionProperty_M25534
import R.CoordinateEqAppTop_M08729
import R.ProjectionCompStructure_M24582
import R.AppTopCompApply_M75494
import R.AffineCoordinateEqSpecVariable_M34720
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

def extend_affine_variables (k : Type u) [Field k] (M n : ℕ) :
    MvPolynomial (ULift.{u} (Fin M)) k →+* MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k :=
  (MvPolynomial.rename
      (fun a : ULift.{u} (Fin M) =>
        (ULift.up (Sum.inl a.down) : ULift.{u} (Fin M ⊕ Fin n)))).toRingHom

theorem sum_substitution_constant (k : Type u) [Field k] (M n : ℕ) (c : k) :
    extend_affine_variables k M n (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [extend_affine_variables]

theorem rename_left_variable (k : Type u) [Field k] (M n : ℕ) (a : Fin M) :
    extend_affine_variables k M n (MvPolynomial.X (ULift.up a)) =
      MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n)) := by
  simp [extend_affine_variables]

private theorem pderiv_right_left_variable (k : Type u) [Field k] (M n : ℕ) (i : Fin n) (a : Fin M) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n)) :
          MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k) = 0 := by
  classical
  simp [MvPolynomial.pderiv_X]

theorem pderiv_right_rename_left_1 (k : Type u) [Field k] (M n : ℕ) (i : Fin n)
    (p : MvPolynomial (ULift.{u} (Fin M)) k) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (extend_affine_variables k M n p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on
  · rename_i c
    simp [sum_substitution_constant]
  · rename_i q r hq hr
    simp [hq, hr]
  · rename_i q a hq
    obtain ⟨a⟩ := a
    rw [map_mul, rename_left_variable, MvPolynomial.pderiv_mul, hq, pderiv_right_left_variable]
    simp

private theorem projection_app_top_structure (k : Type u) [Field k] (M n : ℕ)
    (y : Γ(Spec (CommRingCat.of k), ⊤)) :
    (affine_projection_left k M n).appTop ((structure_morphism_2 k (ULift.{u} (Fin M))).appTop y) =
      (structure_morphism_2 k (ULift.{u} (Fin M ⊕ Fin n))).appTop y := by
  have h2 : ((affine_projection_left k M n) ≫ structure_morphism_2 k (ULift.{u} (Fin M))).appTop y
      = (structure_morphism_2 k (ULift.{u} (Fin M ⊕ Fin n))).appTop y := by
    rw [projection_comp_structure]
  exact h2

private theorem projection_app_top_constant (k : Type u) [Field k] (M n : ℕ) (c : k) :
    (affine_projection_left k M n).appTop (polynomial_global_sections_equiv k (ULift.{u} (Fin M)) (MvPolynomial.C c)) =
      polynomial_global_sections_equiv k (ULift.{u} (Fin M ⊕ Fin n)) (MvPolynomial.C c) := by
  rw [global_sections_equiv_const, global_sections_equiv_const, projection_app_top_structure]

private theorem projection_app_top_variable (k : Type u) [Field k] (M n : ℕ)
    (a : ULift.{u} (Fin M)) :
    (affine_projection_left k M n).appTop (polynomial_global_sections_equiv k (ULift.{u} (Fin M)) (MvPolynomial.X a)) =
      polynomial_global_sections_equiv k (ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.X (ULift.up (Sum.inl a.down) : ULift.{u} (Fin M ⊕ Fin n))) := by
  obtain ⟨a⟩ := a
  simp

theorem projection_app_top_eq_rename_left (k : Type u) [Field k] (M n : ℕ)
    (p : MvPolynomial (ULift.{u} (Fin M)) k) :
    (polynomial_global_sections_equiv k (ULift.{u} (Fin M ⊕ Fin n))).symm
        ((affine_projection_left k M n).appTop (polynomial_global_sections_equiv k (ULift.{u} (Fin M)) p)) =
      extend_affine_variables k M n p := by
  have key :
      ((polynomial_global_sections_equiv k (ULift.{u} (Fin M ⊕ Fin n))).symm.toRingHom).comp
          ((((affine_projection_left k M n).appTop).hom).comp
            ((polynomial_global_sections_equiv k (ULift.{u} (Fin M))).toRingHom))
        = extend_affine_variables k M n := by
    apply MvPolynomial.ringHom_ext
    · intro c
      show (polynomial_global_sections_equiv k (ULift.{u} (Fin M ⊕ Fin n))).symm
          ((affine_projection_left k M n).appTop
            (polynomial_global_sections_equiv k (ULift.{u} (Fin M)) (MvPolynomial.C c)))
          = extend_affine_variables k M n (MvPolynomial.C c)
      rw [projection_app_top_constant, RingEquiv.symm_apply_apply, sum_substitution_constant]
    · intro a
      show (polynomial_global_sections_equiv k (ULift.{u} (Fin M ⊕ Fin n))).symm
          ((affine_projection_left k M n).appTop
            (polynomial_global_sections_equiv k (ULift.{u} (Fin M)) (MvPolynomial.X a)))
          = extend_affine_variables k M n (MvPolynomial.X a)
      rw [projection_app_top_variable, RingEquiv.symm_apply_apply]
      simp [extend_affine_variables]
  exact RingHom.congr_fun key p

theorem projection_polynomial_map_eq_eval (k : Type u) [Field k] (M n : ℕ) :
    ((polynomial_global_sections_equiv k (ULift.{u} (Fin M ⊕ Fin n))).symm.toRingHom).comp (homogeneous_matrix_action k M n) =
      MvPolynomial.eval₂Hom
        ((extend_affine_variables k M n).comp ((polynomial_global_sections_equiv k (ULift.{u} (Fin M))).symm.toRingHom))
        (fun i : Fin n =>
          MvPolynomial.X (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))) := by
  apply MvPolynomial.ringHom_ext
  · intro t
    have h := projection_app_top_eq_rename_left k M n
      ((polynomial_global_sections_equiv k (ULift.{u} (Fin M))).symm t)
    simp only [RingEquiv.apply_symm_apply] at h
    simpa using h
  · intro i
    simp

theorem sum_substitution_eval (k : Type u) [Field k] (M n : ℕ)
    (p : MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤)) :
    (polynomial_global_sections_equiv k (ULift.{u} (Fin M ⊕ Fin n))).symm (homogeneous_matrix_action k M n p) =
      MvPolynomial.eval₂
        ((extend_affine_variables k M n).comp ((polynomial_global_sections_equiv k (ULift.{u} (Fin M))).symm.toRingHom))
        (fun i : Fin n =>
          MvPolynomial.X (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))) p :=
  RingHom.congr_fun (projection_polynomial_map_eq_eval k M n) p

private theorem pderiv_eval_of_coefficients_constant (k : Type u) [Field k] (M n : ℕ)
    (f : Γ(affine_space k (ULift.{u} (Fin M)), ⊤) →+*
      MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k) (i : Fin n)
    (hf : ∀ t, MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n)) (f t) = 0)
    (p : MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤)) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.eval₂ f
          (fun j : Fin n =>
            MvPolynomial.X (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n))) p) =
      MvPolynomial.eval₂ f
        (fun j : Fin n =>
          MvPolynomial.X (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n)))
        (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on
  · rename_i t
    rw [MvPolynomial.eval₂_C, MvPolynomial.pderiv_C, MvPolynomial.eval₂_zero]
    exact hf t
  · rename_i q r hq hr
    simp [MvPolynomial.eval₂_add, hq, hr]
  · rename_i q j hq
    have hX : MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.X (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n)) :
          MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k) =
        MvPolynomial.eval₂ f
          (fun l : Fin n =>
            MvPolynomial.X (ULift.up (Sum.inr l) : ULift.{u} (Fin M ⊕ Fin n)))
          (MvPolynomial.pderiv i (MvPolynomial.X j)) := by
      by_cases h : i = j
      · subst h
        simp
      · simp [MvPolynomial.pderiv_X, h]
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.pderiv_mul,
      MvPolynomial.eval₂_add, hq, hX]

theorem polynomial_sections_equiv_apply (k : Type u) [Field k] (M n : ℕ) (i : Fin n)
    (p : MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤)) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        ((polynomial_global_sections_equiv k (ULift.{u} (Fin M ⊕ Fin n))).symm (homogeneous_matrix_action k M n p)) =
      (polynomial_global_sections_equiv k (ULift.{u} (Fin M ⊕ Fin n))).symm
        (homogeneous_matrix_action k M n (MvPolynomial.pderiv i p)) := by
  rw [sum_substitution_eval, sum_substitution_eval]
  refine pderiv_eval_of_coefficients_constant k M n
    ((extend_affine_variables k M n).comp ((polynomial_global_sections_equiv k (ULift.{u} (Fin M))).symm.toRingHom)) i ?_ p
  intro t
  rw [RingHom.comp_apply]
  exact pderiv_right_rename_left_1 k M n i _

end SchemeGeometry_7

end
