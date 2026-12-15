import Mathlib
import R.LiftUnique_M92452
import R.SchemeResolutionProperty_M25534
import R.CoordinateEqAppTop_M08729
import R.SpecMorphismAppTop_M11258
import R.ProjectionCompStructure_M24582
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

def homogeneous_matrix_action (k : Type u) [Field k] (M n : ℕ) :
    MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤) →+*
      Γ(affine_space k (ULift.{u} (Fin M ⊕ Fin n)), ⊤) :=
  MvPolynomial.eval₂Hom ((affine_projection_left k M n).appTop).hom
    (fun i : Fin n =>
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n)))

@[simp]
theorem matrix_action_const (k : Type u) [Field k] (M n : ℕ)
    (t : Γ(affine_space k (ULift.{u} (Fin M)), ⊤)) :
    homogeneous_matrix_action k M n (MvPolynomial.C t) = (affine_projection_left k M n).appTop t := by
  simp [homogeneous_matrix_action]

@[simp]
theorem pullback_right_coordinate (k : Type u) [Field k] (M n : ℕ) (i : Fin n) :
    homogeneous_matrix_action k M n (MvPolynomial.X i) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n)) := by
  simp [homogeneous_matrix_action]

private theorem app_top_comp_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (t : Γ(Z, ⊤)) :
    (f ≫ g).appTop t = f.appTop (g.appTop t) := rfl

private theorem id_app_top_apply (X : Scheme.{u}) (t : Γ(X, ⊤)) :
    (𝟙 X : X ⟶ X).appTop t = t := by simp

theorem affine_coordinate_evaluation (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (is_term_of_coordinate_selection : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (he : e ≫ structure_morphism_2 k (ULift.{u} (Fin M)) = is_term_of_coordinate_selection)
    (p : MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤)) :
    (affine_coordinate_specialization k A is_term_of_coordinate_selection M e σ n b).appTop (homogeneous_matrix_action k M n p) =
      (Scheme.ΓSpecIso B').inv
        (MvPolynomial.eval₂ σ.hom b (MvPolynomial.map (e.appTop).hom p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      have h1 : (affine_coordinate_specialization k A is_term_of_coordinate_selection M e σ n b).appTop ((affine_projection_left k M n).appTop a)
          = (Scheme.ΓSpecIso B').inv (σ (e.appTop a)) := by
        rw [← app_top_comp_apply, affine_coordinate_extension_unique k A is_term_of_coordinate_selection M e σ n b he,
          app_top_comp_apply, spec_morphism_app_top]
      rw [matrix_action_const, h1]
      simp
  | add p q hp hq =>
      simp only [map_add, MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval₂_mul, pullback_right_coordinate, hp,
        affine_coordinate_extension, MvPolynomial.map_X, MvPolynomial.eval₂_X]

private theorem surjective_app_top_of_closed_immersion {X Y : Scheme.{u}}
    (f : X ⟶ Y) [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsClosedImmersion f] :
    Function.Surjective ⇑((f.appTop).hom) :=
  (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine (f := f)).2

private theorem app_top_ext {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : ∀ t : Γ(Y, ⊤), f.appTop t = g.appTop t) : f.appTop = g.appTop := by
  ext t
  exact h t

private theorem gamma_spec_inv_naturality {R S : CommRingCat.{u}} (f : R ⟶ S) (r : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv r) = (Scheme.ΓSpecIso S).inv (f r) := by
  have h := congrArg (fun m : R ⟶ Γ(Spec S, ⊤) => CommRingCat.Hom.hom m r)
    (Scheme.ΓSpecIso_inv_naturality f)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  exact h.symm

private def coordinate_ring (k : Type u) [Field k] (M n : ℕ) : CommRingCat.{u} :=
  CommRingCat.of (MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤))

private def affine_sections_to_coordinate_ring (k : Type u) [Field k] (M n : ℕ) :
    Γ(affine_space k (ULift.{u} (Fin M)), ⊤) ⟶ coordinate_ring k M n :=
  CommRingCat.ofHom
    (MvPolynomial.C :
      Γ(affine_space k (ULift.{u} (Fin M)), ⊤) →+*
        MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤))

private theorem polynomial_map_constant (k : Type u) [Field k] (M n : ℕ)
    (t : Γ(affine_space k (ULift.{u} (Fin M)), ⊤)) :
    affine_sections_to_coordinate_ring k M n t = MvPolynomial.C t := rfl

private def relative_coordinate_variables (k : Type u) [Field k] (M n : ℕ) : Fin n → coordinate_ring k M n :=
  fun i => MvPolynomial.X i

private def affine_presentation_morphism (k : Type u) [Field k] (M n : ℕ) :
    Spec (coordinate_ring k M n) ⟶ affine_space k (ULift.{u} (Fin M ⊕ Fin n)) :=
  affine_coordinate_specialization k (affine_space k (ULift.{u} (Fin M)))
    (structure_morphism_2 k (ULift.{u} (Fin M))) M (𝟙 _) (affine_sections_to_coordinate_ring k M n) n (relative_coordinate_variables k M n)

private def affine_space_to_relative_spec (k : Type u) [Field k] (M n : ℕ) :
    affine_space k (ULift.{u} (Fin M ⊕ Fin n)) ⟶ Spec (coordinate_ring k M n) :=
  (affine_space k (ULift.{u} (Fin M ⊕ Fin n))).isoSpec.hom ≫
    Spec.map (CommRingCat.ofHom (homogeneous_matrix_action k M n))

private theorem polynomial_map_over_base (k : Type u) [Field k] (M n : ℕ) :
    affine_presentation_morphism k M n ≫ structure_morphism_2 k (ULift.{u} (Fin M ⊕ Fin n)) =
      affine_morphism_from_sections (affine_space k (ULift.{u} (Fin M))) (affine_sections_to_coordinate_ring k M n) ≫
        structure_morphism_2 k (ULift.{u} (Fin M)) :=
  affine_coordinate_family_image k (affine_space k (ULift.{u} (Fin M)))
    (structure_morphism_2 k (ULift.{u} (Fin M))) M (𝟙 _) (affine_sections_to_coordinate_ring k M n) n (relative_coordinate_variables k M n)

private theorem polynomial_map_app_variable (k : Type u) [Field k] (M n : ℕ) (a : Fin M) :
    (affine_presentation_morphism k M n).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n))) =
      (Scheme.ΓSpecIso (coordinate_ring k M n)).inv
        (MvPolynomial.C (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up a))) := by
  have h := affine_coordinate_base_change k (affine_space k (ULift.{u} (Fin M)))
    (structure_morphism_2 k (ULift.{u} (Fin M))) M (𝟙 _) (affine_sections_to_coordinate_ring k M n) n (relative_coordinate_variables k M n) a
  rw [Category.comp_id, spec_morphism_app_top] at h
  exact h

private theorem polynomial_map_app_constant (k : Type u) [Field k] (M n : ℕ) (j : Fin n) :
    (affine_presentation_morphism k M n).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n))) =
      (Scheme.ΓSpecIso (coordinate_ring k M n)).inv (MvPolynomial.X j) :=
  affine_coordinate_extension k (affine_space k (ULift.{u} (Fin M)))
    (structure_morphism_2 k (ULift.{u} (Fin M))) M (𝟙 _) (affine_sections_to_coordinate_ring k M n) n (relative_coordinate_variables k M n) j

private theorem relative_spec_app_top (k : Type u) [Field k] (M n : ℕ)
    (r : MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤)) :
    (affine_space_to_relative_spec k M n).appTop ((Scheme.ΓSpecIso (coordinate_ring k M n)).inv r) =
      homogeneous_matrix_action k M n r := by
  have h1 : (Spec.map (CommRingCat.ofHom (homogeneous_matrix_action k M n))).appTop
        ((Scheme.ΓSpecIso (coordinate_ring k M n)).inv r) =
      (Scheme.ΓSpecIso Γ(affine_space k (ULift.{u} (Fin M ⊕ Fin n)), ⊤)).inv
        (homogeneous_matrix_action k M n r) :=
    gamma_spec_inv_naturality (CommRingCat.ofHom (homogeneous_matrix_action k M n)) r
  have h2 : (affine_space_to_relative_spec k M n).appTop ((Scheme.ΓSpecIso (coordinate_ring k M n)).inv r) =
      ((affine_space k (ULift.{u} (Fin M ⊕ Fin n))).isoSpec.hom).appTop
        ((Spec.map (CommRingCat.ofHom (homogeneous_matrix_action k M n))).appTop
          ((Scheme.ΓSpecIso (coordinate_ring k M n)).inv r)) := rfl
  rw [h2, h1]
  simp [Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop]

private theorem homogeneous_matrix_action_surjective (k : Type u) [Field k] (M n : ℕ) :
    Function.Surjective ⇑(homogeneous_matrix_action k M n) := by
  have hcomp : affine_space_to_relative_spec k M n ≫ affine_presentation_morphism k M n =
      𝟙 (affine_space k (ULift.{u} (Fin M ⊕ Fin n))) := by
    refine AffineSpace.hom_ext ?_ ?_
    · apply AlgebraicGeometry.ext_of_isAffine
      apply app_top_ext
      intro t
      rw [Category.assoc, Category.id_comp, polynomial_map_over_base, app_top_comp_apply,
        app_top_comp_apply, spec_morphism_app_top, polynomial_map_constant, relative_spec_app_top,
        matrix_action_const, ← app_top_comp_apply, projection_comp_structure]
    · rintro ⟨i⟩
      obtain a | j := i
      · rw [app_top_comp_apply, polynomial_map_app_variable, relative_spec_app_top, matrix_action_const,
          affine_coord_inl, id_app_top_apply]
      · rw [app_top_comp_apply, polynomial_map_app_constant, relative_spec_app_top, pullback_right_coordinate,
          id_app_top_apply]
  intro x
  refine ⟨(Scheme.ΓSpecIso (coordinate_ring k M n)).hom ((affine_presentation_morphism k M n).appTop x), ?_⟩
  have hx : (affine_space_to_relative_spec k M n).appTop ((affine_presentation_morphism k M n).appTop x) = x := by
    rw [← app_top_comp_apply, hcomp, id_app_top_apply]
  rw [← relative_spec_app_top k M n
    ((Scheme.ΓSpecIso (coordinate_ring k M n)).hom ((affine_presentation_morphism k M n).appTop x)),
    Iso.hom_inv_id_apply]
  exact hx

theorem exists_polynomial_representative_1 (k : Type u) [Field k] (A : Scheme.{u}) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] (n q : ℕ)
    (rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤)) (j : Fin q) :
    ∃ P : MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤),
      MvPolynomial.map (e.appTop).hom P = rel j := by
  obtain ⟨P, hP⟩ := MvPolynomial.map_surjective ((e.appTop).hom)
    (surjective_app_top_of_closed_immersion e) (rel j)
  exact ⟨P, hP⟩

theorem closed_embedding_section_lift (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (is_term_of_coordinate_selection : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (he : e ≫ structure_morphism_2 k (ULift.{u} (Fin M)) = is_term_of_coordinate_selection)
    (q : ℕ) (rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤))
    (hrel : RingHom.ker (MvPolynomial.eval₂Hom σ.hom b) = Ideal.span (Set.range rel))
    (lift : Fin q → MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤))
    (hlift : ∀ j, MvPolynomial.map (e.appTop).hom (lift j) = rel j) :
    RingHom.ker ((affine_coordinate_specialization k A is_term_of_coordinate_selection M e σ n b).appTop).hom =
      Ideal.map ((affine_projection_left k M n).appTop).hom (RingHom.ker (e.appTop).hom)
        ⊔ Ideal.span (Set.range fun j : Fin q => homogeneous_matrix_action k M n (lift j)) := by
  have h_surj_1 : Function.Surjective ⇑((e.appTop).hom) :=
    surjective_app_top_of_closed_immersion e
  have is_unit_of_matrix_base_change : Function.Surjective ⇑(MvPolynomial.map ((e.appTop).hom) :
      MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤) →+*
        MvPolynomial (Fin n) Γ(A, ⊤)) :=
    MvPolynomial.map_surjective _ h_surj_1
  have h_surj_26 : Function.Surjective ⇑(homogeneous_matrix_action k M n) := homogeneous_matrix_action_surjective k M n
  have hι : Function.Injective ⇑((Scheme.ΓSpecIso B').inv) := by
    intro x y hxy
    have h := congrArg (fun z => (Scheme.ΓSpecIso B').hom z) hxy
    simpa using h
  have key : ∀ p : MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤),
      ((affine_coordinate_specialization k A is_term_of_coordinate_selection M e σ n b).appTop).hom (homogeneous_matrix_action k M n p) =
        (Scheme.ΓSpecIso B').inv
          (MvPolynomial.eval₂ σ.hom b (MvPolynomial.map (e.appTop).hom p)) :=
    fun p => affine_coordinate_evaluation k A is_term_of_coordinate_selection M e σ n b he p
  have rational_function_derivation_identity : RingHom.ker (((affine_coordinate_specialization k A is_term_of_coordinate_selection M e σ n b).appTop).hom.comp
        (homogeneous_matrix_action k M n)) =
      Ideal.comap (MvPolynomial.map ((e.appTop).hom)) (Ideal.span (Set.range rel)) := by
    rw [← hrel]
    ext p
    simp only [RingHom.mem_ker, RingHom.comp_apply, Ideal.mem_comap]
    rw [key p]
    constructor
    · intro h
      have h0 : MvPolynomial.eval₂ σ.hom b (MvPolynomial.map ((e.appTop).hom) p) = 0 := by
        apply hι
        rw [h]
        simp
      simpa [RingHom.mem_ker] using h0
    · intro h
      have h0 : MvPolynomial.eval₂ σ.hom b (MvPolynomial.map ((e.appTop).hom) p) = 0 := by
        simpa [RingHom.mem_ker] using h
      rw [h0]
      simp
  have rat_func_derivation_identity : Ideal.span (Set.range rel) =
      Ideal.map (MvPolynomial.map ((e.appTop).hom)) (Ideal.span (Set.range lift)) := by
    rw [Ideal.map_span]
    congr 1
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun j => (hlift j).symm)
  have step3 : Ideal.comap (MvPolynomial.map ((e.appTop).hom))
        (Ideal.map (MvPolynomial.map ((e.appTop).hom)) (Ideal.span (Set.range lift))) =
      Ideal.span (Set.range lift) ⊔
        RingHom.ker (MvPolynomial.map ((e.appTop).hom) :
          MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤) →+*
            MvPolynomial (Fin n) Γ(A, ⊤)) :=
    Ideal.comap_map_of_surjective _ is_unit_of_matrix_base_change _
  have step4 : RingHom.ker (MvPolynomial.map ((e.appTop).hom) :
        MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤) →+*
          MvPolynomial (Fin n) Γ(A, ⊤)) =
      Ideal.map
        (MvPolynomial.C :
          Γ(affine_space k (ULift.{u} (Fin M)), ⊤) →+*
            MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤))
        (RingHom.ker ((e.appTop).hom)) :=
    MvPolynomial.ker_map _
  have h_loc_24467 : Ideal.comap (homogeneous_matrix_action k M n)
        (RingHom.ker ((affine_coordinate_specialization k A is_term_of_coordinate_selection M e σ n b).appTop).hom) =
      RingHom.ker (((affine_coordinate_specialization k A is_term_of_coordinate_selection M e σ n b).appTop).hom.comp (homogeneous_matrix_action k M n)) := by
    ext p
    simp [RingHom.mem_ker, Ideal.mem_comap]
  have hSC : (homogeneous_matrix_action k M n).comp
      (MvPolynomial.C :
        Γ(affine_space k (ULift.{u} (Fin M)), ⊤) →+*
          MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤))
      = ((affine_projection_left k M n).appTop).hom := by
    ext t
    exact matrix_action_const k M n t
  have main := Ideal.map_comap_of_surjective (homogeneous_matrix_action k M n) h_surj_26
    (RingHom.ker ((affine_coordinate_specialization k A is_term_of_coordinate_selection M e σ n b).appTop).hom)
  rw [h_loc_24467, rational_function_derivation_identity, rat_func_derivation_identity, step3, step4] at main
  rw [← main, Ideal.map_sup, Ideal.map_span, Ideal.map_map, hSC]
  have hrange : (⇑(homogeneous_matrix_action k M n) '' Set.range lift)
      = Set.range (fun j : Fin q => homogeneous_matrix_action k M n (lift j)) := by
    rw [← Set.range_comp]
    rfl
  rw [hrange, sup_comm]

theorem affine_polynomial_evaluation (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (is_term_of_coordinate_selection : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (f : Γ(affine_space k (ULift.{u} (Fin M ⊕ Fin n)), ⊤))
    (hf : IsUnit ((affine_coordinate_specialization k A is_term_of_coordinate_selection M e σ n b).appTop f)) :
    (Opens.map (affine_coordinate_specialization k A is_term_of_coordinate_selection M e σ n b).base).obj
        ((affine_space k (ULift.{u} (Fin M ⊕ Fin n))).basicOpen f) = ⊤ := by
  have h1 : (Opens.map (affine_coordinate_specialization k A is_term_of_coordinate_selection M e σ n b).base).obj
        ((affine_space k (ULift.{u} (Fin M ⊕ Fin n))).basicOpen f) =
      (Spec B').basicOpen ((affine_coordinate_specialization k A is_term_of_coordinate_selection M e σ n b).appTop f) :=
    Scheme.preimage_basicOpen ..
  have h2 : (Spec B').basicOpen ((affine_coordinate_specialization k A is_term_of_coordinate_selection M e σ n b).appTop f) = ⊤ :=
    Scheme.basicOpen_of_isUnit (Spec B') hf
  rw [h1, h2]

end SchemeGeometry_7

end
