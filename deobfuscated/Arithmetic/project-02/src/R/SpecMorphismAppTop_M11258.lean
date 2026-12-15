import Mathlib
import R.LiftUnique_M92452
import R.CoordinateEqAppTop_M08729
import R.ProjectionCompStructure_M24582
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

def affine_morphism_from_sections (A : Scheme.{u}) [AlgebraicGeometry.IsAffine A] {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') : Spec B' ⟶ A :=
  Spec.map σ ≫ A.isoSpec.inv

@[simp]
theorem spec_morphism_app_top (A : Scheme.{u}) [AlgebraicGeometry.IsAffine A]
    {B' : CommRingCat.{u}} (σ : Γ(A, ⊤) ⟶ B') (s : Γ(A, ⊤)) :
    (affine_morphism_from_sections A σ).appTop s = (Scheme.ΓSpecIso B').inv (σ s) := by
  have hcomp : affine_morphism_from_sections A σ ≫ A.isoSpec.hom = Spec.map σ := by
    simp [affine_morphism_from_sections]
  have h : (Scheme.ΓSpecIso Γ(A, ⊤)).hom ≫ (affine_morphism_from_sections A σ).appTop
      = (Spec.map σ).appTop := by
    rw [← Scheme.toSpecΓ_appTop, ← Scheme.isoSpec_hom, ← Scheme.Hom.comp_appTop, hcomp]
  have h3 : (affine_morphism_from_sections A σ).appTop = σ ≫ (Scheme.ΓSpecIso B').inv := by
    rw [← cancel_epi (Scheme.ΓSpecIso Γ(A, ⊤)).hom, Scheme.ΓSpecIso_inv_naturality,
      Iso.hom_inv_id_assoc]
    exact h
  rw [h3, CommRingCat.comp_apply]

def affine_coordinate_specialization (k : Type u) [Field k] (A : Scheme.{u}) [AlgebraicGeometry.IsAffine A]
    (is_term_of_coordinate_selection : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B') :
    Spec B' ⟶ affine_space k (ULift.{u} (Fin M ⊕ Fin n)) :=
  AffineSpace.homOfVector (affine_morphism_from_sections A σ ≫ is_term_of_coordinate_selection)
    (fun i =>
      Sum.elim
        (fun a : Fin M =>
          (affine_morphism_from_sections A σ ≫ e).appTop
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up a)))
        (fun j : Fin n => (Scheme.ΓSpecIso B').inv (b j))
        i.down)

@[simp]
theorem affine_coordinate_family_image (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (is_term_of_coordinate_selection : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B') :
    affine_coordinate_specialization k A is_term_of_coordinate_selection M e σ n b ≫ structure_morphism_2 k (ULift.{u} (Fin M ⊕ Fin n)) =
      affine_morphism_from_sections A σ ≫ is_term_of_coordinate_selection := by
  simp [affine_coordinate_specialization]

@[simp]
theorem affine_coordinate_base_change (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (is_term_of_coordinate_selection : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B') (a : Fin M) :
    (affine_coordinate_specialization k A is_term_of_coordinate_selection M e σ n b).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n))) =
      (affine_morphism_from_sections A σ ≫ e).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up a)) := by
  simp [affine_coordinate_specialization]

@[simp]
theorem affine_coordinate_extension (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (is_term_of_coordinate_selection : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B') (j : Fin n) :
    (affine_coordinate_specialization k A is_term_of_coordinate_selection M e σ n b).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n))) =
      (Scheme.ΓSpecIso B').inv (b j) := by
  simp [affine_coordinate_specialization]

theorem affine_coordinate_extension_unique (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (is_term_of_coordinate_selection : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (he : e ≫ structure_morphism_2 k (ULift.{u} (Fin M)) = is_term_of_coordinate_selection) :
    affine_coordinate_specialization k A is_term_of_coordinate_selection M e σ n b ≫ affine_projection_left k M n = affine_morphism_from_sections A σ ≫ e := by
  refine AffineSpace.hom_ext ?_ ?_
  · simp [he]
  · rintro ⟨a⟩
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, affine_coord_inl,
      affine_coordinate_base_change]

theorem closed_immersion_coordinate_lift (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (is_term_of_coordinate_selection : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (he : e ≫ structure_morphism_2 k (ULift.{u} (Fin M)) = is_term_of_coordinate_selection)
    (hgen : ∀ x : B', ∃ p : MvPolynomial (Fin n) Γ(A, ⊤),
      MvPolynomial.eval₂ σ.hom b p = x) :
    Function.Surjective ⇑((affine_coordinate_specialization k A is_term_of_coordinate_selection M e σ n b).appTop) := by
  have hsurj : Function.Surjective ⇑(e.appTop) :=
    (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine e).2
  have h_loc_10773 : affine_coordinate_specialization k A is_term_of_coordinate_selection M e σ n b ≫ affine_projection_left k M n
      = affine_morphism_from_sections A σ ≫ e := affine_coordinate_extension_unique k A is_term_of_coordinate_selection M e σ n b he
  have h_loc_2874 : ∀ s : Γ(A, ⊤), ∃ P, (affine_coordinate_specialization k A is_term_of_coordinate_selection M e σ n b).appTop P
      = (Scheme.ΓSpecIso B').inv (σ s) := by
    intro s
    obtain ⟨P, hPs⟩ := hsurj s
    refine ⟨(affine_projection_left k M n).appTop P, ?_⟩
    have h2 := congrArg
      (fun g : Spec B' ⟶ affine_space k (ULift.{u} (Fin M)) => g.appTop P) h_loc_10773
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h2
    rw [h2, hPs, spec_morphism_app_top]
  have key : ∀ p : MvPolynomial (Fin n) Γ(A, ⊤), ∃ P,
      (affine_coordinate_specialization k A is_term_of_coordinate_selection M e σ n b).appTop P
        = (Scheme.ΓSpecIso B').inv (MvPolynomial.eval₂ σ.hom b p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C s =>
        obtain ⟨P, hP⟩ := h_loc_2874 s
        refine ⟨P, ?_⟩
        rw [MvPolynomial.eval₂_C]
        exact hP
    | add p q hp hq =>
        obtain ⟨P, hP⟩ := hp
        obtain ⟨Q, hQ⟩ := hq
        refine ⟨P + Q, ?_⟩
        rw [map_add, MvPolynomial.eval₂_add, map_add, hP, hQ]
    | mul_X p j hp =>
        obtain ⟨P, hP⟩ := hp
        refine ⟨P * AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n)), ?_⟩
        rw [map_mul, hP, affine_coordinate_extension, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_X, map_mul]
  intro y
  obtain ⟨p, hp⟩ := hgen ((Scheme.ΓSpecIso B').hom y)
  obtain ⟨P, hP⟩ := key p
  refine ⟨P, ?_⟩
  rw [hP, hp]
  simp

theorem closed_immersion_coordinate_generation (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (is_term_of_coordinate_selection : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ affine_space k (ULift.{u} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (he : e ≫ structure_morphism_2 k (ULift.{u} (Fin M)) = is_term_of_coordinate_selection)
    (hgen : ∀ x : B', ∃ p : MvPolynomial (Fin n) Γ(A, ⊤),
      MvPolynomial.eval₂ σ.hom b p = x) :
    AlgebraicGeometry.IsClosedImmersion (affine_coordinate_specialization k A is_term_of_coordinate_selection M e σ n b) :=
  AlgebraicGeometry.IsClosedImmersion.of_surjective_of_isAffine _
    (closed_immersion_coordinate_lift k A is_term_of_coordinate_selection M e σ n b he hgen)

end SchemeGeometry_7

end
