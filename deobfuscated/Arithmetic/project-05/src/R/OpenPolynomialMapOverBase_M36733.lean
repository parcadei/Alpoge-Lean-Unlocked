import Mathlib
import R.CoordinateEqAppTop_M08729
import R.ProjectionCompStructure_M24582
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

def open_polynomial_morphism (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    D.toScheme ⟶ affine_space k (ULift.{u, 0} (Fin M ⊕ Fin q)) :=
  AffineSpace.homOfVector
    (D.ι ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin n)))
    (fun i =>
      Sum.elim
        (fun a : Fin M =>
          (ConcreteCategory.hom (Scheme.Hom.appTop D.ι))
            (AffineSpace.coord (Spec (CommRingCat.of k))
              (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n))))
        (fun j : Fin q => (ConcreteCategory.hom (Scheme.Hom.appTop D.ι)) (F j))
        i.down)

theorem open_polynomial_morphism_eq (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    open_polynomial_morphism k M n q F D =
      AffineSpace.homOfVector
        (D.ι ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin n)))
        (fun i =>
          Sum.elim
            (fun a : Fin M =>
              (ConcreteCategory.hom (Scheme.Hom.appTop D.ι))
                (AffineSpace.coord (Spec (CommRingCat.of k))
                  (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n))))
            (fun j : Fin q => (ConcreteCategory.hom (Scheme.Hom.appTop D.ι)) (F j))
            i.down) :=
  rfl

theorem open_polynomial_map_over_base (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    open_polynomial_morphism k M n q F D ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin q)) =
      D.ι ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin n)) := by
  simp [open_polynomial_morphism]

theorem app_left_coordinate (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) (a : Fin M) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (open_polynomial_morphism k M n q F D)))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin q))) =
      (ConcreteCategory.hom (Scheme.Hom.appTop D.ι))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n))) := by
  simp [open_polynomial_morphism]

theorem app_chart_coordinate (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) (j : Fin q) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (open_polynomial_morphism k M n q F D)))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inr j) : ULift.{u, 0} (Fin M ⊕ Fin q))) =
      (ConcreteCategory.hom (Scheme.Hom.appTop D.ι)) (F j) := by
  simp [open_polynomial_morphism]

def affine_chart_principle : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X Y A : Scheme.{u})
    (elimination_ideal : X ⟶ Spec (CommRingCat.of k)) (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k))
    (is_term_of_coordinate_selection : A ⟶ Spec (CommRingCat.of k)) [IsAffine A] [Smooth is_term_of_coordinate_selection]
    [LocallyOfFiniteType is_term_of_coordinate_selection] [QuasiCompact is_term_of_coordinate_selection]
    (i : X ⟶ A) [IsClosedImmersion i], i ≫ is_term_of_coordinate_selection = elimination_ideal →
    ∀ (M : ℕ) (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ],
      ρ ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M)) = is_term_of_coordinate_selection →
    ∀ (r : ℕ) (h : Y ⟶ X) [SmoothOfRelativeDimension r h], h ≫ elimination_ideal = self_adjoint_lie_projection_reindex →
    ∀ y : Y,
      ∃ (V : Y.Opens) (_ : y ∈ V) (_ : IsAffineOpen V)
        (A' : Scheme.{u}) (h_le_2183 : A' ⟶ Spec (CommRingCat.of k)),
        IsAffine A' ∧ Smooth h_le_2183 ∧ LocallyOfFiniteType h_le_2183 ∧ QuasiCompact h_le_2183 ∧
        ∃ g : A' ⟶ A, Smooth g ∧ g ≫ is_term_of_coordinate_selection = h_le_2183 ∧
          ∃ j : V.toScheme ⟶ A', IsClosedImmersion j ∧
            IsPullback j (V.ι ≫ h) g i ∧
            ∃ (n q : ℕ), n = q + r ∧
              ∃ σ : A' ⟶ affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n)),
                IsClosedImmersion σ ∧
                σ ≫ affine_projection_left k M n = g ≫ ρ ∧
                ∃ (F : Fin q →
                    ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj
                      (Opposite.op ⊤)))
                  (Δ : ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj
                      (Opposite.op ⊤))),
                  RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop σ)) =
                      Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appTop (affine_projection_left k M n)))
                        (RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop ρ))) ⊔
                      Ideal.span (Set.range F) ∧
                  σ ⁻¹ᵁ ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) = ⊤ ∧
                  Smooth (open_polynomial_morphism k M n q F
                    ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ))

end SchemeGeometry_7

end
