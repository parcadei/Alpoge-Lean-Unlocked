import Mathlib
import R.CoordinateEqAppTop_M08729
import R.RelativeDimensionIffLocalCharts_M59985

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

def scheme_resolution_condition_1 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X Y A : Scheme.{u})
    (elimination_ideal : X ⟶ Spec (CommRingCat.of k)) (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k))
    (is_term_of_coordinate_selection : A ⟶ Spec (CommRingCat.of k)) [IsAffine A] [Smooth is_term_of_coordinate_selection]
    [LocallyOfFiniteType is_term_of_coordinate_selection] [QuasiCompact is_term_of_coordinate_selection]
    (i : X ⟶ A) [IsClosedImmersion i], i ≫ is_term_of_coordinate_selection = elimination_ideal →
    ∀ (M c : ℕ) (ρ : A ⟶ affine_space k (ULift.{u} (Fin M))) [IsClosedImmersion ρ],
      ρ ≫ structure_morphism_2 k (ULift.{u} (Fin M)) = is_term_of_coordinate_selection →
      relative_dimension_condition (structure_morphism_2 k (ULift.{u} (Fin M))) ρ c →
    ∀ (r : ℕ) (h : Y ⟶ X) [SmoothOfRelativeDimension r h], h ≫ elimination_ideal = self_adjoint_lie_projection_reindex →
    ∀ y : Y,
      ∃ (V : Y.Opens) (_ : y ∈ V) (_ : IsAffineOpen V)
        (A' : Scheme.{u}) (h_le_2183 : A' ⟶ Spec (CommRingCat.of k)),
        IsAffine A' ∧ Smooth h_le_2183 ∧ LocallyOfFiniteType h_le_2183 ∧ QuasiCompact h_le_2183 ∧
        ∃ g : A' ⟶ A, Smooth g ∧ g ≫ is_term_of_coordinate_selection = h_le_2183 ∧
          ∃ j : V.toScheme ⟶ A', IsClosedImmersion j ∧
            IsPullback j (V.ι ≫ h) g i ∧
            ∃ N₀ : ℕ, r ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
              ∃ σ : A' ⟶ affine_space k (ULift.{u} (Fin (M + N))),
                IsClosedImmersion σ ∧
                σ ≫ structure_morphism_2 k (ULift.{u} (Fin (M + N))) = h_le_2183 ∧
                relative_dimension_condition
                  (structure_morphism_2 k (ULift.{u} (Fin (M + N)))) σ (c + (N - r))

end SchemeGeometry_7

end
