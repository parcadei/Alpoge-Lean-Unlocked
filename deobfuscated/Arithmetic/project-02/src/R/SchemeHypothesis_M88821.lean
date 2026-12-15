import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.CoordinateEqAppTop_M08729
import R.EtaleCoordinateChart_M97060
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

def scheme_compatibility_1 : Prop :=
  ∀ (k : Type u) [Field k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p],
    ∃ (n : ℕ) (e : Y ⟶ affine_space k (ULift.{u} (Fin n))),
      AlgebraicGeometry.IsClosedImmersion e ∧ is_admissible_center e.ker ∧
        e ≫ structure_morphism_2 k (ULift.{u} (Fin n)) = p

def scheme_invariance : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ),
    ideal_sheaves_over_field (structure_morphism_2 k (ULift.{u} (Fin n)))
      ([] : List (affine_space k (ULift.{u} (Fin n))).IdealSheafData)

def scheme_hypothesis : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ),
    AlgebraicGeometry.Smooth (structure_morphism_2 k (ULift.{u} (Fin n)))

def scheme_tower_condition_1 : Prop :=
  ∀ (k : Type u) [Field k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p] (n m : ℕ)
    (e₁ : Y ⟶ affine_space k (ULift.{u} (Fin n)))
    [AlgebraicGeometry.IsClosedImmersion e₁]
    (e₂ : Y ⟶ affine_space k (ULift.{u} (Fin m)))
    [AlgebraicGeometry.IsClosedImmersion e₂],
    e₁ ≫ structure_morphism_2 k (ULift.{u} (Fin n)) = p →
    e₂ ≫ structure_morphism_2 k (ULift.{u} (Fin m)) = p →
    ∃ Φ : affine_space k (ULift.{u} (Fin n ⊕ Fin m)) ≅
            affine_space k (ULift.{u} (Fin n ⊕ Fin m)),
      Φ.hom ≫ structure_morphism_2 k (ULift.{u} (Fin n ⊕ Fin m)) =
          structure_morphism_2 k (ULift.{u} (Fin n ⊕ Fin m)) ∧
        AffineSpace.homOfVector p (left_affine_coordinates n m e₁) ≫ Φ.hom =
          AffineSpace.homOfVector p (right_affine_coordinates n m e₂)

abbrev affine_blowup_sequence_family : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], BlowupSequence_1 Y

def blowup_compatibility_of_affine_open (R : affine_blowup_sequence_family.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) (coordinate_condition_comp : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType coordinate_condition_comp] [AlgebraicGeometry.QuasiCompact coordinate_condition_comp]
    [AlgebraicGeometry.IsReduced V] [AlgebraicGeometry.IsAffine V]
    (φ : V ⟶ Y) [AlgebraicGeometry.IsOpenImmersion φ],
    φ ≫ self_adjoint_lie_projection_reindex = coordinate_condition_comp → compatible_blowup_sequences φ (R k V coordinate_condition_comp) (R k Y self_adjoint_lie_projection_reindex)

def scheme_relation_condition (R : affine_blowup_sequence_family.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y W : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) (ad_mul_vec_decomposition : W ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType ad_mul_vec_decomposition] [AlgebraicGeometry.QuasiCompact ad_mul_vec_decomposition]
    [AlgebraicGeometry.IsReduced W] [AlgebraicGeometry.IsAffine W]
    (φ : W ⟶ Y) [AlgebraicGeometry.Etale φ],
    φ ≫ self_adjoint_lie_projection_reindex = ad_mul_vec_decomposition → (∀ y : ↥Y, ∃ w : ↥W, φ.base w = y) →
    scheme_data_compatible φ (R k W ad_mul_vec_decomposition) (R k Y self_adjoint_lie_projection_reindex)

def scheme_family_admissible (R : affine_blowup_sequence_family.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (K : Type u) [Field K] [CharZero K] [Algebra k K]
    [AlgebraicGeometry.IsReduced (stable_under_base_changed_endomorphism p K)]
    [AlgebraicGeometry.IsAffine (stable_under_base_changed_endomorphism p K)],
    scheme_data_compatible (base_change_projection p K)
      (R K (stable_under_base_changed_endomorphism p K) (base_change_projection_2 p K)) (R k Y p)

def blowup_sequence_condition (R : affine_blowup_sequence_family.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (B : BlowupSequence_1 Y) : Prop :=
  ∀ (W : Scheme.{u}) (q : W ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    [AlgebraicGeometry.IsReduced W] [AlgebraicGeometry.IsAffine W]
    (φ : W ⟶ Y) [AlgebraicGeometry.Etale φ],
    φ ≫ p = q → (∀ y : ↥Y, ∃ w : ↥W, φ.base w = y) → scheme_data_compatible φ (R k W q) B

def scheme_resolution_condition_11 (R : affine_blowup_sequence_family.{u}) : Prop :=
  scheme_relation_condition R →
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y],
    ∃ B : BlowupSequence_1 Y, (∀ i, i < B.length → B.center i ≠ ⊤) ∧ blowup_sequence_condition R k Y p B

def resolution_condition (R : affine_blowup_sequence_family.{u}) : Prop :=
  blowup_compatibility_of_affine_open R → scheme_family_admissible R →
  ∀ F : scheme_family.{u},
    (∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
      [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
      blowup_sequence_condition R k X f (F k X f)) →
    resolution_condition_3 F

end SchemeGeometry_7
