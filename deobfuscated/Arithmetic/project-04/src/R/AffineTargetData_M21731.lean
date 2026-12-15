import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.EtaleCoordinateChart_M97060
import R.SchemeHypothesis_M88821
import R.PropertyOfPullback_M40490
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem locally_finite_type_base_change {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    (K : Type u) [Field K] [Algebra k K] :
    AlgebraicGeometry.LocallyOfFiniteType (base_change_projection_2 p K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback p (spec_algebra_map k K))
    (inferInstanceAs (AlgebraicGeometry.LocallyOfFiniteType p))

theorem quasi_compact_base_change_1 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.QuasiCompact p]
    (K : Type u) [Field K] [Algebra k K] :
    AlgebraicGeometry.QuasiCompact (base_change_projection_2 p K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback p (spec_algebra_map k K))
    (inferInstanceAs (AlgebraicGeometry.QuasiCompact p))

theorem smooth_base_change_projection {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (K : Type u) [Field K] [Algebra k K] :
    AlgebraicGeometry.Smooth (base_change_projection_2 p K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback p (spec_algebra_map k K))
    (inferInstanceAs (AlgebraicGeometry.Smooth p))

structure AffineTargetData (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) where
  base_scheme : Scheme.{u}
  structure_morphism_1 : base_scheme ⟶ Spec (CommRingCat.of k)
  emb : Y ⟶ base_scheme
  is_affine : AlgebraicGeometry.IsAffine base_scheme
  smooth_morphism : AlgebraicGeometry.Smooth structure_morphism_1
  locally_of_finite_type : AlgebraicGeometry.LocallyOfFiniteType structure_morphism_1
  quasi_compact_1 : AlgebraicGeometry.QuasiCompact structure_morphism_1
  is_closed_immersion_1 : AlgebraicGeometry.IsClosedImmersion emb
  scheme_witness_spec : is_admissible_center emb.ker
  comp_eq : emb ≫ structure_morphism_1 = p
  chosen_scheme_property : ideal_sheaves_over_field structure_morphism_1 ([] : List base_scheme.IdealSheafData)

namespace AffineTargetData

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)}

instance is_affine_base_scheme (D : AffineTargetData k Y p) :
    AlgebraicGeometry.IsAffine D.base_scheme := D.is_affine

instance smooth_structure_morphism (D : AffineTargetData k Y p) :
    AlgebraicGeometry.Smooth D.structure_morphism_1 := D.smooth_morphism

instance locally_of_finite_type_structure (D : AffineTargetData k Y p) :
    AlgebraicGeometry.LocallyOfFiniteType D.structure_morphism_1 :=
  D.locally_of_finite_type

instance quasi_compact_structure (D : AffineTargetData k Y p) :
    AlgebraicGeometry.QuasiCompact D.structure_morphism_1 := D.quasi_compact_1

instance closed_immersion_model_embedding (D : AffineTargetData k Y p) :
    AlgebraicGeometry.IsClosedImmersion D.emb := D.is_closed_immersion_1

end AffineTargetData

def relative_scheme_data {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (A : Scheme.{u}) [AlgebraicGeometry.IsAffine A]
    (q : A ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (e : Y ⟶ A) [AlgebraicGeometry.IsClosedImmersion e]
    (exists_det_difference_representation : is_admissible_center e.ker) (hcomp : e ≫ q = p)
    (h_loc_23664 : ideal_sheaves_over_field q ([] : List A.IdealSheafData)) :
    AffineTargetData k Y p where
  base_scheme := A
  structure_morphism_1 := q
  emb := e
  is_affine := inferInstance
  smooth_morphism := inferInstance
  locally_of_finite_type := inferInstance
  quasi_compact_1 := inferInstance
  is_closed_immersion_1 := inferInstance
  scheme_witness_spec := exists_det_difference_representation
  comp_eq := hcomp
  chosen_scheme_property := h_loc_23664

namespace AffineTargetData

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)}

private theorem base_change_structure_comp (D : AffineTargetData k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    (base_change_projection p K ≫ D.emb) ≫ D.structure_morphism_1 =
      base_change_projection_2 p K ≫ spec_algebra_map k K := by
  rw [Category.assoc, D.comp_eq]
  exact pullback.condition

def base_changed_morphism (D : AffineTargetData k Y p) (K : Type u) [Field K] [Algebra k K] :
    stable_under_base_changed_endomorphism p K ⟶ stable_under_base_changed_endomorphism D.structure_morphism_1 K :=
  pullback.lift (base_change_projection p K ≫ D.emb) (base_change_projection_2 p K)
    (base_change_structure_comp D K)

@[simp]
theorem base_change_embedding_comp (D : AffineTargetData k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    D.base_changed_morphism K ≫ base_change_projection D.structure_morphism_1 K = base_change_projection p K ≫ D.emb :=
  pullback.lift_fst _ _ _

@[simp]
theorem base_change_map_comp_projection (D : AffineTargetData k Y p) (K : Type u)
    [Field K] [Algebra k K] :
    D.base_changed_morphism K ≫ base_change_projection_2 D.structure_morphism_1 K = base_change_projection_2 p K :=
  pullback.lift_snd _ _ _

theorem embedding_base_change_pullback (D : AffineTargetData k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    IsPullback (D.base_changed_morphism K) (base_change_projection p K) (base_change_projection D.structure_morphism_1 K)
      D.emb := by
  have h_loc_15676 : IsPullback (D.base_changed_morphism K ≫ base_change_projection_2 D.structure_morphism_1 K)
      (base_change_projection p K) (spec_algebra_map k K) (D.emb ≫ D.structure_morphism_1) := by
    rw [base_change_map_comp_projection D K, D.comp_eq]
    exact (IsPullback.of_hasPullback p (spec_algebra_map k K)).flip
  exact IsPullback.of_right h_loc_15676 (base_change_embedding_comp D K)
    (IsPullback.of_hasPullback D.structure_morphism_1 (spec_algebra_map k K)).flip

theorem closed_immersion_base_change_map (D : AffineTargetData k Y p) (K : Type u) [Field K]
    [Algebra k K] : AlgebraicGeometry.IsClosedImmersion (D.base_changed_morphism K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (embedding_base_change_pullback D K).flip D.is_closed_immersion_1

instance closed_immersion_field_extension (D : AffineTargetData k Y p) (K : Type u) [Field K]
    [Algebra k K] : AlgebraicGeometry.IsClosedImmersion (D.base_changed_morphism K) :=
  closed_immersion_base_change_map D K

theorem is_affine_base_change_1 (D : AffineTargetData k Y p) (K : Type u) [Field K]
    [Algebra k K] : AlgebraicGeometry.IsAffine (stable_under_base_changed_endomorphism D.structure_morphism_1 K) :=
  is_affine_base_change D.structure_morphism_1 K

theorem smooth_base_change_projection_1 (D : AffineTargetData k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    AlgebraicGeometry.Smooth (base_change_projection_2 D.structure_morphism_1 K) :=
  smooth_base_change_projection D.structure_morphism_1 K

theorem locally_of_finite_type_base_change (D : AffineTargetData k Y p) (K : Type u)
    [Field K] [Algebra k K] :
    AlgebraicGeometry.LocallyOfFiniteType (base_change_projection_2 D.structure_morphism_1 K) :=
  locally_finite_type_base_change D.structure_morphism_1 K

theorem quasi_compact_base_change (D : AffineTargetData k Y p) (K : Type u)
    [Field K] [Algebra k K] :
    AlgebraicGeometry.QuasiCompact (base_change_projection_2 D.structure_morphism_1 K) :=
  quasi_compact_base_change_1 D.structure_morphism_1 K

def base_change_ideal_data (D : AffineTargetData k Y p) (K : Type u) [Field K] [CharZero K]
    [Algebra k K]
    (exists_det_difference_representation : is_admissible_center (D.base_changed_morphism K).ker)
    (h_loc_23664 : ideal_sheaves_over_field (base_change_projection_2 D.structure_morphism_1 K)
      ([] : List (stable_under_base_changed_endomorphism D.structure_morphism_1 K).IdealSheafData)) :
    AffineTargetData K (stable_under_base_changed_endomorphism p K) (base_change_projection_2 p K) where
  base_scheme := stable_under_base_changed_endomorphism D.structure_morphism_1 K
  structure_morphism_1 := base_change_projection_2 D.structure_morphism_1 K
  emb := D.base_changed_morphism K
  is_affine := is_affine_base_change_1 D K
  smooth_morphism := smooth_base_change_projection_1 D K
  locally_of_finite_type := locally_of_finite_type_base_change D K
  quasi_compact_1 := quasi_compact_base_change D K
  is_closed_immersion_1 := closed_immersion_base_change_map D K
  scheme_witness_spec := exists_det_difference_representation
  comp_eq := base_change_map_comp_projection D K
  chosen_scheme_property := h_loc_23664

end AffineTargetData

abbrev scheme_tower_data : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], AffineTargetData k Y p → BlowupSequence_1 Y

abbrev resolution_data_type : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], AffineTargetData k Y p

def scheme_tower_data.combine_scheme_rules (R : scheme_tower_data.{u}) (S : resolution_data_type.{u}) :
    affine_blowup_sequence_family.{u} :=
  fun k _ _ Y p _ _ _ _ => R k Y p (S k Y p)

@[simp]
theorem scheme_tower_data.finite_type_scheme_condition (R : scheme_tower_data.{u}) (S : resolution_data_type.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    R.combine_scheme_rules S k Y p = R k Y p (S k Y p) := rfl

def scheme_tower_data.resolution_invariance (R : scheme_tower_data.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : AffineTargetData k Y p) (i : ℕ),
    i < (R k Y p D).length → (R k Y p D).center i ≠ ⊤

def scheme_tower_data.resolution_compatibility (R : scheme_tower_data.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y Y' : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (p' : Y' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p'] [AlgebraicGeometry.QuasiCompact p']
    [AlgebraicGeometry.IsReduced Y'] [AlgebraicGeometry.IsAffine Y']
    (D : AffineTargetData k Y p) (D' : AffineTargetData k Y' p')
    (φ : D'.base_scheme ⟶ D.base_scheme) [AlgebraicGeometry.Smooth φ] (ψ : Y' ⟶ Y),
    φ ≫ D.structure_morphism_1 = D'.structure_morphism_1 →
    IsPullback D'.emb ψ φ D.emb →
    compatible_blowup_sequences ψ (R k Y' p' D') (R k Y p D)

def scheme_tower_data.scheme_family_admissible (R : scheme_tower_data.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : AffineTargetData k Y p) (K : Type u) [Field K]
    [CharZero K] [Algebra k K] [AlgebraicGeometry.IsReduced (stable_under_base_changed_endomorphism p K)]
    (exists_det_difference_representation : is_admissible_center (D.base_changed_morphism K).ker)
    (h_loc_23664 : ideal_sheaves_over_field (base_change_projection_2 D.structure_morphism_1 K)
      ([] : List (stable_under_base_changed_endomorphism D.structure_morphism_1 K).IdealSheafData)),
    haveI : AlgebraicGeometry.IsAffine (stable_under_base_changed_endomorphism p K) := is_affine_base_change p K
    haveI : AlgebraicGeometry.LocallyOfFiniteType (base_change_projection_2 p K) :=
      locally_finite_type_base_change p K
    haveI : AlgebraicGeometry.QuasiCompact (base_change_projection_2 p K) :=
      quasi_compact_base_change_1 p K
    scheme_data_compatible (base_change_projection p K)
      (R K (stable_under_base_changed_endomorphism p K) (base_change_projection_2 p K) (D.base_change_ideal_data K exists_det_difference_representation h_loc_23664))
      (R k Y p D)

end SchemeGeometry_7

end
