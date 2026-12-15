import Mathlib
import R.AffineTargetData_M21731

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

structure AffineMorphismGerm {k : Type u} [Field k] [CharZero k] {Y V : Scheme.{u}}
    {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} {coordinate_condition_comp : V ⟶ Spec (CommRingCat.of k)}
    (G : AffineTargetData k Y self_adjoint_lie_projection_reindex) (H : AffineTargetData k V coordinate_condition_comp) (u : V ⟶ Y) (y : ↥V) where
  func : Γ(H.base_scheme, ⊤)
  mem_domain : y ∈ (H.emb ⁻¹ᵁ H.base_scheme.basicOpen func)
  base_scheme : Scheme.{u}
  structure_morphism_1 : base_scheme ⟶ Spec (CommRingCat.of k)
  is_affine : AlgebraicGeometry.IsAffine base_scheme
  smooth_morphism : AlgebraicGeometry.Smooth structure_morphism_1
  locally_of_finite_type : AlgebraicGeometry.LocallyOfFiniteType structure_morphism_1
  quasi_compact_1 : AlgebraicGeometry.QuasiCompact structure_morphism_1
  restrict_basic_open : base_scheme ⟶ G.base_scheme
  instance_eq_inferred : AlgebraicGeometry.Smooth restrict_basic_open
  comp_eq : restrict_basic_open ≫ G.structure_morphism_1 = structure_morphism_1
  scalar_eq_zero_of_tangent_relation : (H.emb ⁻¹ᵁ H.base_scheme.basicOpen func).toScheme ⟶ base_scheme
  scheme_compatibility_3 : AlgebraicGeometry.IsClosedImmersion scalar_eq_zero_of_tangent_relation
  isPullback :
    CategoryTheory.IsPullback scalar_eq_zero_of_tangent_relation ((H.emb ⁻¹ᵁ H.base_scheme.basicOpen func).ι ≫ u) restrict_basic_open
      G.emb

namespace AffineMorphismGerm

variable {k : Type u} [Field k] [CharZero k] {Y V : Scheme.{u}}
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} {coordinate_condition_comp : V ⟶ Spec (CommRingCat.of k)}
  {G : AffineTargetData k Y self_adjoint_lie_projection_reindex} {H : AffineTargetData k V coordinate_condition_comp} {u : V ⟶ Y} {y : ↥V}

abbrev period_coordinate_locus (C : AffineMorphismGerm G H u y) : V.Opens :=
  H.emb ⁻¹ᵁ H.base_scheme.basicOpen C.func

instance is_affine_base_scheme (C : AffineMorphismGerm G H u y) :
    AlgebraicGeometry.IsAffine C.base_scheme := C.is_affine

instance smooth_structure_morphism (C : AffineMorphismGerm G H u y) :
    AlgebraicGeometry.Smooth C.structure_morphism_1 := C.smooth_morphism

instance locally_of_finite_type_structure (C : AffineMorphismGerm G H u y) :
    AlgebraicGeometry.LocallyOfFiniteType C.structure_morphism_1 :=
  C.locally_of_finite_type

instance quasi_compact_structure (C : AffineMorphismGerm G H u y) :
    AlgebraicGeometry.QuasiCompact C.structure_morphism_1 := C.quasi_compact_1

instance smooth_restrict_basic_open (C : AffineMorphismGerm G H u y) :
    AlgebraicGeometry.Smooth C.restrict_basic_open := C.instance_eq_inferred

instance closed_immersion_tangent_relation (C : AffineMorphismGerm G H u y) :
    AlgebraicGeometry.IsClosedImmersion C.scalar_eq_zero_of_tangent_relation := C.scheme_compatibility_3

theorem affine_germ_locus_is_affine [AlgebraicGeometry.IsAffine V]
    (C : AffineMorphismGerm G H u y) :
    AlgebraicGeometry.IsAffineOpen C.period_coordinate_locus := by
  show AlgebraicGeometry.IsAffineOpen (H.emb ⁻¹ᵁ H.base_scheme.basicOpen C.func)
  have h : (H.emb ⁻¹ᵁ H.base_scheme.basicOpen C.func) = V.basicOpen (H.emb.app ⊤ C.func) :=
    Scheme.preimage_basicOpen H.emb C.func
  rw [h]
  exact (isAffineOpen_top V).basicOpen _

theorem coordinate_locus_pullback (C : AffineMorphismGerm G H u y) :
    CategoryTheory.IsPullback
      (AlgebraicGeometry.morphismRestrict H.emb (H.base_scheme.basicOpen C.func))
      C.period_coordinate_locus.ι (H.base_scheme.basicOpen C.func).ι H.emb :=
  AlgebraicGeometry.isPullback_morphismRestrict H.emb (H.base_scheme.basicOpen C.func)

end AffineMorphismGerm

end SchemeGeometry_7

end
