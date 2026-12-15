import Mathlib
import R.CompBaseApply_M09175
import R.TransitionIsBlowup_M98547
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StageStructureEq_M75610
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemeGeometry_7

namespace AffineEmbeddingData

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
  (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex)

def stage_support_maps_into_nonsmooth_locus : Prop :=
  ∀ i, i < S.sum_nat_abs_coeff_le → ∀ p : ↥(S.indexed_scheme i),
    p ∈ (((S.stage_ideal_2 i).support : TopologicalSpace.Closeds ↥(S.indexed_scheme i)) :
        Set ↥(S.indexed_scheme i)) →
      (S.transition_morphism_1 i ≫ S.initial_scheme_morphism).base p ∈
        ((nonsmooth_locus self_adjoint_lie_projection_reindex : TopologicalSpace.Closeds ↥Y) : Set ↥Y)

def stage_to_target (j : ℕ) : S.stage_scheme_2 j ⟶ Y :=
  Nat.rec (motive := fun j => S.stage_scheme_2 j ⟶ Y) S.initial_scheme_iso.hom
    (fun j ih => S.uniform_bound_of_monic_family j ≫ ih) j

@[simp] theorem tower_projection_zero : S.stage_to_target 0 = S.initial_scheme_iso.hom := rfl

@[simp] theorem stage_projection_succ (j : ℕ) :
    S.stage_to_target (j + 1) = S.uniform_bound_of_monic_family j ≫ S.stage_to_target j := rfl

theorem stage_map_eq_blowup_structure (h : S.ideal_sheaf_resolution_condition) (j : ℕ) :
    S.stage_to_target j = (S.blowup_sequence h).structure_morphism_to_spec j := by
  induction j with
  | zero =>
      show S.initial_scheme_iso.hom = (S.blowup_sequence h).structure_morphism_to_spec 0
      rw [(S.blowup_sequence h).structure_morphism_zero]
      rfl
  | succ j ih =>
      have hb : (S.blowup_sequence h).transition_map j = S.uniform_bound_of_monic_family j := S.tower_map_succ_op j
      rw [stage_projection_succ, ih, (S.blowup_sequence h).structure_morphism_succ_1, hb]
      rfl

theorem stage_inl_structure_comm (j : ℕ) :
    (coprod.inl : S.indexed_scheme j ⟶ S.stage_scheme_2 j) ≫ S.stage_to_target j =
      S.transition_morphism_1 j ≫ S.initial_scheme_morphism := by
  induction j with
  | zero =>
      show (coprod.inl : S.indexed_scheme 0 ⟶ S.stage_scheme_2 0) ≫ S.initial_scheme_iso.hom
          = 𝟙 (S.indexed_scheme 0) ≫ S.initial_scheme_morphism
      rw [Category.id_comp, initial_map_eq_inl_comp]
  | succ j ih =>
      rw [stage_projection_succ, ← Category.assoc, S.coprod_inl_transition j, Category.assoc, ih,
        transition_succ, Category.assoc]

theorem blowup_condition_of_compatibility (h : S.ideal_sheaf_resolution_condition)
    (hc : S.resolution_compatibility_1 h) : S.stage_support_maps_into_nonsmooth_locus := by
  intro i hi p hp
  have : AlgebraicGeometry.QuasiCompact (S.stage_ideal_2 i).subschemeι := inferInstance
  have : AlgebraicGeometry.QuasiCompact
      ((S.stage_ideal_2 i).subschemeι ≫ (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i)) :=
    inferInstance
  have hcomap : (S.stage_ideal_sheaf_1 i).comap (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i)
      = S.stage_ideal_2 i := by
    have hk := ker_comp_inl_comap (Y := S.stage_scheme i) (S.stage_ideal_2 i).subschemeι
    rw [Scheme.IdealSheafData.ker_subschemeι] at hk
    exact hk
  have hp2 : p ∈ ((S.stage_ideal_sheaf_1 i).comap
      (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i)).support := by
    rw [hcomap]
    exact hp
  have hp3 : (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i).base p
      ∈ (S.stage_ideal_sheaf_1 i).support :=
    AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_of_mem_support.mp hp2
  have hmem := hc i hi _ hp3
  have e : (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i) ≫ (S.blowup_sequence h).structure_morphism_to_spec i
      = S.transition_morphism_1 i ≫ S.initial_scheme_morphism := by
    rw [← S.stage_map_eq_blowup_structure h i]
    exact S.stage_inl_structure_comm i
  have key : ((S.blowup_sequence h).structure_morphism_to_spec i).base
      ((coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i).base p)
      = (S.transition_morphism_1 i ≫ S.initial_scheme_morphism).base p :=
    congrArg (fun g : S.indexed_scheme i ⟶ Y => g.base p) e
  rw [← key]
  exact hmem

end AffineEmbeddingData

end SchemeGeometry_7

end
