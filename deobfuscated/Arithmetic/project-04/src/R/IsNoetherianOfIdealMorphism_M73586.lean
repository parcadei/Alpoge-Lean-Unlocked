import Mathlib
import R.SchemeConstructionAux_M59081
import R.TransitionIsBlowup_M98547
import R.CoordinateEqAppTop_M08729
import R.SchemeHypothesis_M88821
import R.ExistsAffineOpenMem_M62299
import R.SmoothPushforward_M01475
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StageMorphismEqSubschemeInclusion_M80076
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace SchemeGeometry_7

theorem noetherian_of_quasi_compact_locally_finite_type {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] :
    AlgebraicGeometry.IsNoetherian X := by
  have : AlgebraicGeometry.IsLocallyNoetherian X :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace ↥X := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace f
  constructor

theorem noetherian_of_iso {X Y : Scheme.{u}} (e : X ≅ Y)
    [AlgebraicGeometry.IsNoetherian X] :
    AlgebraicGeometry.IsNoetherian Y := by
  have : AlgebraicGeometry.LocallyOfFiniteType e.inv := inferInstance
  have : AlgebraicGeometry.QuasiCompact e.inv := inferInstance
  exact noetherian_of_quasi_compact_locally_finite_type e.inv

theorem noetherian_of_ideal_morphism {X X' : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    {π : X' ⟶ X} {I : X.IdealSheafData} (h : ideal_morphism_condition π I) :
    AlgebraicGeometry.IsNoetherian X' := by
  have : AlgebraicGeometry.IsProper π := scheme_construction_aux.{u} X X' π I h
  have : AlgebraicGeometry.LocallyOfFiniteType π := inferInstance
  have : AlgebraicGeometry.QuasiCompact π := inferInstance
  exact noetherian_of_quasi_compact_locally_finite_type π

theorem ideal_morphism_condition.is_noetherian_of_ideal_morphism {X X' : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    {π : X' ⟶ X} {I : X.IdealSheafData} (h : ideal_morphism_condition π I) :
    AlgebraicGeometry.IsNoetherian X' :=
  noetherian_of_ideal_morphism h

instance affine_space_noetherian (k : Type u) [Field k] (n : Type u) [Finite n] :
    AlgebraicGeometry.IsNoetherian (affine_space k n) := by
  have : IsNoetherianRing ↑(CommRingCat.of (MvPolynomial n k)) :=
    inferInstanceAs (IsNoetherianRing (MvPolynomial n k))
  have : AlgebraicGeometry.IsNoetherian
      (Spec (CommRingCat.of (MvPolynomial n k))) := inferInstance
  exact noetherian_of_iso
    (AlgebraicGeometry.AffineSpace.SpecIso n (CommRingCat.of k)).symm

theorem noetherian_extend_by_product {X : Scheme.{u}} (B : BlowupSequence_1 X)
    [AlgebraicGeometry.IsNoetherian X] (i : ℕ) (hi : i ≤ B.length) :
    AlgebraicGeometry.IsNoetherian (B.extend_by_product i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    exact noetherian_of_iso B.isoZero.symm
  | succ n ih =>
    intro hi
    have hn : n < B.length := hi
    exact @noetherian_of_ideal_morphism (B.extend_by_product n) (B.extend_by_product (n + 1)) (ih (le_of_lt hn)) _ _
      (B.transition_is_blowup n hn)

instance BlowupSequence_1.noetherian_blowup_sequence_top {X : Scheme.{u}} (B : BlowupSequence_1 X)
    [AlgebraicGeometry.IsNoetherian X] : AlgebraicGeometry.IsNoetherian B.top :=
  noetherian_extend_by_product B B.length le_rfl

theorem affine_embedding_stage_bound {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) (i : ℕ)
    (hi : i ≤ S.sum_nat_abs_coeff_le) :
    AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    have : AlgebraicGeometry.IsNoetherian S.base_scheme :=
      affine_space_noetherian k (ULift.{u, 0} (Fin S.dim))
    exact noetherian_of_iso S.blowup_sequence_1.isoZero.symm
  | succ n ih =>
    intro hi
    have hn : n < S.sum_nat_abs_coeff_le := hi
    exact @noetherian_of_ideal_morphism (S.hom_congruence_of_trace_nondegenerate n) (S.hom_congruence_of_trace_nondegenerate (n + 1)) (ih (le_of_lt hn)) _ _
      (S.blowup_sequence_1.transition_is_blowup n hn)

theorem scheme_chart_condition_1 (A : scheme_data_type.{u}) (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) :
    scheme_compatibility_criterion A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous := by
  intro k _ _ Y self_adjoint_lie_projection_reindex _ _ _ _ i hi
  exact affine_embedding_stage_bound (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex) i hi

end SchemeGeometry_7
