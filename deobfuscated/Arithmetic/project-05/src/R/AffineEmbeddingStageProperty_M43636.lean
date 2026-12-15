import Mathlib
import R.IsNoetherianOfIdealMorphism_M73586
import R.TransitionIsBlowup_M98547
import R.SmoothCompOfCenterCondition_M40120
import R.TransformBoundaryLength_M82921
import R.EtaleCoordinateChart_M97060
import R.IdealSheavesNilOfSmooth_M93428
import R.SchemeHypothesis_M88821
import R.SmoothPushforward_M01475
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StageStructureEq_M75610
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem affine_embedding_compatibility {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) :
    S.scheme_tower_condition_2 := by
  intro i hi
  exact S.initial_embedded_data.boundary_open_subscheme_property i hi

private theorem affine_embedding_stage_property_1 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) :
    ∀ i, i ≤ S.sum_nat_abs_coeff_le → AlgebraicGeometry.Smooth (S.stage_structure_morphism i) := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth S.structure_morphism_1 := S.smooth_affine_space
      rw [AffineEmbeddingData.stage_structure_eq, BlowupSequence_1.structure_morphism_zero]
      infer_instance
  | succ n ih =>
      intro hn
      have hlt : n < S.sum_nat_abs_coeff_le := hn
      have h_le_2947 : AlgebraicGeometry.Smooth (S.blowup_sequence_1.structure_morphism_to_spec n ≫ S.structure_morphism_1) :=
        ih (Nat.le_of_lt hlt)
      have h_loc_11651 : boundary_resolution_condition (S.blowup_sequence_1.structure_morphism_to_spec n ≫ S.structure_morphism_1) (S.blowup_sequence_1.center n)
          (S.initial_embedded_data.boundary n) := S.initial_embedded_data.boundary_open_subscheme_property n hlt
      have hb : ideal_morphism_condition (S.blowup_sequence_1.transition_map n) (S.blowup_sequence_1.center n) :=
        S.blowup_sequence_1.transition_is_blowup n hlt
      have hres := smooth_comp_of_center_condition h_loc_11651 hb
      rw [AffineEmbeddingData.stage_structure_eq, BlowupSequence_1.structure_morphism_succ_1, Category.assoc]
      exact hres

private theorem affine_embedding_invariance {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) :
    S.scheme_center_condition_2 := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth (S.stage_structure_morphism 0) :=
        affine_embedding_stage_property_1 S 0 (Nat.zero_le _)
      have h0 : S.boundary_1 0 = ([] : List (S.hom_congruence_of_trace_nondegenerate 0).IdealSheafData) := by
        rw [AffineEmbeddingData.boundary_eq_initial_boundary, MarkedBlowupSequence.boundary_zero]
        rfl
      rw [h0]
      exact ideal_sheaves_nil_of_smooth_1 (S.stage_structure_morphism 0)
  | succ n ih =>
      intro hn
      have hlt : n < S.sum_nat_abs_coeff_le := hn
      have : AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate (n + 1)) :=
        affine_embedding_stage_bound S (n + 1) hn
      have : TopologicalSpace.NoetherianSpace ↥(S.hom_congruence_of_trace_nondegenerate (n + 1)) := inferInstance
      have hE : ideal_sheaves_over_field (S.blowup_sequence_1.structure_morphism_to_spec n ≫ S.structure_morphism_1)
          (S.initial_embedded_data.boundary n) := ih (Nat.le_of_lt hlt)
      have h_loc_11651 : boundary_resolution_condition (S.blowup_sequence_1.structure_morphism_to_spec n ≫ S.structure_morphism_1) (S.blowup_sequence_1.center n)
          (S.initial_embedded_data.boundary n) := S.initial_embedded_data.boundary_open_subscheme_property n hlt
      have hb : ideal_morphism_condition (S.blowup_sequence_1.transition_map n) (S.blowup_sequence_1.center n) :=
        S.blowup_sequence_1.transition_is_blowup n hlt
      have hres := boundary_resolution_blowup_step
        (S.blowup_sequence_1.structure_morphism_to_spec n ≫ S.structure_morphism_1) (S.blowup_sequence_1.transition_map n)
        (S.blowup_sequence_1.center n) (S.initial_embedded_data.boundary n) hb hE h_loc_11651
      rw [AffineEmbeddingData.stage_structure_eq, BlowupSequence_1.structure_morphism_succ_1, Category.assoc,
        AffineEmbeddingData.boundary_eq_initial_boundary, S.initial_embedded_data.local_index_lt n hlt]
      exact hres

theorem scheme_compatibility_consequence (A : scheme_data_type.{u}) (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) :
    scheme_invariance_condition_2 A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous := by
  intro k _ _ Y self_adjoint_lie_projection_reindex _ _ _ _
  exact affine_embedding_compatibility (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex)

theorem scheme_invariance_consequence (A : scheme_data_type.{u}) (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) :
    scheme_reduction_condition A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous := by
  intro k _ _ Y self_adjoint_lie_projection_reindex _ _ _ _
  exact affine_embedding_stage_property_1 (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex)

theorem scheme_hypothesis_consequence (A : scheme_data_type.{u}) (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) :
    scheme_comparison_condition_1 A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous := by
  intro k _ _ Y self_adjoint_lie_projection_reindex _ _ _ _
  exact affine_embedding_invariance (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex)

end SchemeGeometry_7

end
