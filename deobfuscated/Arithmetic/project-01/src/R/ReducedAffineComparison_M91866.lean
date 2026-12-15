import Mathlib
import R.SchemeResolutionProperty_M25534
import R.MemOrderAtLeastLocus_M29553
import R.AffineTargetData_M21731
import R.SupportComapEqPreimage_M12810
import R.IdealSheafLocusRules_M27196
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.MarkedIdealReductionOfTwoLe_M44920
import R.ContDiffClmApplyOfContDiff_M49707
import R.NoetherianSchemeCondition_M87560
import R.FiniteTypeIdealProperty_M25903
import R.SmoothPushforward_M01475
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StageStructureEq_M37177
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace dual_number_valuation_condition

abbrev affine_target_construction (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (A : scheme_data_type.{u}) :
    MarkedBlowupSequence D.structure_morphism_1 (AlgebraicGeometry.Scheme.Hom.ker D.emb) [] :=
  A k D.base_scheme D.structure_morphism_1 (AlgebraicGeometry.Scheme.Hom.ker D.emb)
    D.scheme_witness_spec [] D.chosen_scheme_property

theorem reduced_affine_scheme_model (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (A : scheme_data_type.{u}) :
    (D.assemble_scheme_data A).blowup_sequence_1 = (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).toBlowupSequence_1 :=
  D.chosen_scheme_tower_eq A

structure ReducedAffineComparison (V : scheme_ideal_data.{u}) (A : scheme_data_type.{u}) : Prop where
  noetherian_space_indexed_scheme : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
      [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (i : ℕ),
      i ≤ (D.assemble_scheme_data A).sum_nat_abs_coeff_le →
        TopologicalSpace.NoetherianSpace ↥((D.assemble_scheme_data A).indexed_scheme i)
  stage_is_closed_embedding : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
      [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (i : ℕ),
      i ≤ (D.assemble_scheme_data A).sum_nat_abs_coeff_le →
        Topology.IsClosedEmbedding ⇑((D.assemble_scheme_data A).stage_morphism i).base
  scheme_mem_eq : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
      [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (i : ℕ),
      i ≤ (D.assemble_scheme_data A).sum_nat_abs_coeff_le →
      ∀ C ∈ irreducibleComponents ↥((D.assemble_scheme_data A).indexed_scheme i),
      ∀ ξ : ↥((D.assemble_scheme_data A).indexed_scheme i), IsGenericPoint ξ C →
      ∀ E ∈ (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).boundary i,
        ((D.assemble_scheme_data A).stage_morphism i).base ξ ∉
          (E.support : Set ↥((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).extend_by_product i))
  scheme_mem_compatibility : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
      [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (i : ℕ),
      i ≤ (D.assemble_scheme_data A).sum_nat_abs_coeff_le →
      ∀ C ∈ irreducibleComponents ↥((D.assemble_scheme_data A).indexed_scheme i),
      ∀ ξ : ↥((D.assemble_scheme_data A).indexed_scheme i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑((D.assemble_scheme_data A).stage_morphism i).base '' C),
        ideal_sheaf_relation_at ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal i)
            (V ((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate i)
              ⟨⇑((D.assemble_scheme_data A).stage_morphism i).base '' C, hC⟩)
            (((D.assemble_scheme_data A).stage_morphism i).base ξ) ∧
          ideal_order_at ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal i)
            (((D.assemble_scheme_data A).stage_morphism i).base ξ) = 1

theorem affine_model_locus_of_rules
    {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme i)]
    (I : (S.hom_congruence_of_trace_nondegenerate i).IdealSheafData) (Mem : Set ↥(S.hom_congruence_of_trace_nondegenerate i))
    (nonvanishing_on_closed_ball_of_frequently : Topology.IsClosedEmbedding ⇑(S.stage_morphism i).base)
    (hmem : ∀ C ∈ irreducibleComponents ↥(S.indexed_scheme i),
      ∀ ξ : ↥(S.indexed_scheme i), IsGenericPoint ξ C → ((S.stage_morphism i).base ξ) ∉ Mem)
    (h_loc_19329 : ∀ C ∈ irreducibleComponents ↥(S.indexed_scheme i),
      ∀ ξ : ↥(S.indexed_scheme i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑(S.stage_morphism i).base '' C),
        ideal_sheaf_relation_at I (V (S.hom_congruence_of_trace_nondegenerate i) ⟨⇑(S.stage_morphism i).base '' C, hC⟩) ((S.stage_morphism i).base ξ) ∧
          ideal_order_at I ((S.stage_morphism i).base ξ) = 1)
    (h_loc_16015 : ∃ q : S.hom_congruence_of_trace_nondegenerate i ⟶ Spec (CommRingCat.of k),
      MarkedIdealTransform (S.hom_congruence_of_trace_nondegenerate i) q I 1 Mem (S.stage_ideal_sheaf_2 i))
    {C₁ C₂ : Set ↥(S.indexed_scheme i)}
    (h₁ : C₁ ∈ S.stage_subsets i)
    (h₂ : C₂ ∈ irreducibleComponents ↥(S.indexed_scheme i))
    (h₂' : C₂ ∉ S.stage_subsets i) :
    Disjoint C₁ C₂ := by
  obtain ⟨q, hq⟩ := h_loc_16015
  have hiso := ideal_locus_of_marked_transform (V := V) hV hq
  have h_loc_9523 := ((S.center_image_subset_support i C₁).1 h₁).1
  have h_loc_7591 := ((S.center_image_subset_support i C₁).1 h₁).2
  have h_loc_1142 : IsClosed C₁ := isClosed_of_mem_irreducibleComponents _ h_loc_9523
  have h_loc_2450 : IsClosed C₂ := isClosed_of_mem_irreducibleComponents _ h₂
  obtain ⟨ξ₁, h_loc_16821⟩ := QuasiSober.sober h_loc_9523.1 h_loc_1142
  obtain ⟨ξ₂, h_loc_21874⟩ := QuasiSober.sober h₂.1 h_loc_2450
  have h_le_4084 : IsClosed (⇑(S.stage_morphism i).base '' C₁) := nonvanishing_on_closed_ball_of_frequently.isClosedMap _ h_loc_1142
  have h_loc_5557 : IsClosed (⇑(S.stage_morphism i).base '' C₂) := nonvanishing_on_closed_ball_of_frequently.isClosedMap _ h_loc_2450
  have h_irred_47 : IsIrreducible (⇑(S.stage_morphism i).base '' C₁) :=
    h_loc_9523.1.image _ nonvanishing_on_closed_ball_of_frequently.continuous.continuousOn
  have h_irred_29 : IsIrreducible (⇑(S.stage_morphism i).base '' C₂) :=
    h₂.1.image _ nonvanishing_on_closed_ball_of_frequently.continuous.continuousOn
  have hg1 : IsGenericPoint ((S.stage_morphism i).base ξ₁) (⇑(S.stage_morphism i).base '' C₁) :=
    generic_point_image_closed_embedding nonvanishing_on_closed_ball_of_frequently h_loc_16821
  have hg2 : IsGenericPoint ((S.stage_morphism i).base ξ₂) (⇑(S.stage_morphism i).base '' C₂) :=
    generic_point_image_closed_embedding nonvanishing_on_closed_ball_of_frequently h_loc_21874
  obtain ⟨h_arg_955, h_loc_1628⟩ := h_loc_19329 C₁ h_loc_9523 ξ₁ h_loc_16821 h_le_4084
  obtain ⟨h_le_4066, h_loc_9346⟩ := h_loc_19329 C₂ h₂ ξ₂ h_loc_21874 h_loc_5557
  have h_loc_18294 :
      ((S.stage_morphism i).base ξ₂) ∉ ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := by
    intro h_mem_378
    apply h₂'
    rw [S.center_image_subset_support i C₂]
    exact ⟨h₂, (hg2.mem_closed_set_iff
      (hV.isClosed_support (S.hom_congruence_of_trace_nondegenerate i) (S.stage_ideal_sheaf_2 i))).mp h_mem_378⟩
  rw [Set.disjoint_left]
  intro x hx1 hx2
  exact hiso
    ⟨⇑(S.stage_morphism i).base '' C₁, ⇑(S.stage_morphism i).base '' C₂,
      (S.stage_morphism i).base ξ₁, (S.stage_morphism i).base ξ₂, (S.stage_morphism i).base x,
      h_le_4084, h_loc_5557, h_irred_47, h_irred_29, hg1, hg2, ⟨x, hx1, rfl⟩, ⟨x, hx2, rfl⟩⟩
    rfl h_loc_7591 h_loc_18294 (hmem C₁ h_loc_9523 ξ₁ h_loc_16821) (hmem C₂ h₂ ξ₂ h_loc_21874) h_arg_955 h_loc_1628
    ((one_le_ideal_order_iff_mem_support I ((S.stage_morphism i).base ξ₂)).1 (le_of_eq h_loc_9346.symm))

theorem affine_model_locus_of_rules_1
    {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme i)]
    (I : (S.hom_congruence_of_trace_nondegenerate i).IdealSheafData) (Mem : Set ↥(S.hom_congruence_of_trace_nondegenerate i))
    (nonvanishing_on_closed_ball_of_frequently : Topology.IsClosedEmbedding ⇑(S.stage_morphism i).base)
    (hmem : ∀ C ∈ irreducibleComponents ↥(S.indexed_scheme i),
      ∀ ξ : ↥(S.indexed_scheme i), IsGenericPoint ξ C → ((S.stage_morphism i).base ξ) ∉ Mem)
    (h_loc_19329 : ∀ C ∈ irreducibleComponents ↥(S.indexed_scheme i),
      ∀ ξ : ↥(S.indexed_scheme i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑(S.stage_morphism i).base '' C),
        ideal_sheaf_relation_at I (V (S.hom_congruence_of_trace_nondegenerate i) ⟨⇑(S.stage_morphism i).base '' C, hC⟩) ((S.stage_morphism i).base ξ) ∧
          ideal_order_at I ((S.stage_morphism i).base ξ) = 1)
    (h_loc_16015 : ∃ q : S.hom_congruence_of_trace_nondegenerate i ⟶ Spec (CommRingCat.of k),
      MarkedIdealTransform (S.hom_congruence_of_trace_nondegenerate i) q I 1 Mem (S.stage_ideal_sheaf_2 i)) :
    IsOpen (S.indexed_scheme_locus i) := by
  rw [AffineSchemeModel.indexed_locus_eq_union]
  exact open_union_disjoint_components _
    (fun C₁ hC₁ C₂ hC₂ h_loc_14235 =>
      affine_model_locus_of_rules hV S i I Mem nonvanishing_on_closed_ball_of_frequently hmem h_loc_19329 h_loc_16015 hC₁ hC₂ h_loc_14235)

theorem resolution_of_reduced_affine_comparison
    {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    (hres : scheme_resolution_property_3.{u}) (hB : (scheme_data_of_resolution hres).SchemeInductionHypotheses)
    (h_loc_1568 : blowup_sequence_condition_1.{u})
    (hind : ReducedAffineComparison V (resolution_of_local_data_1 hres h_loc_1568))
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (i : ℕ)
    (hi : i < (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).sum_nat_abs_coeff_le)
    {C₁ C₂ : Set ↥((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).indexed_scheme i)}
    (h₁ : C₁ ∈ (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_subsets i)
    (h₂ : C₂ ∈ irreducibleComponents
      ↥((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).indexed_scheme i))
    (h₂' : C₂ ∉ (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_subsets i) :
    Disjoint C₁ C₂ := by
  have := hind.noetherian_space_indexed_scheme k Y self_adjoint_lie_projection_reindex D i (le_of_lt hi)
  have hspec := (SpecializationInduction.specialization_condition_at (scheme_data_of_resolution hres) hB
      (scheme_complexity D.base_scheme)).cert
      (scheme_with_ideal k D.base_scheme D.structure_morphism_1 (AlgebraicGeometry.Scheme.Hom.ker D.emb) [])
      (finite_type_ideal_property k D.base_scheme D.structure_morphism_1
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) D.scheme_witness_spec [] D.chosen_scheme_property)
      (le_of_eq (scheme_with_ideal_dim k D.base_scheme D.structure_morphism_1
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) []))
      i hi
  refine affine_model_locus_of_rules hV
    (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)) i
    ((affine_target_construction k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568)).ideal i)
    (⋃ E ∈ (affine_target_construction k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568)).boundary i,
      (E.support : Set ↥((affine_target_construction k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568)).extend_by_product i)))
    (hind.stage_is_closed_embedding k Y self_adjoint_lie_projection_reindex D i (le_of_lt hi)) ?_ ?_ ⟨_, hspec⟩ h₁ h₂ h₂'
  · intro C hC ξ hξ hx
    obtain ⟨E, hE, hxE⟩ := Set.mem_iUnion₂.mp hx
    exact hind.scheme_mem_eq k Y self_adjoint_lie_projection_reindex D i (le_of_lt hi) C hC ξ hξ E hE hxE
  · exact hind.scheme_mem_compatibility k Y self_adjoint_lie_projection_reindex D i (le_of_lt hi)

theorem local_resolution_comparison
    {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    (hres : scheme_resolution_property_3.{u}) (hB : (scheme_data_of_resolution hres).SchemeInductionHypotheses)
    (h_loc_1568 : blowup_sequence_condition_1.{u})
    (hind : ReducedAffineComparison V (resolution_of_local_data_1 hres h_loc_1568))
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) :
    AffineSchemeModel.indexed_scheme_loci_open (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)) := by
  intro i hi
  have := hind.noetherian_space_indexed_scheme k Y self_adjoint_lie_projection_reindex D i (le_of_lt hi)
  rw [AffineSchemeModel.indexed_locus_eq_union]
  exact open_union_disjoint_components _
    (fun C₁ hC₁ C₂ hC₂ h_loc_14235 =>
      resolution_of_reduced_affine_comparison hV hres hB h_loc_1568 hind k Y self_adjoint_lie_projection_reindex D i hi hC₁ hC₂ h_loc_14235)

theorem reduced_affine_comparison_induction
    {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    (hres : scheme_resolution_property_3.{u}) (hB : (scheme_data_of_resolution hres).SchemeInductionHypotheses)
    (h_loc_1568 : blowup_sequence_condition_1.{u})
    (hind : ReducedAffineComparison V (resolution_of_local_data_1 hres h_loc_1568)) :
    scheme_data_condition (resolution_of_local_data_1 hres h_loc_1568) := by
  intro k _ _ Y self_adjoint_lie_projection_reindex _ _ _ _ D
  exact local_resolution_comparison hV hres hB h_loc_1568 hind k Y self_adjoint_lie_projection_reindex D

end dual_number_valuation_condition

end SchemeGeometry_7

end
