import Mathlib
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.TransitionIsBlowup_M98547
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.ComapVanishingIdeal_M89764
import R.AffineTargetData_M21731
import R.MemSupportComapOfMemSupport_M17658
import R.ComponentEqOfCommonPoint_M65300
import R.KernelFlatBaseChange_M04974
import R.SupportComapEqPreimage_M12810
import R.CompBaseApply_M60657
import R.ReducedAffineComparison_M91866
import R.SmoothIrreducibleLocus_M92401
import R.IdealSheafLocusRules_M27196
import R.IdealLocusRules_M11020
import R.ComapVanishingIdeal_M08114
import R.ClosedIdealEqVanishingIdeal_M54429
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.MarkedIdealReductionOfTwoLe_M44920
import R.ContDiffClmApplyOfContDiff_M49707
import R.NoetherianSchemeCondition_M87560
import R.CubicSplittingHeightTransfer_M17238
import R.FiniteTypeIdealProperty_M25903
import R.SmoothPushforward_M01475
import R.SchemeIdealPrinciple_M07460
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.IsNoetherianExtendByProduct_M45126
import R.SchemeOverField_M99152
import R.SchemeResolutionCriterion_M45287
import R.StageStructureEq_M75610
import R.MemSupportComapOfMemSupport_M91582
import R.StageIsClosedEmbedding_M69250
import R.StageStructureEq_M37177
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StageMorphismEqSubschemeInclusion_M80076
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

namespace dual_number_valuation_condition

def quasi_compact_chart_data (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex]
    (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (A : scheme_data_type.{u}) (t : ℕ) :
    (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).extend_by_product t ⟶ Spec (CommRingCat.of k) :=
  (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).stage_structure_map t

theorem affine_model_base_extension (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex]
    (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (A : scheme_data_type.{u}) (t : ℕ) :
    quasi_compact_chart_data k Y self_adjoint_lie_projection_reindex D A t = (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).stage_structure_map t :=
  rfl

theorem affine_model_component {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) (t : ℕ)
    {C : Set ↥(S.indexed_scheme t)} (hC : C ∈ S.stage_subsets t) :
    C ⊆ S.indexed_scheme_locus t := by
  rw [AffineSchemeModel.indexed_locus_eq_union]
  exact Set.subset_sUnion_of_mem hC

theorem exists_iso_of_ker_eq {X X' W : Scheme.{u}} (f : X ⟶ W) (g : X' ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (h : AlgebraicGeometry.Scheme.Hom.ker f = AlgebraicGeometry.Scheme.Hom.ker g) :
    ∃ e : X ≅ X', e.hom ≫ g = f := by
  have hgf : AlgebraicGeometry.Scheme.Hom.ker f ≤ AlgebraicGeometry.Scheme.Hom.ker g :=
    le_of_eq h
  have hfg : AlgebraicGeometry.Scheme.Hom.ker g ≤ AlgebraicGeometry.Scheme.Hom.ker f :=
    le_of_eq h.symm
  obtain ⟨ψ, h_loc_25103⟩ : ∃ ψ : X ⟶ X', ψ ≫ g = f :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift g f hfg,
      AlgebraicGeometry.IsClosedImmersion.lift_fac g f hfg⟩
  obtain ⟨φ, h_ne_zero_347⟩ : ∃ φ : X' ⟶ X, φ ≫ f = g :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift f g hgf,
      AlgebraicGeometry.IsClosedImmersion.lift_fac f g hgf⟩
  have : CategoryTheory.Mono f := inferInstance
  have : CategoryTheory.Mono g := inferInstance
  have h1 : ψ ≫ φ = 𝟙 X := by
    apply (CategoryTheory.cancel_mono f).1
    rw [Category.assoc, h_ne_zero_347, h_loc_25103, Category.id_comp]
  have h2 : φ ≫ ψ = 𝟙 X' := by
    apply (CategoryTheory.cancel_mono g).1
    rw [Category.assoc, h_loc_25103, h_ne_zero_347, Category.id_comp]
  exact ⟨⟨ψ, φ, h1, h2⟩, h_loc_25103⟩

theorem scheme_pullback_condition {X₁ Y₁ U V : Scheme.{u}}
    (f : X₁ ⟶ Y₁) [AlgebraicGeometry.QuasiCompact f] (g : V ⟶ Y₁)
    [AlgebraicGeometry.IsOpenImmersion g] (f' : U ⟶ V) (g' : U ⟶ X₁)
    (H : CategoryTheory.IsPullback g' f' f g) :
    AlgebraicGeometry.Scheme.Hom.ker f' =
      (AlgebraicGeometry.Scheme.Hom.ker f).comap g := by
  have : AlgebraicGeometry.QuasiCompact f' := SchemeGeometry_7.quasi_compact_of_pullback H
  exact SchemeGeometry_7.kernel_flat_base_change H

private theorem smooth_of_iso_comp_1 {X X' Sc : Scheme.{u}} (e : X ≅ X') (g : X' ⟶ Sc)
    (h : AlgebraicGeometry.Smooth (e.hom ≫ g)) : AlgebraicGeometry.Smooth g := by
  have := h
  have hg : AlgebraicGeometry.Smooth (e.inv ≫ (e.hom ≫ g)) := inferInstance
  rwa [← Category.assoc, e.inv_hom_id, Category.id_comp] at hg

theorem smooth_of_factorization {A B V W Sc : Scheme.{u}} (e : A ≅ B)
    (ι₀ : A ⟶ V) (a : V ⟶ W) (g : B ⟶ W) (q : W ⟶ Sc)
    (he : e.hom ≫ g = ι₀ ≫ a)
    (h : AlgebraicGeometry.Smooth (ι₀ ≫ a ≫ q)) :
    AlgebraicGeometry.Smooth (g ≫ q) := by
  refine smooth_of_iso_comp_1 e (g ≫ q) ?_
  have key : e.hom ≫ g ≫ q = ι₀ ≫ a ≫ q := by
    rw [← Category.assoc, he, Category.assoc]
  rw [key]
  exact h

theorem radical_ker_eq {W Z : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (f : W ⟶ Z) :
    (AlgebraicGeometry.Scheme.Hom.ker f).radical = AlgebraicGeometry.Scheme.Hom.ker f := by
  have hle : (AlgebraicGeometry.Scheme.Hom.ker f).radical
      ≤ AlgebraicGeometry.Scheme.Hom.ker f := by
    show (AlgebraicGeometry.Scheme.Hom.ker f).radical ≤
      AlgebraicGeometry.Scheme.IdealSheafData.ofIdeals
        (fun U : Z.affineOpens =>
          RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)))
    rw [AlgebraicGeometry.Scheme.IdealSheafData.le_ofIdeals_iff]
    intro U
    have h1 : (AlgebraicGeometry.Scheme.Hom.ker f).ideal U ≤
        RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.ideal_ofIdeals_le _ U
    refine le_trans (Ideal.radical_mono h1) ?_
    exact Ideal.isRadical_bot.comap _
  exact le_antisymm hle (AlgebraicGeometry.Scheme.IdealSheafData.le_radical _)

theorem admissible_center_tower_invariant {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {E : List X.IdealSheafData}
    (s : SchemeGeometry_7.MarkedBlowupSequence p I E) (hI : SchemeGeometry_7.is_admissible_center I) :
    ∀ i : ℕ, i ≤ s.toBlowupSequence_1.length → SchemeGeometry_7.is_admissible_center (s.ideal i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : s.ideal 0 = I.comap s.toBlowupSequence_1.isoZero.hom := by
      rw [s.eq_zero_of_pderiv_closed, SchemeGeometry_7.BlowupSequence_1.structure_morphism_zero]
    rw [h0]
    exact SchemeGeometry_7.admissible_center_comap_iso s.toBlowupSequence_1.isoZero I hI
  | succ i ih =>
    intro hi
    have hi' : i < s.toBlowupSequence_1.length := hi
    have trace_bound_of_entry_bounds : (s.toBlowupSequence_1.center i).comap (s.toBlowupSequence_1.transition_map i) ^ 1 * s.ideal (i + 1)
        = (s.ideal i).comap (s.toBlowupSequence_1.transition_map i) := by
      have h2 := s.boundary_index_lt_1 i hi'
      rw [SchemeGeometry_7.ideal_sheaf_pullback_eq_comap] at h2
      rw [pow_one]
      exact h2
    exact SchemeGeometry_7.admissible_transform_of_factorization SchemeGeometry_7.scheme_ideal_principle
      (s.toBlowupSequence_1.transition_map i) (s.toBlowupSequence_1.center i)
      (s.toBlowupSequence_1.transition_is_blowup i hi') 1 (s.ideal i) (s.ideal (i + 1)) trace_bound_of_entry_bounds
      (ih (Nat.le_of_succ_le hi))

theorem marked_transform_one {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    (I Z : W.IdealSheafData) (Mem : Set ↥W)
    (h_loc_16015 : SchemeGeometry_7.MarkedIdealTransform W p I 1 Mem Z)
    (T : Set ↥W) (h_mem_910 : IsClosed T) (h_irred_5 : IsIrreducible T)
    (ξ x : ↥W) (hξ : IsGenericPoint ξ T) (hx : x ∈ T)
    (h_loc_20336 : AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
        (⟨T, h_mem_910⟩ : TopologicalSpace.Closeds ↥W)).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ T)
    (hxi : ξ ∉ (Z.support : Set ↥W))
    (hdisj : Disjoint T Mem)
    (h_loc_19329 : ∀ z ∈ T, ideal_sheaf_relation_at I
      (Scheme.IdealSheafData.vanishingIdeal (⟨T, h_mem_910⟩ : TopologicalSpace.Closeds ↥W)) z)
    (exists_ad_nilpotent_eigenvector_of_row_pairings : x ∈ (Z.support : Set ↥W)) : False := by
  have h_loc_16911 := marked_transform_locus_condition
    (h_loc_16015.marked_transform_open_restriction (⊤ : W.Opens).ι)
  refine closed_locus_open_restriction ideal_locus_rules smooth_irreducible_locus_of_field p I Z 1 Mem
    ⟨T, ξ, x, h_mem_910, h_irred_5, hξ, hx⟩ ⊤ ?_ h_loc_16911 hp rfl ?_ hcomp hxi hdisj ?_ exists_ad_nilpotent_eigenvector_of_row_pairings
  · simp
  · rw [closed_ideal_eq_vanishing_ideal]
    exact h_loc_20336
  · intro z hz
    rw [closed_ideal_eq_vanishing_ideal]
    exact h_loc_19329 z hz

private theorem affine_model_coordinates {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth self_adjoint_lie_projection_reindex) :
    AlgebraicGeometry.Smooth (S.stage_morphism 0 ≫ S.stage_structure_morphism 0) := by
  have : AlgebraicGeometry.Smooth self_adjoint_lie_projection_reindex := eval2_smul_of_is_homogeneous
  have exists_det_difference_representation : AlgebraicGeometry.Scheme.Hom.ker (S.stage_morphism 0)
      = AlgebraicGeometry.Scheme.Hom.ker (S.emb ≫ S.blowup_sequence_1.isoZero.inv) := by
    rw [AffineSchemeModel.stage_morphism_eq_subscheme_inclusion, Scheme.IdealSheafData.ker_subschemeι,
      AffineSchemeModel.image_ideal_zero]
  obtain ⟨e, he⟩ :=
    exists_iso_of_ker_eq (S.stage_morphism 0) (S.emb ≫ S.blowup_sequence_1.isoZero.inv) exists_det_difference_representation
  have h_loc_4400 : S.blowup_sequence_1.isoZero.inv ≫ S.stage_structure_morphism 0 = S.structure_morphism_1 := by
    rw [AffineSchemeModel.stage_structure_eq, SchemeGeometry_7.BlowupSequence_1.structure_morphism_zero,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have key : e.hom ≫ self_adjoint_lie_projection_reindex = S.stage_morphism 0 ≫ S.stage_structure_morphism 0 := by
    rw [← he]
    simp only [Category.assoc]
    rw [h_loc_4400, S.emb_comp_eq_reindex]
  rw [← key]
  infer_instance

private theorem affine_model_presentation {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex)
    (hN : ∀ j ≤ S.sum_nat_abs_coeff_le, AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate j))
    (i : ℕ) (hi' : i < S.sum_nat_abs_coeff_le)
    (ih' : AlgebraicGeometry.Smooth (S.stage_morphism i ≫ S.stage_structure_morphism i))
    (nonvanishing_on_closed_ball_of_frequently : ∀ y : ↥(S.indexed_scheme (i + 1)),
      (S.transition_morphism i).base ((S.stage_morphism (i + 1)).base y) ∉
        ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i))) :
    AlgebraicGeometry.Smooth (S.stage_morphism (i + 1) ≫ S.stage_structure_morphism (i + 1)) := by
  have := ih'
  have h_loc_10220 : AlgebraicGeometry.IsReduced (S.indexed_scheme i) :=
    AffineSchemeModel.indexed_scheme_reduced S hN i (Nat.le_of_lt hi')
  have h_loc_11286 : AlgebraicGeometry.IsReduced (S.indexed_scheme (i + 1)) :=
    AffineSchemeModel.indexed_scheme_reduced S hN (i + 1) hi'
  set U : (S.hom_congruence_of_trace_nondegenerate (i + 1)).Opens :=
    (TopologicalSpace.Opens.map (S.transition_morphism i).base).obj (S.stage_open_1 i) with h_arg_882
  have h_loc_11555 : (U : Set ↥(S.hom_congruence_of_trace_nondegenerate (i + 1))) ⊆
      ⇑(S.transition_morphism i).base ⁻¹'
        ((S.stage_open_1 i : (S.hom_congruence_of_trace_nondegenerate i).Opens) : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := fun _ hx => hx
  have hgi : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ S.transition_morphism i) :=
    AffineSchemeModel.stage_open_morphism S i hi' U h_loc_11555
  have h_loc_4367 : Set.range ⇑(S.stage_morphism (i + 1)).base ⊆ Set.range ⇑U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro z ⟨y, rfl⟩
    exact (S.mem_stage_open_iff i _).mpr (nonvanishing_on_closed_ball_of_frequently y)
  set j := AlgebraicGeometry.IsOpenImmersion.lift U.ι (S.stage_morphism (i + 1)) h_loc_4367 with h_arg_12157
  have hj : j ≫ U.ι = S.stage_morphism (i + 1) :=
    AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _
  have hjc : AlgebraicGeometry.IsClosedImmersion (j ≫ U.ι) := by
    rw [hj]; infer_instance
  have : AlgebraicGeometry.IsClosedImmersion j :=
    AlgebraicGeometry.IsClosedImmersion.of_comp j U.ι
  have hbase : ∀ y : ↥(S.indexed_scheme (i + 1)),
      U.ι.base (j.base y) = (S.stage_morphism (i + 1)).base y := by
    intro y
    rw [show U.ι.base (j.base y) = (j ≫ U.ι).base y from rfl, hj]
  have h_loc_8164 : ∀ y : ↥(S.indexed_scheme (i + 1)),
      (S.transition_morphism i).base ((S.stage_morphism (i + 1)).base y)
        = (S.stage_morphism i).base ((S.stage_transition i).base y) := by
    intro y
    have h : (S.stage_transition i ≫ S.stage_morphism i).base y
        = (S.stage_morphism (i + 1) ≫ S.transition_morphism i).base y := by
      rw [S.transition_comp_stage i]
    exact h.symm
  set pre : Set ↥(U.toScheme) := ⇑(U.ι ≫ S.transition_morphism i).base ⁻¹'
      (((S.stage_ideal_sheaf_3 i).support : TopologicalSpace.Closeds ↥(S.hom_congruence_of_trace_nondegenerate i)) :
        Set ↥(S.hom_congruence_of_trace_nondegenerate i)) with hpre
  have h_loc_626 : IsClosed pre := by
    rw [hpre]
    exact (S.stage_ideal_sheaf_3 i).support.2.preimage
      (U.ι ≫ S.transition_morphism i).base.hom.continuous
  have h_loc_16096 : S.stage_ideal_sheaf_3 i = AlgebraicGeometry.Scheme.Hom.ker (S.stage_morphism i) := by
    rw [AffineSchemeModel.stage_morphism_eq_subscheme_inclusion, Scheme.IdealSheafData.ker_subschemeι]
  have h1 : Scheme.IdealSheafData.vanishingIdeal
      ((S.stage_ideal_sheaf_3 i).support) = S.stage_ideal_sheaf_3 i := by
    rw [Scheme.IdealSheafData.vanishingIdeal_support, h_loc_16096]
    exact radical_ker_eq (S.stage_morphism i)
  have h_loc_3493 : (S.stage_ideal_sheaf_3 i).comap (U.ι ≫ S.transition_morphism i)
      = Scheme.IdealSheafData.vanishingIdeal
          (⟨pre, h_loc_626⟩ : TopologicalSpace.Closeds ↥(U.toScheme)) := by
    calc (S.stage_ideal_sheaf_3 i).comap (U.ι ≫ S.transition_morphism i)
        = (Scheme.IdealSheafData.vanishingIdeal
            ((S.stage_ideal_sheaf_3 i).support)).comap (U.ι ≫ S.transition_morphism i) := by rw [h1]
      _ = Scheme.IdealSheafData.vanishingIdeal
            (⟨pre, h_loc_626⟩ : TopologicalSpace.Closeds ↥(U.toScheme)) :=
          comap_vanishing_ideal (U.ι ≫ S.transition_morphism i) _ _ rfl
  have h_loc_9467 : Set.range ⇑j.base = pre := by
    rw [hpre]
    ext z
    simp only [Set.mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨y, rfl⟩
      rw [show (U.ι ≫ S.transition_morphism i).base (j.base y)
          = (S.transition_morphism i).base (U.ι.base (j.base y)) from rfl, hbase y, h_loc_8164 y,
        ← Scheme.IdealSheafData.range_subschemeι (S.stage_ideal_sheaf_3 i)]
      exact ⟨(S.stage_transition i).base y, rfl⟩
    · intro hz
      have h_loc_11508 : U.ι.base z ∈ ((U : (S.hom_congruence_of_trace_nondegenerate (i + 1)).Opens) :
          Set ↥(S.hom_congruence_of_trace_nondegenerate (i + 1))) := by
        rw [← Scheme.Opens.range_ι U]
        exact ⟨z, rfl⟩
      have hnc : (S.transition_morphism i).base (U.ι.base z) ∉
          (((S.stage_ideal_sheaf_2 i).support : TopologicalSpace.Closeds ↥(S.hom_congruence_of_trace_nondegenerate i)) :
            Set ↥(S.hom_congruence_of_trace_nondegenerate i)) :=
        (S.mem_stage_open_iff i _).mp (h_loc_11555 h_loc_11508)
      have combine_arithmetic_bounds : (S.transition_morphism i).base (U.ι.base z) ∈
          (((S.stage_ideal_sheaf_3 i).support : TopologicalSpace.Closeds ↥(S.hom_congruence_of_trace_nondegenerate i)) :
            Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := hz
      have h_loc_5812 : Set.range ⇑(S.stage_morphism (i + 1)).base
          = closure (⇑(S.transition_morphism i).base ⁻¹'
              ((((S.stage_ideal_sheaf_3 i).support : TopologicalSpace.Closeds ↥(S.hom_congruence_of_trace_nondegenerate i)) :
                  Set ↥(S.hom_congruence_of_trace_nondegenerate i)) \
                (((S.stage_ideal_sheaf_2 i).support : TopologicalSpace.Closeds ↥(S.hom_congruence_of_trace_nondegenerate i)) :
                  Set ↥(S.hom_congruence_of_trace_nondegenerate i)))) :=
        AffineSchemeModel.stage_range_succ S hN i hi'
      have hx : U.ι.base z ∈ Set.range ⇑(S.stage_morphism (i + 1)).base := by
        rw [h_loc_5812]
        exact subset_closure ⟨combine_arithmetic_bounds, hnc⟩
      obtain ⟨w, hw⟩ := hx
      refine ⟨w, ?_⟩
      apply U.ι.isOpenEmbedding.injective
      rw [hbase w, hw]
  have h_loc_11730 : Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal
      (⟨pre, h_loc_626⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι.base
        = pre := by
    rw [SchemeGeometry_7.range_subscheme_inclusion_eq_support,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨pre, h_loc_626⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.vanishing_subscheme_reduced _ _
  obtain ⟨e, he⟩ := SchemeGeometry_7.reduced_closed_immersion_of_range_eq j
    (Scheme.IdealSheafData.vanishingIdeal
      (⟨pre, h_loc_626⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι
    (h_loc_9467.trans h_loc_11730.symm)
  have h_loc_20997 : AlgebraicGeometry.Smooth
      ((S.stage_ideal_sheaf_3 i).subschemeι ≫ S.stage_structure_morphism i) := by
    rw [← AffineSchemeModel.stage_morphism_eq_subscheme_inclusion]
    exact ih'
  have h_le_6341 := smooth_comap_subscheme
    (U.ι ≫ S.transition_morphism i) (S.stage_ideal_sheaf_3 i) (S.stage_structure_morphism i) h_loc_20997
  rw [h_loc_3493] at h_le_6341
  have h_loc_9611 : S.transition_morphism i ≫ S.stage_structure_morphism i = S.stage_structure_morphism (i + 1) := by
    rw [AffineSchemeModel.stage_structure_eq, AffineSchemeModel.stage_structure_eq, ← Category.assoc,
      ← SchemeGeometry_7.BlowupSequence_1.structure_morphism_succ_1]
  have hgoal : S.stage_morphism (i + 1) ≫ S.stage_structure_morphism (i + 1)
      = e.hom ≫ ((Scheme.IdealSheafData.vanishingIdeal
          (⟨pre, h_loc_626⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι
          ≫ ((U.ι ≫ S.transition_morphism i) ≫ S.stage_structure_morphism i)) := by
    rw [← hj, ← h_loc_9611, ← he]
    simp only [Category.assoc]
  rw [hgoal]
  have := h_le_6341
  infer_instance

private theorem smooth_affine_coordinates
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (A : scheme_data_type.{u})
    (h_loc_12000 : ∀ C₁ C₂ : Set ↥((D.assemble_scheme_data A).indexed_scheme 0),
      C₁ ∈ irreducibleComponents ↥((D.assemble_scheme_data A).indexed_scheme 0) →
      C₂ ∈ irreducibleComponents ↥((D.assemble_scheme_data A).indexed_scheme 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂) :
    ∀ (t : ℕ),
      (∀ s, s ≤ t → ∀ y : ↥((D.assemble_scheme_data A).indexed_scheme s),
        (D.assemble_scheme_data A).chart_good_locus s (((D.assemble_scheme_data A).stage_morphism s).base y)) →
      t ≤ (D.assemble_scheme_data A).sum_nat_abs_coeff_le →
      ∀ C : Set ↥((D.assemble_scheme_data A).indexed_scheme t),
        C ∈ irreducibleComponents ↥((D.assemble_scheme_data A).indexed_scheme t) →
        ∀ h_subset_110 : IsClosed (⇑((D.assemble_scheme_data A).stage_morphism t).base '' C),
        ∀ x : ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate t),
          x ∈ ⇑((D.assemble_scheme_data A).stage_morphism t).base '' C →
          ideal_sheaf_relation_at ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal t)
            (Scheme.IdealSheafData.vanishingIdeal
              (⟨⇑((D.assemble_scheme_data A).stage_morphism t).base '' C, h_subset_110⟩ :
                TopologicalSpace.Closeds ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate t))) x := by
  intro t
  induction t with
  | zero =>
    intro _ _ C hC h_subset_110 x hx
    classical
    have h_loc_20993 : TopologicalSpace.NoetherianSpace ↥((D.assemble_scheme_data A).indexed_scheme 0) :=
      (D.assemble_scheme_data A).noetherian_space_indexed_scheme (assembled_scheme_noetherian D A) 0
        (Nat.zero_le _)
    have h_loc_6245 := (D.assemble_scheme_data A).stage_is_closed_embedding 0
    have h_loc_21302 : IsClosed (Set.range ⇑((D.assemble_scheme_data A).stage_morphism 0).base) := h_loc_6245.isClosed_range
    have h_loc_11899 := initial_ideal_eq_vanishing D A h_loc_21302
    obtain ⟨CoprimeTripleSequence, h_arg_6243⟩ : ∃ B : Set ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate 0),
        B = ⋃ C'' ∈ (irreducibleComponents ↥((D.assemble_scheme_data A).indexed_scheme 0) \ {C}),
          ⇑((D.assemble_scheme_data A).stage_morphism 0).base '' C'' := ⟨_, rfl⟩
    have hfin : (irreducibleComponents ↥((D.assemble_scheme_data A).indexed_scheme 0) \ {C}).Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset Set.sdiff_subset
    have h_loc_23099 : IsClosed CoprimeTripleSequence := by
      rw [h_arg_6243]
      exact hfin.isClosed_biUnion fun C'' hC'' =>
        h_loc_6245.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ hC''.1)
    have hxU : x ∈ CoprimeTripleSequenceᶜ := by
      intro hmem
      rw [h_arg_6243] at hmem
      obtain ⟨C'', h_arg_2530, hxim⟩ := Set.mem_iUnion₂.mp hmem
      obtain ⟨z, h_arg_10346, hz⟩ := hxim
      obtain ⟨w, h_loc_23529, hw⟩ := hx
      have hzw : z = w := h_loc_6245.injective (hz.trans hw.symm)
      rw [hzw] at h_arg_10346
      have eva_108 : C'' ≠ C := fun h => h_arg_2530.2 (Set.mem_singleton_iff.mpr h)
      exact Set.disjoint_left.mp (h_loc_12000 C'' C h_arg_2530.1 hC eva_108) h_arg_10346 h_loc_23529
    have h_exists_36 : (Set.range ⇑((D.assemble_scheme_data A).stage_morphism 0).base) ∩ CoprimeTripleSequenceᶜ
        = (⇑((D.assemble_scheme_data A).stage_morphism 0).base '' C) ∩ CoprimeTripleSequenceᶜ := by
      ext z
      constructor
      · rintro ⟨⟨w, rfl⟩, hz⟩
        refine ⟨?_, hz⟩
        by_cases hw : w ∈ C
        · exact ⟨w, hw, rfl⟩
        · refine absurd ?_ hz
          rw [h_arg_6243]
          refine Set.mem_biUnion ⟨irreducibleComponent_mem_irreducibleComponents w, ?_⟩
            ⟨w, mem_irreducibleComponent, rfl⟩
          intro h
          exact hw (h ▸ mem_irreducibleComponent)
      · rintro ⟨⟨w, h_loc_23529, rfl⟩, hz⟩
        exact ⟨⟨w, rfl⟩, hz⟩
    rw [h_loc_11899]
    exact vanishing_ideal_relation_at_point _ _ ⟨CoprimeTripleSequenceᶜ, h_loc_23099.isOpen_compl⟩ _ hxU h_exists_36
  | succ i ih =>
    intro nonvanishing_on_closed_ball_of_frequently hi C hC h_subset_110 x hx
    classical
    have hN := assembled_scheme_noetherian D A
    have hi' : i < (D.assemble_scheme_data A).sum_nat_abs_coeff_le := Nat.lt_of_succ_le hi
    have hilt : i < (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).length := hi'
    obtain ⟨η, h_arg_9657⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
    obtain ⟨C', h_arg_14236, complex_coordinates, _⟩ :=
      (D.assemble_scheme_data A).successor_irreducible_component_property hN i hi' C hC η h_arg_9657
    have h_loc_21068 : IsClosed (⇑((D.assemble_scheme_data A).stage_morphism i).base '' C') :=
      ((D.assemble_scheme_data A).stage_is_closed_embedding i).isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ h_arg_14236)
    obtain ⟨y, h_loc_14410, hxy⟩ := hx
    have h_loc_12036 : (D.assemble_scheme_data A).chart_good_locus (i + 1) x := by
      rw [← hxy]
      exact nonvanishing_on_closed_ball_of_frequently (i + 1) le_rfl y
    have hnot := (((D.assemble_scheme_data A).chart_good_locus_succ_iff i x).mp h_loc_12036).1
    have ideal_condition_of_lt_length : ((D.assemble_scheme_data A).transition_morphism i).base x ∈
        ⇑((D.assemble_scheme_data A).stage_morphism i).base '' C' :=
      AffineSchemeModel.successor_stage_point_relation (D.assemble_scheme_data A) i C η h_arg_9657
        C' complex_coordinates x ⟨y, h_loc_14410, hxy⟩
    obtain ⟨V, hxV, h_loc_21031⟩ := (ideal_relation_iff_local_eq _ _ _).mp
      (ih (fun s hs => nonvanishing_on_closed_ball_of_frequently s (le_trans hs (Nat.le_succ i))) (Nat.le_of_succ_le hi)
        C' h_arg_14236 h_loc_21068 _ ideal_condition_of_lt_length)
    obtain ⟨V', hV'⟩ : ∃ V' : ((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate i).Opens, V' = V := ⟨V, rfl⟩
    have h_mem_206 : ((D.assemble_scheme_data A).transition_morphism i).base x ∈ V' := by
      rw [hV']; exact hxV
    have h_loc_13993 : ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal i).comap V'.ι
        = (Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.assemble_scheme_data A).stage_morphism i).base '' C', h_loc_21068⟩ :
              TopologicalSpace.Closeds ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate i))).comap V'.ι := by
      rw [hV']; exact h_loc_21031
    obtain ⟨U, h_arg_1752⟩ : ∃ U : ((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate (i + 1)).Opens,
        U = (TopologicalSpace.Opens.map ((D.assemble_scheme_data A).transition_morphism i).base).obj
          (V' ⊓ (D.assemble_scheme_data A).stage_open_1 i) := ⟨_, rfl⟩
    have h_loc_11555 : (U : Set ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate (i + 1))) ⊆
        ⇑((D.assemble_scheme_data A).transition_morphism i).base ⁻¹'
          (((D.assemble_scheme_data A).stage_open_1 i : ((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate i).Opens) :
            Set ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate i)) := by
      rw [h_arg_1752]
      intro z hz
      exact hz.2
    have h_mem_1970 : ∀ z : ↥U, ((D.assemble_scheme_data A).transition_morphism i).base (U.ι.base z) ∉
        (((D.assemble_scheme_data A).stage_ideal_sheaf_2 i).support :
          Set ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate i)) := by
      intro z
      exact h_loc_11555 z.2
    have hxU : x ∈ U := by
      rw [h_arg_1752]
      exact ⟨h_mem_206, ((D.assemble_scheme_data A).mem_stage_open_iff i _).mpr hnot⟩
    have : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ (D.assemble_scheme_data A).transition_morphism i) :=
      AffineSchemeModel.stage_open_morphism (D.assemble_scheme_data A) i hi' U h_loc_11555
    have h_loc_16384 : ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).exists_nonzero_poly_vanishing_on_exceptional i).comap U.ι = ⊤ := by
      refine SchemeGeometry_7.comap_open_eq_top_of_disjoint _ _ ?_
      rw [Set.disjoint_left]
      intro z hz hmem
      rw [(affine_target_construction k Y self_adjoint_lie_projection_reindex D A).exceptional_ideal_eq_comap i] at hmem
      exact absurd (mem_support_of_mem_comap_support_1
        ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).transition_map i) _ z hmem) (h_loc_11555 hz)
    have blo_104 : ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal (i + 1)).comap U.ι
        = ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal i).comap
            (U.ι ≫ (D.assemble_scheme_data A).transition_morphism i) :=
      comap_eq_on_trivial_open _ U _ _ _
        ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).boundary_index_lt_1 i hilt) h_loc_16384
    have hle : U ≤ (TopologicalSpace.Opens.map
        ((D.assemble_scheme_data A).transition_morphism i).base).obj V' := by
      rw [h_arg_1752]
      intro z hz
      exact hz.1
    have h_loc_9580 : ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal i).comap
          (U.ι ≫ (D.assemble_scheme_data A).transition_morphism i)
        = (Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.assemble_scheme_data A).stage_morphism i).base '' C', h_loc_21068⟩ :
              TopologicalSpace.Closeds ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate i))).comap
            (U.ι ≫ (D.assemble_scheme_data A).transition_morphism i) :=
      AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_restrict_eq
        ((D.assemble_scheme_data A).transition_morphism i) V' U hle _ _ h_loc_13993
    have hLHS : (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.assemble_scheme_data A).stage_morphism i).base '' C', h_loc_21068⟩ :
            TopologicalSpace.Closeds ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate i))).comap
          (U.ι ≫ (D.assemble_scheme_data A).transition_morphism i)
        = Scheme.IdealSheafData.vanishingIdeal
            (SchemeGeometry_7.closed_preimage U.ι
              (⟨⇑((D.assemble_scheme_data A).stage_morphism (i + 1)).base '' C, h_subset_110⟩ :
                TopologicalSpace.Closeds ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate (i + 1)))) := by
      refine SchemeGeometry_7.vanishing_ideal_comap
        (U.ι ≫ (D.assemble_scheme_data A).transition_morphism i) _ _ ?_
      ext z
      have hcb : (U.ι ≫ (D.assemble_scheme_data A).transition_morphism i).base z
          = ((D.assemble_scheme_data A).transition_morphism i).base (U.ι.base z) := rfl
      have hiff := AffineSchemeModel.successor_stage_generic_point
        (D.assemble_scheme_data A) hN i hi' C η h_arg_9657 C' complex_coordinates (U.ι.base z) (h_mem_1970 z)
      constructor
      · intro hz
        have coordinate_height_bound_one : U.ι.base z ∈ ⇑((D.assemble_scheme_data A).stage_morphism (i + 1)).base '' C := hz
        have hz2 : ((D.assemble_scheme_data A).transition_morphism i).base (U.ι.base z)
            ∈ ⇑((D.assemble_scheme_data A).stage_morphism i).base '' C' := hiff.mpr coordinate_height_bound_one
        have hz3 : (U.ι ≫ (D.assemble_scheme_data A).transition_morphism i).base z
            ∈ ⇑((D.assemble_scheme_data A).stage_morphism i).base '' C' := by
          rw [hcb]; exact hz2
        exact hz3
      · intro hz
        have coordinate_height_bound_one : (U.ι ≫ (D.assemble_scheme_data A).transition_morphism i).base z
            ∈ ⇑((D.assemble_scheme_data A).stage_morphism i).base '' C' := hz
        have hz2 : ((D.assemble_scheme_data A).transition_morphism i).base (U.ι.base z)
            ∈ ⇑((D.assemble_scheme_data A).stage_morphism i).base '' C' := by
          rw [← hcb]; exact coordinate_height_bound_one
        exact hiff.mp hz2
    refine (ideal_relation_iff_local_eq _ _ _).mpr ⟨U, hxU, ?_⟩
    exact blo_104.trans (h_loc_9580.trans (hLHS.trans
      (SchemeGeometry_7.comap_vanishing_ideal U.ι
        (⟨⇑((D.assemble_scheme_data A).stage_morphism (i + 1)).base '' C, h_subset_110⟩ :
          TopologicalSpace.Closeds ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate (i + 1)))).symm))

private theorem smooth_affine_presentation
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (A : scheme_data_type.{u})
    (t : ℕ) (ht : t ≤ (D.assemble_scheme_data A).sum_nat_abs_coeff_le)
    (h_loc_5035 : AlgebraicGeometry.Smooth
      ((D.assemble_scheme_data A).stage_morphism t ≫ quasi_compact_chart_data k Y self_adjoint_lie_projection_reindex D A t))
    (C : Set ↥((D.assemble_scheme_data A).indexed_scheme t))
    (hC : C ∈ irreducibleComponents ↥((D.assemble_scheme_data A).indexed_scheme t))
    (h_subset_110 : IsClosed (⇑((D.assemble_scheme_data A).stage_morphism t).base '' C)) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.assemble_scheme_data A).stage_morphism t).base '' C, h_subset_110⟩ :
            TopologicalSpace.Closeds ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate t))).subschemeι ≫
        quasi_compact_chart_data k Y self_adjoint_lie_projection_reindex D A t) := by
  have := h_loc_5035
  have h_loc_13562 : (D.assemble_scheme_data A).stage_structure_morphism t = quasi_compact_chart_data k Y self_adjoint_lie_projection_reindex D A t := rfl
  have h_finite_4 : AlgebraicGeometry.LocallyOfFiniteType
      ((D.assemble_scheme_data A).stage_morphism t ≫ quasi_compact_chart_data k Y self_adjoint_lie_projection_reindex D A t) := by
    have h1 := (D.assemble_scheme_data A).stage_locally_of_finite_type t ht
    rw [SchemeGeometry_7.AffineSchemeModel.stage_morphism_factorization, h_loc_13562] at h1
    exact h1
  have hclopen : IsClopen C :=
    SchemeGeometry_7.is_clopen_irreducible_component
      ((D.assemble_scheme_data A).stage_morphism t ≫ quasi_compact_chart_data k Y self_adjoint_lie_projection_reindex D A t) C hC
  have hsub := SchemeGeometry_7.smooth_clopen_subscheme
      ((D.assemble_scheme_data A).stage_morphism t ≫ quasi_compact_chart_data k Y self_adjoint_lie_projection_reindex D A t) C hclopen
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hclopen.isClosed⟩ :
          TopologicalSpace.Closeds ↥((D.assemble_scheme_data A).indexed_scheme t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.vanishing_subscheme_reduced _ _
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.assemble_scheme_data A).stage_morphism t).base '' C, h_subset_110⟩ :
          TopologicalSpace.Closeds ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.vanishing_subscheme_reduced _ _
  have hrange :
      Set.range ⇑((Scheme.IdealSheafData.vanishingIdeal
            (⟨C, hclopen.isClosed⟩ :
              TopologicalSpace.Closeds
                ↥((D.assemble_scheme_data A).indexed_scheme t))).subschemeι ≫
          (D.assemble_scheme_data A).stage_morphism t).base
        = Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.assemble_scheme_data A).stage_morphism t).base '' C, h_subset_110⟩ :
              TopologicalSpace.Closeds ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate t))).subschemeι.base := by
    rw [Scheme.Hom.range_comp_base_1, SchemeGeometry_7.range_subscheme_inclusion_eq_support,
      SchemeGeometry_7.range_subscheme_inclusion_eq_support,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨e, he⟩ := SchemeGeometry_7.reduced_closed_immersion_of_range_eq _ _ hrange
  exact smooth_of_factorization e _ _ _ _ he hsub

private theorem reduced_affine_resolution
    (hres : scheme_resolution_property_3.{u}) (hB : (scheme_data_of_resolution hres).SchemeInductionHypotheses)
    (h_loc_1568 : blowup_sequence_condition_1.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex)
    (t : ℕ) (ht : t < (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).sum_nat_abs_coeff_le)
    (h_loc_5035 : AlgebraicGeometry.Smooth
      ((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism t ≫
        quasi_compact_chart_data k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568) t))
    (nonvanishing_on_closed_ball_of_frequently : ∀ s, s ≤ t →
      ∀ y : ↥((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).indexed_scheme s),
      (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).chart_good_locus s
        (((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism s).base y))
    (h_loc_12000 : ∀ C₁ C₂ :
        Set ↥((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).indexed_scheme 0),
      C₁ ∈ irreducibleComponents
        ↥((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).indexed_scheme 0) →
      C₂ ∈ irreducibleComponents
        ↥((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).indexed_scheme 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂)
    (C : Set ↥((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).indexed_scheme t))
    (hC : C ∈ irreducibleComponents
      ↥((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).indexed_scheme t))
    (hfr : C ∉ (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_subsets t)
    (z : ↥((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).indexed_scheme t)) (hz : z ∈ C) :
    ((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism t).base z ∉
      (((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_ideal_sheaf_2 t).support :
        Set ↥((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).hom_congruence_of_trace_nondegenerate t)) := by
  classical
  intro hmem
  have h_loc_6245 := (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_is_closed_embedding t
  have h_subset_110 : IsClosed
      (⇑((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism t).base '' C) :=
    h_loc_6245.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ hC)
  obtain ⟨η, hη⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
  have h_loc_19329 := smooth_affine_coordinates D (resolution_of_local_data_1 hres h_loc_1568) h_loc_12000 t nonvanishing_on_closed_ball_of_frequently
    (le_of_lt ht) C hC h_subset_110
  have h_loc_24083 := smooth_affine_presentation D
    (resolution_of_local_data_1 hres h_loc_1568) t (le_of_lt ht) h_loc_5035 C hC h_subset_110
  have h_loc_14775 : AlgebraicGeometry.Smooth
      (quasi_compact_chart_data k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568) t) := by
    rw [affine_model_base_extension]
    exact MarkedBlowupSequence.smooth_blowup_stage
      (affine_target_construction k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568)) t (le_of_lt ht)
  have hspec := (SpecializationInduction.specialization_condition_at (scheme_data_of_resolution hres) hB
      (scheme_complexity D.base_scheme)).cert
      (scheme_with_ideal k D.base_scheme D.structure_morphism_1 (AlgebraicGeometry.Scheme.Hom.ker D.emb) [])
      (finite_type_ideal_property k D.base_scheme D.structure_morphism_1
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) D.scheme_witness_spec [] D.chosen_scheme_property)
      (le_of_eq (scheme_with_ideal_dim k D.base_scheme D.structure_morphism_1
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) []))
      t ht
  have h_loc_16015 : SchemeGeometry_7.MarkedIdealTransform
      ((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).hom_congruence_of_trace_nondegenerate t)
      (quasi_compact_chart_data k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568) t)
      ((affine_target_construction k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568)).ideal t) 1
      (⋃ E ∈ (affine_target_construction k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568)).boundary t,
        (E.support :
          Set ↥((affine_target_construction k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568)).extend_by_product t)))
      ((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_ideal_sheaf_2 t) := hspec
  have hgen : IsGenericPoint
      (((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism t).base η)
      (⇑((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism t).base '' C) :=
    SchemeGeometry_7.generic_point_image_closed_embedding h_loc_6245 hη
  have hirr : IsIrreducible
      (⇑((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism t).base '' C) :=
    hC.1.image _ h_loc_6245.continuous.continuousOn
  have h_subset_93 :
      (⇑((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism t).base '' C) ⊆
      ((((affine_target_construction k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568)).ideal t).support) :
        Set ↥((affine_target_construction k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568)).extend_by_product t)) := by
    refine subset_support_of_local_relation ideal_locus_rules _ _ _ h_subset_110 ?_
    intro x hx
    rw [closed_ideal_eq_vanishing_ideal]
    exact h_loc_19329 x hx
  have hnz : SchemeGeometry_7.is_admissible_center
      ((affine_target_construction k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568)).ideal t) :=
    admissible_center_tower_invariant (affine_target_construction k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568))
      D.scheme_witness_spec t (le_of_lt ht)
  have hcomp : ∀ E ∈ irreducibleComponents
      ↥((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).hom_congruence_of_trace_nondegenerate t),
      ¬ E ⊆ (⇑((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism t).base '' C) := by
    intro E hE h_subset_149
    exact (SchemeGeometry_7.admissible_center_iff _).1 hnz E hE (h_subset_149.trans h_subset_93)
  have hxi : ((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism t).base η ∉
      ((((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_ideal_sheaf_2 t).support) :
        Set ↥((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).hom_congruence_of_trace_nondegenerate t)) :=
    (D.assemble_scheme_data
      (resolution_of_local_data_1 hres h_loc_1568)).generic_point_not_mem_stage_support t
      C hC hfr η hη
  have hdisj : Disjoint
      (⇑((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism t).base '' C)
      (⋃ E ∈ (affine_target_construction k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568)).boundary t,
        (E.support :
          Set ↥((affine_target_construction k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568)).extend_by_product t))) := by
    rw [Set.disjoint_left]
    rintro a ⟨w, h_loc_23529, rfl⟩ ha
    obtain ⟨E, hE, h_mem_2379⟩ := Set.mem_iUnion₂.mp ha
    exact affine_target_boundary_property D (resolution_of_local_data_1 hres h_loc_1568) t
      (le_of_lt ht) E hE _ h_mem_2379 (nonvanishing_on_closed_ball_of_frequently t le_rfl w)
  exact marked_transform_one
    (quasi_compact_chart_data k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568) t) h_loc_14775
    ((affine_target_construction k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568)).ideal t)
    ((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_ideal_sheaf_2 t)
    (⋃ E ∈ (affine_target_construction k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568)).boundary t,
      (E.support :
        Set ↥((affine_target_construction k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568)).extend_by_product t)))
    h_loc_16015
    (⇑((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism t).base '' C) h_subset_110 hirr
    (((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism t).base η)
    (((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism t).base z)
    hgen ⟨z, hz, rfl⟩ h_loc_24083 hcomp hxi hdisj h_loc_19329 hmem

theorem blowup_sequence_over_field
    (hres : scheme_resolution_property_3.{u}) (hB : (scheme_data_of_resolution hres).SchemeInductionHypotheses)
    (h_loc_1568 : blowup_sequence_condition_1.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex)
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth self_adjoint_lie_projection_reindex) (t : ℕ)
    (ht : t ≤ (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).sum_nat_abs_coeff_le)
    (y : ↥((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).indexed_scheme t)) :
    (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).chart_good_locus t
      (((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism t).base y) := by
  classical
  have := eval2_smul_of_is_homogeneous
  have hN := assembled_scheme_noetherian D (resolution_of_local_data_1 hres h_loc_1568)
  have h_le_2947 : AlgebraicGeometry.Smooth
      ((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism 0 ≫
        (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_structure_morphism 0) :=
    affine_model_coordinates (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)) eval2_smul_of_is_homogeneous
  have h_loc_12000 : ∀ C₁ C₂ :
        Set ↥((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).indexed_scheme 0),
      C₁ ∈ irreducibleComponents
        ↥((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).indexed_scheme 0) →
      C₂ ∈ irreducibleComponents
        ↥((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).indexed_scheme 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ C₂ h₁ h₂ eva_108
    exact SchemeGeometry_7.scheme_resolution_criterion_1 k _ _ h_le_2947 C₁ h₁ C₂ h₂ eva_108
  have main : ∀ s : ℕ, s ≤ (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).sum_nat_abs_coeff_le →
      AlgebraicGeometry.Smooth
        ((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism s ≫
          (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_structure_morphism s) ∧
      ∀ r, r ≤ s →
        ∀ w : ↥((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).indexed_scheme r),
        (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).chart_good_locus r
          (((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism r).base w) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨h_le_2947, ?_⟩
      intro r hr w
      obtain rfl : r = 0 := Nat.le_zero.mp hr
      exact (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).chart_good_locus_zero _
    | succ i ih =>
      intro hi
      have hi' : i < (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).sum_nat_abs_coeff_le :=
        Nat.lt_of_succ_le hi
      obtain ⟨h_arg_3852, h_arg_8684⟩ := ih (Nat.le_of_succ_le hi)
      have h_loc_20266 : AlgebraicGeometry.Smooth
          ((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism i ≫
            quasi_compact_chart_data k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568) i) := h_arg_3852
      have h_loc_20170 : ∀ w :
          ↥((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).indexed_scheme (i + 1)),
          (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).chart_good_locus (i + 1)
            (((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism (i + 1)).base w) := by
        intro w
        have h_loc_13343 : irreducibleComponent w ∈ irreducibleComponents
            ↥((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).indexed_scheme (i + 1)) :=
          irreducibleComponent_mem_irreducibleComponents w
        obtain ⟨η₁, hη₁⟩ :=
          QuasiSober.sober h_loc_13343.1 (isClosed_of_mem_irreducibleComponents _ h_loc_13343)
        obtain ⟨C', h_arg_14236, complex_coordinates, hfr⟩ :=
          (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).successor_irreducible_component_property hN i hi'
            (irreducibleComponent w) h_loc_13343 η₁ hη₁
        have hcont : Continuous
            ⇑((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_transition i).base :=
          ((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_transition i).base.hom.continuous
        have h_loc_13617 : closure ({η₁} :
            Set ↥((D.assemble_scheme_data
              (resolution_of_local_data_1 hres h_loc_1568)).indexed_scheme (i + 1))) ⊆
            ⇑((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_transition i).base ⁻¹'
              closure ({((D.assemble_scheme_data
                  (resolution_of_local_data_1 hres h_loc_1568)).stage_transition i).base η₁} :
                Set ↥((D.assemble_scheme_data
                  (resolution_of_local_data_1 hres h_loc_1568)).indexed_scheme i)) := by
          refine closure_minimal ?_ (isClosed_closure.preimage hcont)
          intro v wed_100
          have hv' : v = η₁ := wed_100
          subst hv'
          exact subset_closure rfl
        have h_loc_23529 : w ∈ closure ({η₁} :
            Set ↥((D.assemble_scheme_data
              (resolution_of_local_data_1 hres h_loc_1568)).indexed_scheme (i + 1))) := by
          rw [hη₁]; exact mem_irreducibleComponent
        have h_loc_18852 : ((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_transition i).base w
            ∈ C' := by
          have hmm := h_loc_13617 h_loc_23529
          rw [Set.mem_preimage, complex_coordinates] at hmm
          exact hmm
        have hlo_102 : ((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism i).base
            (((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_transition i).base w)
            = ((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).transition_morphism i).base
                (((D.assemble_scheme_data
                  (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism (i + 1)).base w) := by
          have h : (((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_transition i) ≫
              ((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism i)).base w
              = (((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism (i + 1)) ≫
                ((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).transition_morphism i)).base w := by
            rw [(D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).transition_comp_stage i]
          simpa using h
        refine ((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).chart_good_locus_succ_iff i _).mpr
          ⟨?_, ?_⟩
        · rw [← hlo_102]
          exact reduced_affine_resolution hres hB h_loc_1568 D i hi'
            h_loc_20266 h_arg_8684 h_loc_12000 C' h_arg_14236 hfr _ h_loc_18852
        · rw [← hlo_102]
          exact h_arg_8684 i le_rfl _
      refine ⟨affine_model_presentation (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)) hN i hi'
        h_arg_3852 ?_, ?_⟩
      · intro w
        exact (((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).chart_good_locus_succ_iff i _).mp
          (h_loc_20170 w)).1
      · intro r hr w
        rcases Nat.lt_or_ge r (i + 1) with hlt | has_independent_restrictions
        · exact h_arg_8684 r (Nat.lt_succ_iff.mp hlt) w
        · obtain rfl : r = i + 1 := le_antisymm hr has_independent_restrictions
          exact h_loc_20170 w
  exact (main t ht).2 t le_rfl y

theorem affine_model_resolution
    (hres : scheme_resolution_property_3.{u}) (hB : (scheme_data_of_resolution hres).SchemeInductionHypotheses)
    (h_loc_1568 : blowup_sequence_condition_1.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex)
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth self_adjoint_lie_projection_reindex) (t : ℕ)
    (ht : t ≤ (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).sum_nat_abs_coeff_le)
    (y : ↥((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).indexed_scheme t))
    (E : ((affine_target_construction k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568)).extend_by_product t).IdealSheafData)
    (hE : E ∈ (affine_target_construction k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568)).boundary t) :
    ((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_morphism t).base y ∉
      (E.support :
        Set ↥((affine_target_construction k Y self_adjoint_lie_projection_reindex D (resolution_of_local_data_1 hres h_loc_1568)).extend_by_product t)) := by
  intro hx
  exact affine_target_boundary_property D (resolution_of_local_data_1 hres h_loc_1568) t ht E hE _ hx
    (blowup_sequence_over_field hres hB h_loc_1568 D eval2_smul_of_is_homogeneous t ht y)

end dual_number_valuation_condition

end SchemeGeometry_7

end
