import Mathlib
import R.SchemeResolutionProperty_M25534
import R.CompatibleBlowupStep_M30114
import R.SchemeResolution_M84029
import R.SmoothIdealComparison_M20924
import R.AffineTargetData_M21731
import R.SchemeResolutionAux_M39239
import R.MarkedTransformPullback_M86067
import R.CompatibleBlowupStep_M84508
import R.PlaneInterpolationBound_M40628
import R.IsPushoutCompIso_M10761
import R.AffineResolutionInduction_M28882
import R.AdmissibleCenterTowerInvariant_M53969
import R.CompBaseApply_M60657
import R.ReducedAffineComparison_M91866
import R.IdealLocusRules_M11020
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.TowerOfCentersCompatible_M70229
import R.CompatibleOfSequenceEquiv_M14736
import R.ContDiffClmApplyOfContDiff_M49707
import R.BoundaryResolutionStep_M24439
import R.NoetherianSchemeCondition_M87560
import R.SmoothCenterHypotheses_M37205
import R.IntegralLieBracketBasis_M20838
import R.EventuallySiegelFamilyEstimate_M85715
import R.CubicSplittingHeightTransfer_M17238
import R.FiniteTypeIdealProperty_M25903
import R.SmoothPushforward_M01475
import R.BlowupSequenceProperty_M78482
import R.EventuallySiegelFamilyEstimate_M47355
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StageStructureEq_M75610
import R.SchemeIdealCriterion_M48738
import R.AffineModelFiniteType_M36604
import R.GeometricFieldCondition_M75363
import R.StageIsClosedEmbedding_M69250
import R.StageStructureEq_M37177
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.TransitionSuccEqComp_M05136
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.GeometricIdealCriterion_M79618
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7

private theorem smooth_open_inclusion {X : Scheme.{u}} (U : X.Opens) :
    AlgebraicGeometry.Smooth U.ι := by
  rw [← AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff]
  apply le_antisymm le_top
  intro x _
  have hg : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
  exact hg

private theorem smooth_restrict_of_le_smooth_locus {X Z : Scheme.{u}} (f : X ⟶ Z)
    [AlgebraicGeometry.LocallyOfFinitePresentation f] (U : X.Opens)
    (hU : U ≤ AlgebraicGeometry.Scheme.Hom.smoothLocus f) :
    AlgebraicGeometry.Smooth (U.ι ≫ f) := by
  rw [← AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff]
  apply le_antisymm le_top
  intro x _
  have hx : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap f (U.ι x))).FormallySmooth := hU x.2
  have hg : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have heq : (CommRingCat.Hom.hom
        (AlgebraicGeometry.Scheme.Hom.stalkMap (U.ι ≫ f) x)).FormallySmooth =
      (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.stalkMap f (U.ι x) ≫
        AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    congrArg (fun φ => (CommRingCat.Hom.hom φ).FormallySmooth)
      (AlgebraicGeometry.Scheme.Hom.stalkMap_comp U.ι f x)
  exact Eq.mpr heq (RingHom.FormallySmooth.comp hx hg)

private theorem mem_nonsmooth_locus_iff {X Z : Scheme.{u}} (f : X ⟶ Z)
    [AlgebraicGeometry.LocallyOfFinitePresentation f] (x : ↥X) :
    x ∈ (↑(nonsmooth_locus f) : Set ↥X) ↔
      x ∉ (↑(AlgebraicGeometry.Scheme.Hom.smoothLocus f) : Set ↥X) :=
  Iff.rfl

private theorem kernel_restrict_closed_immersion {X W : Scheme.{u}} (f : X ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] (V : W.Opens) :
    AlgebraicGeometry.Scheme.Hom.ker (f ∣_ V) =
      (AlgebraicGeometry.Scheme.Hom.ker f).comap V.ι :=
  dual_number_valuation_condition.scheme_pullback_condition f V.ι (f ∣_ V) ((f ⁻¹ᵁ V).ι)
    (AlgebraicGeometry.isPullback_morphismRestrict f V).flip

private theorem affine_model_of_resolution_condition {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex)
    (h : S.ideal_sheaf_resolution_condition) : S.blowup_sequence_of_resolution h = (S.blowup_sequence h).compatible_blowup_step := rfl

private noncomputable def affine_target_reindex_data {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex)
    (h_arg_11947 : scheme_base_change_condition_1.{u}) (r : Γ(D.base_scheme, ⊤)) :
    AffineTargetData k (D.emb ⁻¹ᵁ D.base_scheme.basicOpen r).toScheme
      ((D.emb ⁻¹ᵁ D.base_scheme.basicOpen r).ι ≫ self_adjoint_lie_projection_reindex) where
  base_scheme := (D.base_scheme.basicOpen r).toScheme
  structure_morphism_1 := (D.base_scheme.basicOpen r).ι ≫ D.structure_morphism_1
  emb := D.emb ∣_ D.base_scheme.basicOpen r
  is_affine := (AlgebraicGeometry.isAffineOpen_top D.base_scheme).basicOpen r
  smooth_morphism := by
    have := D.smooth_morphism
    have := smooth_open_inclusion (D.base_scheme.basicOpen r)
    infer_instance
  locally_of_finite_type := inferInstance
  quasi_compact_1 := by
    have : AlgebraicGeometry.IsAffine (D.base_scheme.basicOpen r).toScheme :=
      (AlgebraicGeometry.isAffineOpen_top D.base_scheme).basicOpen r
    exact inferInstance
  is_closed_immersion_1 := inferInstance
  scheme_witness_spec := by
    rw [kernel_restrict_closed_immersion]
    exact D.scheme_witness_spec.marked_transform_pullback _
  comp_eq := by
    rw [← Category.assoc, AlgebraicGeometry.morphismRestrict_ι, Category.assoc, D.comp_eq]
  chosen_scheme_property := by
    have := D.smooth_morphism
    have := smooth_open_inclusion (D.base_scheme.basicOpen r)
    exact h_arg_11947 k _ _ inferInstance

private theorem affine_model_base_comparison
    (A : scheme_data_type.{u}) (hA : SmoothPushforward A) (hw : scheme_admissible A)
    (k : Type u) [Field k] [CharZero k] (Y Y' : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (p' : Y' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p'] [AlgebraicGeometry.QuasiCompact p']
    [AlgebraicGeometry.IsReduced Y'] [AlgebraicGeometry.IsAffine Y']
    (D : AffineTargetData k Y p) (D' : AffineTargetData k Y' p')
    (φ : D'.base_scheme ⟶ D.base_scheme) (h_loc_11038 : AlgebraicGeometry.Smooth φ) (ψ : Y' ⟶ Y)
    (hφ : φ ≫ D.structure_morphism_1 = D'.structure_morphism_1)
    (hsq : IsPullback D'.emb ψ φ D.emb) :
    compatible_blowup_sequences ψ (scheme_of_admissible_data A hw k Y' p' D')
      (scheme_of_admissible_data A hw k Y p D) := by
  have := h_loc_11038
  exact smooth_pushforward_compatible A hA hw k Y Y' p p' D D' φ ψ hφ hsq

private theorem blowup_condition_of_compatible_step {X : Scheme.{u}} (s : BlowupSequence_1 X) (Z : Set ↥X)
    (h : s.compatible_blowup_step.blowup_over_subset Z) : s.blowup_over_subset Z := by
  intro i hi x hx
  have eva_108 : s.center i ≠ ⊤ := by
    intro h0
    have h1 : (s.center i).support = ⊥ :=
      (AlgebraicGeometry.Scheme.IdealSheafData.support_eq_bot_iff _).mpr h0
    have h2 : x ∈ ((⊥ : TopologicalSpace.Closeds ↥(s.extend_by_product i)) : Set ↥(s.extend_by_product i)) := by
      rw [← h1]; exact hx
    exact h2
  obtain ⟨j, hj, hji⟩ := s.exists_index_of_center_ne_top hi eva_108
  subst hji
  have h1 := h j (by rw [BlowupSequence_1.compressed_length]; exact hj) x
    (by rw [BlowupSequence_1.compressed_center_eq]; exact hx)
  rwa [BlowupSequence_1.compressed_structure_morphism] at h1

private theorem affine_model_condition_congr {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] {S T : AffineSchemeModel k Y self_adjoint_lie_projection_reindex} (e : S = T)
    (hS : S.ideal_sheaf_resolution_condition) (hT : T.ideal_sheaf_resolution_condition) (Z : Set ↥Y)
    (h : (S.blowup_sequence hS).blowup_over_subset Z) : (T.blowup_sequence hT).blowup_over_subset Z := by
  subst e
  exact h

private theorem affine_target_quasi_compact {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) :
    AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex := by
  rw [← D.comp_eq]
  infer_instance

theorem reduced_affine_target_resolution
    (hres : scheme_resolution_property_3.{u}) (hB : (scheme_data_of_resolution hres).SchemeInductionHypotheses)
    (h_loc_1568 : blowup_sequence_condition_1.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex)
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth self_adjoint_lie_projection_reindex) (t : ℕ)
    (ht : t < (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).sum_nat_abs_coeff_le) :
    (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).stage_ideal_2 t = ⊤ := by
  have : AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex := affine_target_quasi_compact D
  have hiso := dual_number_valuation_condition.local_resolution_comparison dual_number_valuation_condition.ideal_locus_rules hres hB h_loc_1568
    (dual_number_valuation_condition.reduced_affine_comparison (resolution_of_local_data_1 hres h_loc_1568)) k Y self_adjoint_lie_projection_reindex D
  have hle : t ≤ (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).sum_nat_abs_coeff_le := le_of_lt ht
  have h_loc_12189 : NoetherianSpace
      ↥((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).indexed_scheme t) :=
    AffineSchemeModel.noetherian_space_indexed_scheme _
      (AffineSchemeModel.stage_is_noetherian (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568))) t hle
  have hopen : IsOpen ((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).indexed_scheme_locus t) :=
    hiso t ht
  apply (Scheme.IdealSheafData.eq_top_iff_support_empty _).mpr
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  have h1 := AffineSchemeModel.stage_support_preimage
    (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)) t hy
  have h2 : y ∈ (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).indexed_scheme_locus t :=
    dual_number_valuation_condition.affine_resolution_of_induction_1 hres hB h_loc_1568 D eval2_smul_of_is_homogeneous t ht y h1
  have h3 := AffineSchemeModel.subset_indexed_open
    (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)) t h_loc_12189 hopen hy
  rw [AffineSchemeModel.tower_open_eq_compl, AffineSchemeModel.closed_locus_coe] at h3
  exact h3 h2

theorem reduced_affine_target_compatibility
    (hres : scheme_resolution_property_3.{u}) (hB : (scheme_data_of_resolution hres).SchemeInductionHypotheses)
    (h_loc_1568 : blowup_sequence_condition_1.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex)
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth self_adjoint_lie_projection_reindex)
    (hbl : (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).ideal_sheaf_resolution_condition) (t : ℕ)
    (ht : t < (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).sum_nat_abs_coeff_le) :
    ((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).blowup_sequence hbl).center t = ⊤ := by
  rw [AffineSchemeModel.blowup_sequence_center, AffineSchemeModel.stage_ideal_eq_kernel_inl,
    reduced_affine_target_resolution hres hB h_loc_1568 D eval2_smul_of_is_homogeneous t ht]
  exact AlgebraicGeometry.Scheme.ker_eq_top_of_isEmpty ..

private theorem reduced_affine_target_admissibility
    (hres : scheme_resolution_property_3.{u}) (hB : (scheme_data_of_resolution hres).SchemeInductionHypotheses)
    (h_loc_1568 : blowup_sequence_condition_1.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex)
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth self_adjoint_lie_projection_reindex)
    (hbl : (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).ideal_sheaf_resolution_condition) :
    ((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).blowup_sequence hbl).blowup_length = 0 := by
  by_contra eva_108
  have h0 : 0 < ((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).blowup_sequence hbl).blowup_length :=
    Nat.pos_of_ne_zero eva_108
  have h1 := BlowupSequence_1.blowup_stage_lt_length _ h0
  have h2 := BlowupSequence_1.blowup_center_ne_top _ h0
  rw [AffineSchemeModel.blowup_sequence_length] at h1
  exact h2 (reduced_affine_target_compatibility hres hB h_loc_1568 D eval2_smul_of_is_homogeneous hbl _ h1)

private theorem local_resolution_smooth_pushforward
    (hres : scheme_resolution_property_3.{u}) (hB : (scheme_data_of_resolution hres).SchemeInductionHypotheses)
    (h_loc_1568 : blowup_sequence_condition_1.{u})
    (hA : SmoothPushforward (resolution_of_local_data_1 hres h_loc_1568))
    (hw : scheme_admissible (resolution_of_local_data_1 hres h_loc_1568))
    (h_arg_11947 : scheme_base_change_condition_1.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.LocallyOfFinitePresentation self_adjoint_lie_projection_reindex]
    (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) :
    (scheme_of_admissible_data (resolution_of_local_data_1 hres h_loc_1568) hw k Y self_adjoint_lie_projection_reindex D).blowup_over_subset
      (↑(nonsmooth_locus self_adjoint_lie_projection_reindex) : Set ↥Y) := by
  intro i hi x hx
  by_contra hns
  have hy : (scheme_of_admissible_data (resolution_of_local_data_1 hres h_loc_1568) hw k Y self_adjoint_lie_projection_reindex D).structure_morphism_to_spec i x ∈
      (↑(AlgebraicGeometry.Scheme.Hom.smoothLocus self_adjoint_lie_projection_reindex) : Set ↥Y) := by
    by_contra h
    exact hns ((mem_nonsmooth_locus_iff self_adjoint_lie_projection_reindex _).mpr h)
  obtain ⟨W, h_loc_17507, hW⟩ :=
    ((AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding D.emb).isInducing).isOpen_iff.mp
      (AlgebraicGeometry.Scheme.Hom.smoothLocus self_adjoint_lie_projection_reindex).isOpen
  have h_loc_10029 :
      D.emb
        ((scheme_of_admissible_data (resolution_of_local_data_1 hres h_loc_1568) hw k Y self_adjoint_lie_projection_reindex D).structure_morphism_to_spec i x)
        ∈ W := by
    have h2 :
        (scheme_of_admissible_data (resolution_of_local_data_1 hres h_loc_1568) hw k Y self_adjoint_lie_projection_reindex D).structure_morphism_to_spec i x ∈
          ⇑D.emb ⁻¹' W := by
      rw [hW]; exact hy
    exact h2
  obtain ⟨U', h_arg_1184, h_loc_4638, h_le_3277⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (AlgebraicGeometry.isBasis_basicOpen D.base_scheme)
      (show D.emb
          ((scheme_of_admissible_data (resolution_of_local_data_1 hres h_loc_1568) hw k Y self_adjoint_lie_projection_reindex D).structure_morphism_to_spec i x)
          ∈ (⟨W, h_loc_17507⟩ : D.base_scheme.Opens) from h_loc_10029)
  obtain ⟨r, hr⟩ := h_arg_1184
  have hyV : (scheme_of_admissible_data (resolution_of_local_data_1 hres h_loc_1568) hw k Y self_adjoint_lie_projection_reindex D).structure_morphism_to_spec i x ∈
      D.emb ⁻¹ᵁ D.base_scheme.basicOpen r := by
    have h3 :
        D.emb
          ((scheme_of_admissible_data (resolution_of_local_data_1 hres h_loc_1568) hw k Y self_adjoint_lie_projection_reindex D).structure_morphism_to_spec i x)
          ∈ D.base_scheme.basicOpen r := by
      rw [hr]; exact h_loc_4638
    exact h3
  have h_loc_13353 : (D.emb ⁻¹ᵁ D.base_scheme.basicOpen r) ≤
      AlgebraicGeometry.Scheme.Hom.smoothLocus self_adjoint_lie_projection_reindex := by
    intro z hz
    have h3 : D.emb z ∈ D.base_scheme.basicOpen r := hz
    rw [hr] at h3
    have h5 : z ∈ ⇑D.emb ⁻¹' W := h_le_3277 h3
    rw [hW] at h5
    exact h5
  have h_loc_11180 : AlgebraicGeometry.IsAffine (D.emb ⁻¹ᵁ D.base_scheme.basicOpen r).toScheme :=
    ((AlgebraicGeometry.isAffineOpen_top D.base_scheme).basicOpen r).preimage D.emb
  have h_loc_24083 : AlgebraicGeometry.Smooth ((D.emb ⁻¹ᵁ D.base_scheme.basicOpen r).ι ≫ self_adjoint_lie_projection_reindex) :=
    smooth_restrict_of_le_smooth_locus self_adjoint_lie_projection_reindex _ h_loc_13353
  have h_loc_6574 : AlgebraicGeometry.QuasiCompact ((D.emb ⁻¹ᵁ D.base_scheme.basicOpen r).ι ≫ self_adjoint_lie_projection_reindex) :=
    inferInstance
  have hlen0 : (scheme_of_admissible_data (resolution_of_local_data_1 hres h_loc_1568) hw k
      (D.emb ⁻¹ᵁ D.base_scheme.basicOpen r).toScheme
      ((D.emb ⁻¹ᵁ D.base_scheme.basicOpen r).ι ≫ self_adjoint_lie_projection_reindex) (affine_target_reindex_data D h_arg_11947 r)).length = 0 := by
    rw [admissible_scheme_finite_type_case, affine_model_of_resolution_condition, BlowupSequence_1.compressed_length]
    exact reduced_affine_target_admissibility hres hB h_loc_1568 (affine_target_reindex_data D h_arg_11947 r) h_loc_24083 _
  have hps := affine_model_base_comparison (resolution_of_local_data_1 hres h_loc_1568) hA hw k Y
      (D.emb ⁻¹ᵁ D.base_scheme.basicOpen r).toScheme self_adjoint_lie_projection_reindex
      ((D.emb ⁻¹ᵁ D.base_scheme.basicOpen r).ι ≫ self_adjoint_lie_projection_reindex) D (affine_target_reindex_data D h_arg_11947 r)
      (D.base_scheme.basicOpen r).ι (smooth_open_inclusion (D.base_scheme.basicOpen r))
      (D.emb ⁻¹ᵁ D.base_scheme.basicOpen r).ι rfl
      (AlgebraicGeometry.isPullback_morphismRestrict D.emb (D.base_scheme.basicOpen r))
  obtain ⟨ρ, e, h1, h2, h3, h4, h5, abv_100, h7⟩ := hps
  have h_loc_9120 :
      (scheme_of_admissible_data (resolution_of_local_data_1 hres h_loc_1568) hw k Y self_adjoint_lie_projection_reindex D).structure_morphism_to_spec i x ∈
        Set.range ⇑(D.emb ⁻¹ᵁ D.base_scheme.basicOpen r).ι := by
    rw [AlgebraicGeometry.Scheme.Opens.range_ι]
    exact hyV
  obtain ⟨x', h_loc_954⟩ := h_loc_9120
  obtain ⟨z, coordinate_height_bound_one, hz2⟩ :=
    AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
      (f := (D.emb ⁻¹ᵁ D.base_scheme.basicOpen r).ι)
      (g := (scheme_of_admissible_data (resolution_of_local_data_1 hres h_loc_1568) hw k Y self_adjoint_lie_projection_reindex D).structure_morphism_to_spec i)
      x' x h_loc_954
  have hex : ∃ w, w ∈
      (((scheme_of_admissible_data (resolution_of_local_data_1 hres h_loc_1568) hw k Y self_adjoint_lie_projection_reindex D).center i).comap
        (Limits.pullback.snd (D.emb ⁻¹ᵁ D.base_scheme.basicOpen r).ι
          ((scheme_of_admissible_data (resolution_of_local_data_1 hres h_loc_1568) hw k Y self_adjoint_lie_projection_reindex D).structure_morphism_to_spec
            i))).support := by
    refine ⟨z, ?_⟩
    have hmem : z ∈
        (↑((((scheme_of_admissible_data (resolution_of_local_data_1 hres h_loc_1568) hw k Y self_adjoint_lie_projection_reindex D).center
          i).comap (Limits.pullback.snd (D.emb ⁻¹ᵁ D.base_scheme.basicOpen r).ι
            ((scheme_of_admissible_data (resolution_of_local_data_1 hres h_loc_1568) hw k Y self_adjoint_lie_projection_reindex D).structure_morphism_to_spec
              i))).support) : Set _) := by
      rw [SchemeGeometry_7.support_comap_eq_preimage]
      show (Limits.pullback.snd (D.emb ⁻¹ᵁ D.base_scheme.basicOpen r).ι
          ((scheme_of_admissible_data (resolution_of_local_data_1 hres h_loc_1568) hw k Y self_adjoint_lie_projection_reindex D).structure_morphism_to_spec i)) z
          ∈ (↑((scheme_of_admissible_data (resolution_of_local_data_1 hres h_loc_1568) hw k Y self_adjoint_lie_projection_reindex D).center
                i).support : Set _)
      rw [hz2]
      exact hx
    exact hmem
  obtain ⟨j, hj, -⟩ := (h4 i hi).mp hex
  rw [hlen0] at hj
  exact absurd hj (Nat.not_lt_zero j)

theorem local_resolution_admissibility
    (hres : scheme_resolution_property_3.{u}) (hB : (scheme_data_of_resolution hres).SchemeInductionHypotheses)
    (h_loc_1568 : blowup_sequence_condition_1.{u})
    (hA : SmoothPushforward (resolution_of_local_data_1 hres h_loc_1568))
    (hw : scheme_admissible (resolution_of_local_data_1 hres h_loc_1568))
    (h_arg_11947 : scheme_base_change_condition_1.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.LocallyOfFinitePresentation self_adjoint_lie_projection_reindex]
    (D : AffineTargetData k Y self_adjoint_lie_projection_reindex)
    (hbl : (D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).ideal_sheaf_resolution_condition) :
    ((D.assemble_scheme_data (resolution_of_local_data_1 hres h_loc_1568)).blowup_sequence hbl).blowup_over_subset
      (↑(nonsmooth_locus self_adjoint_lie_projection_reindex) : Set ↥Y) := by
  apply blowup_condition_of_compatible_step
  have h := local_resolution_smooth_pushforward hres hB h_loc_1568 hA hw h_arg_11947 D
  rw [admissible_scheme_finite_type_case] at h
  exact h

theorem scheme_criterion_of_polynomial_ideals :
    scheme_selection_condition.{u} base_scheme_2 scheme_ideal_criterion
      polynomial_ideal_criterion_1 geometric_field_condition geometric_ideal_criterion := by
  intro k _ _ Y self_adjoint_lie_projection_reindex _ _ _ _
  unfold SchemeGeometry_7.AffineEmbeddingData.resolution_compatibility_1
  have h_loc_17134 :
      ((affine_chart_of_local_conditions scheme_ideal_criterion polynomial_ideal_criterion_1 geometric_field_condition
          k Y self_adjoint_lie_projection_reindex).assemble_scheme_data base_scheme_2).ideal_sheaf_resolution_condition :=
    base_scheme_admissible k Y self_adjoint_lie_projection_reindex _
  have key := local_resolution_admissibility scheme_resolution
    resolution_induction_hypotheses blowup_sequence_property
    (smooth_pushforward_of_resolution scheme_resolution resolution_induction_hypotheses
      blowup_sequence_property
      (scheme_condition_of_induction (scheme_data_of_resolution scheme_resolution) resolution_induction_hypotheses))
    base_scheme_admissible scheme_resolution_aux
    (affine_chart_of_local_conditions scheme_ideal_criterion polynomial_ideal_criterion_1 geometric_field_condition
      k Y self_adjoint_lie_projection_reindex) h_loc_17134
  rw [← AffineEmbeddingData.blowup_sequence_of_scheme_data]
  exact affine_model_condition_congr
    (affine_model_compatibility base_scheme_2 scheme_ideal_criterion
      polynomial_ideal_criterion_1 geometric_field_condition k Y self_adjoint_lie_projection_reindex) h_loc_17134 _ _ key

end SchemeGeometry_7
