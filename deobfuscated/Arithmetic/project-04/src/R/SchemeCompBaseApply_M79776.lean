import Mathlib
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.TransitionIsBlowup_M98547
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.MemOrderAtLeastLocus_M29553
import R.SchemeHypothesis_M88821
import R.MemSupportComapOfMemSupport_M17658
import R.CompBaseApply_M60657
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.CubicSplittingHeightTransfer_M17238
import R.SmoothPushforward_M01475
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StageStructureEq_M75610
import R.MemSupportComapOfMemSupport_M91582
import R.StageIsClosedEmbedding_M69250
import R.StageStructureEq_M37177
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StageMorphismEqSubschemeInclusion_M80076
import R.StageProjectionSucc_M05772
import R.AffineEmbeddingSchemeProperty_M64085
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem scheme_comp_base_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by simp

private theorem is_iso_stalk_map_open_immersion {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsOpenImmersion f] (x : ↥A) :
    CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap f x) := by
  infer_instance

namespace AffineEmbeddingData

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
  (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex)

private theorem base_mem_ker_support {W Z : Scheme.{u}} (g : W ⟶ Z) (q : ↥W) :
    g.base q ∈ ((AlgebraicGeometry.Scheme.Hom.ker g).support : Set ↥Z) := by
  have hle : AlgebraicGeometry.Scheme.Hom.ker
        (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι ≤
      AlgebraicGeometry.Scheme.Hom.ker g :=
    le_of_eq (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι _)
  have hfac : AlgebraicGeometry.IsClosedImmersion.lift
        (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι g hle ≫
      (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι = g :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
  exact ⟨(AlgebraicGeometry.IsClosedImmersion.lift
      (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι g hle).base q, by
    rw [← scheme_comp_base_apply, hfac]⟩

theorem mem_stage_ideal_support (i : ℕ) (p : ↥(S.indexed_scheme i))
    (hp : p ∈ ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)))
    (hmem : (S.stage_morphism i).base p ∈ ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i))) :
    p ∈ (((S.stage_ideal_2 i).support : TopologicalSpace.Closeds ↥(S.indexed_scheme i)) :
      Set ↥(S.indexed_scheme i)) := by
  have hU : p ∈ S.indexed_open i := hp
  have htrace : p ∈ ((S.stage_ideal_sheaf i).support : Set ↥(S.indexed_scheme i)) := by
    rw [S.stage_ideal_eq_comap_1 i]
    exact Scheme.IdealSheafData.mem_support_comap_of_mem_support.mpr hmem
  have tan_101 : (⟨p, hU⟩ : ↥(S.indexed_open i)) ∈
      ((((S.stage_ideal_sheaf i).comap (S.indexed_open i).ι).support :
        TopologicalSpace.Closeds ↥(S.indexed_open i).toScheme) :
        Set ↥(S.indexed_open i).toScheme) :=
    Scheme.IdealSheafData.mem_support_comap_of_mem_support.mpr htrace
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι] at tan_101
  obtain ⟨q, hq⟩ := tan_101
  have h_loc_3471 := base_mem_ker_support
    (((S.stage_ideal_sheaf i).comap (S.indexed_open i).ι).subschemeι ≫ (S.indexed_open i).ι) q
  rw [scheme_comp_base_apply, hq] at h_loc_3471
  rw [S.stage_ideal_eq_kernel i]
  exact h_loc_3471

private theorem stage_locus_induction
    (hN : ∀ j ≤ S.sum_nat_abs_coeff_le, AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate j))
    (hopen : ∀ j < S.sum_nat_abs_coeff_le, IsOpen (S.indexed_scheme_locus j))
    (h_loc_24000 : S.stage_support_maps_into_nonsmooth_locus) :
    ∀ (i : ℕ), i ≤ S.sum_nat_abs_coeff_le → ∀ p : ↥(S.indexed_scheme i),
      ¬ S.assemble_scheme_data.chart_good_locus i ((S.stage_morphism i).base p) →
      (S.transition_morphism_1 i ≫ S.initial_scheme_morphism).base p ∈
        ((nonsmooth_locus self_adjoint_lie_projection_reindex : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  have h_loc_6076 : ∀ m, m ≤ S.sum_nat_abs_coeff_le → TopologicalSpace.NoetherianSpace ↥(S.hom_congruence_of_trace_nondegenerate m) := by
    intro m hm
    have := hN m hm
    infer_instance
  intro i
  induction i with
  | zero =>
      intro _ p hp
      exact absurd (S.assemble_scheme_data.chart_good_locus_zero _) hp
  | succ j ih =>
      intro hj p hp
      have h_lt_447 : j < S.sum_nat_abs_coeff_le := Nat.lt_of_succ_le hj
      have h_le_535 : j ≤ S.sum_nat_abs_coeff_le := Nat.le_of_lt h_lt_447
      have hnj : TopologicalSpace.NoetherianSpace ↥(S.hom_congruence_of_trace_nondegenerate j) := h_loc_6076 j h_le_535
      have h_loc_24857 : TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme j) :=
        S.noetherian_space_stage j
      have h_loc_13550 : TopologicalSpace.NoetherianSpace ↥(S.hom_congruence_of_trace_nondegenerate (j + 1)) := h_loc_6076 (j + 1) hj
      have key : (S.stage_morphism j).base ((S.stage_transition j).base p)
          = (S.transition_morphism j).base ((S.stage_morphism (j + 1)).base p) := by
        have h : (S.stage_transition j ≫ S.stage_morphism j).base p
            = (S.stage_morphism (j + 1) ≫ S.transition_morphism j).base p := by
          rw [S.transition_comp_stage j]
        simpa using h
      have h_loc_3218 : (S.transition_morphism_1 (j + 1) ≫ S.initial_scheme_morphism).base p
          = (S.transition_morphism_1 j ≫ S.initial_scheme_morphism).base ((S.stage_transition j).base p) := by
        simp
      rw [h_loc_3218]
      by_cases hc : (S.transition_morphism j).base ((S.stage_morphism (j + 1)).base p) ∈
          ((S.stage_ideal_sheaf_2 j).support : Set ↥(S.hom_congruence_of_trace_nondegenerate j))
      · have hfc : (S.stage_transition j).base p ∈
            ((S.indexed_open j : (S.indexed_scheme j).Opens) : Set ↥(S.indexed_scheme j)) :=
          S.transition_range_subset_locus j h_lt_447 h_loc_24857 h_loc_13550 (hopen j h_lt_447) ⟨p, rfl⟩
        have hmem : (S.stage_morphism j).base ((S.stage_transition j).base p) ∈
            ((S.stage_ideal_sheaf_2 j).support : Set ↥(S.hom_congruence_of_trace_nondegenerate j)) := by
          rw [key]
          exact hc
        exact h_loc_24000 j h_lt_447 ((S.stage_transition j).base p)
          (S.mem_stage_ideal_support j ((S.stage_transition j).base p)
            hfc hmem)
      · refine ih h_le_535 ((S.stage_transition j).base p) ?_
        intro nonvanishing_on_closed_ball_of_frequently
        have h_loc_19099 : S.assemble_scheme_data.chart_good_locus j ((S.transition_morphism j).base ((S.stage_morphism (j + 1)).base p)) := by
          rw [← key]
          exact nonvanishing_on_closed_ball_of_frequently
        exact hp ((S.assemble_scheme_data.chart_good_locus_succ_iff j ((S.stage_morphism (j + 1)).base p)).mpr ⟨hc, h_loc_19099⟩)

theorem stage_locus_at [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.sum_nat_abs_coeff_le, AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate j))
    (hopen : ∀ j < S.sum_nat_abs_coeff_le, IsOpen (S.indexed_scheme_locus j))
    (h_loc_24000 : S.stage_support_maps_into_nonsmooth_locus)
    (i : ℕ) (hi : i ≤ S.sum_nat_abs_coeff_le) (p : ↥(S.indexed_scheme i))
    (hp : ¬ S.assemble_scheme_data.chart_good_locus i ((S.stage_morphism i).base p)) :
    (S.transition_morphism_1 i ≫ S.initial_scheme_morphism).base p ∈
      ((nonsmooth_locus self_adjoint_lie_projection_reindex : TopologicalSpace.Closeds ↥Y) : Set ↥Y) :=
  stage_locus_induction S hN hopen h_loc_24000 i hi p hp

private theorem mem_transform_support_off_center {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    [AlgebraicGeometry.IsLocallyNoetherian X₁] (Z D : X.IdealSheafData) (x : ↥X₁)
    (hD : π.base x ∈ ((D.support : TopologicalSpace.Closeds ↥X) : Set ↥X))
    (int_109 : π.base x ∉ ((Z.support : TopologicalSpace.Closeds ↥X) : Set ↥X)) :
    x ∈ (((SchemeGeometry_7.transform_ideal_sheaf π Z D).support :
      TopologicalSpace.Closeds ↥X₁) : Set ↥X₁) := by
  rw [SchemeGeometry_7.support_transform_eq_closure_1 π Z D]
  exact subset_closure (Set.mem_preimage.mpr (Set.mem_sdiff_of_mem hD int_109))

private theorem initial_boundary_avoidance
    (hN : ∀ j ≤ S.sum_nat_abs_coeff_le, AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate j)) :
    ∀ (i : ℕ), i ≤ S.initial_embedded_data.length → ∀ x : ↥(S.initial_embedded_data.extend_by_product i),
      (∀ E ∈ S.initial_embedded_data.boundary i,
        x ∉ ((E.support : TopologicalSpace.Closeds ↥(S.initial_embedded_data.extend_by_product i)) :
          Set ↥(S.initial_embedded_data.extend_by_product i))) →
      S.assemble_scheme_data.chart_good_locus i x := by
  intro i
  induction i with
  | zero =>
      intro _ x _
      exact S.assemble_scheme_data.chart_good_locus_zero x
  | succ i ih =>
      intro hi x hx
      have hilt : i < S.initial_embedded_data.length := hi
      have h_cont_24 := S.initial_embedded_data.affine_embedding_stage_property_2 i hilt
      have h_loc_16384 : S.initial_embedded_data.exists_nonzero_poly_vanishing_on_exceptional i ∈ S.initial_embedded_data.boundary (i + 1) := by
        rw [h_cont_24]
        exact List.mem_append.mpr (Or.inr (List.mem_singleton_self _))
      have hnc : ((S.initial_embedded_data.transition_map i).base x) ∉
          (((S.initial_embedded_data.center i).support :
            TopologicalSpace.Closeds ↥(S.initial_embedded_data.extend_by_product i)) : Set ↥(S.initial_embedded_data.extend_by_product i)) := by
        intro hmem
        refine hx _ h_loc_16384 ?_
        rw [S.initial_embedded_data.exceptional_ideal_eq_comap i]
        exact Scheme.IdealSheafData.mem_support_comap_of_mem_support.mpr hmem
      refine (S.assemble_scheme_data.chart_good_locus_succ_iff i x).mpr ⟨hnc, ?_⟩
      refine ih (Nat.le_of_succ_le hi) ((S.initial_embedded_data.transition_map i).base x) ?_
      intro E hE hmem
      have h_loc_21568 : AlgebraicGeometry.IsLocallyNoetherian (S.initial_embedded_data.extend_by_product (i + 1)) :=
        (hN (i + 1) hi).toIsLocallyNoetherian
      refine hx (SchemeGeometry_7.transform_ideal_sheaf (S.initial_embedded_data.transition_map i) (S.initial_embedded_data.center i) E)
        ?_ ?_
      · rw [h_cont_24]
        exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨E, hE, rfl⟩))
      · exact @mem_transform_support_off_center (S.initial_embedded_data.extend_by_product i) (S.initial_embedded_data.extend_by_product (i + 1))
          (S.initial_embedded_data.transition_map i) h_loc_21568 (S.initial_embedded_data.center i) E x hmem hnc

theorem stage_boundary_avoidance
    (hN : ∀ j ≤ S.sum_nat_abs_coeff_le, AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate j))
    (i : ℕ) (hi : i ≤ S.sum_nat_abs_coeff_le) (x : ↥(S.hom_congruence_of_trace_nondegenerate i))
    (hx : ∀ E ∈ S.boundary_1 i, x ∉ ((E.support : TopologicalSpace.Closeds ↥(S.hom_congruence_of_trace_nondegenerate i)) :
      Set ↥(S.hom_congruence_of_trace_nondegenerate i))) :
    S.assemble_scheme_data.chart_good_locus i x :=
  initial_boundary_avoidance S hN i hi x hx

private theorem is_iso_ring_comp {P Q R : CommRingCat.{u}} (u : P ⟶ Q) (v : Q ⟶ R)
    (hu : CategoryTheory.IsIso u) (wed_100 : CategoryTheory.IsIso v) :
    CategoryTheory.IsIso (u ≫ v) := by
  have := hu
  have := wed_100
  infer_instance

private theorem is_iso_of_comp_right {P Q R : CommRingCat.{u}} (u : P ⟶ Q) (v : Q ⟶ R)
    (wed_100 : CategoryTheory.IsIso v) (huv : CategoryTheory.IsIso (u ≫ v)) :
    CategoryTheory.IsIso u := by
  have := wed_100
  have := huv
  have h : u = (u ≫ v) ≫ CategoryTheory.inv v := by
    rw [CategoryTheory.Category.assoc, CategoryTheory.IsIso.hom_inv_id,
      CategoryTheory.Category.comp_id]
  rw [h]
  infer_instance

private theorem stalk_map_is_iso_of_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A)
    (hf : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap f x))
    (hfg : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap (f ≫ g) x)) :
    CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap g (f.base x)) := by
  rw [AlgebraicGeometry.Scheme.Hom.stalkMap_comp] at hfg
  exact is_iso_of_comp_right _ _ hf hfg

private theorem comap_iso_injective {A B : Scheme.{u}} (φ : A ⟶ B)
    [CategoryTheory.IsIso φ] (I J : B.IdealSheafData)
    (h : I.comap φ = J.comap φ) : I = J := by
  have h2 : (I.comap φ).comap (CategoryTheory.inv φ)
      = (J.comap φ).comap (CategoryTheory.inv φ) := by rw [h]
  rwa [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    CategoryTheory.IsIso.inv_hom_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id] at h2

private theorem transform_restrict_compl {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [TopologicalSpace.NoetherianSpace ↥X₁] :
    (SchemeGeometry_7.transform_ideal_sheaf π Z D).comap (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl))
      = (D.comap (Scheme.Opens.ι Z.support.compl)).comap (π ∣_ Z.support.compl) := by
  have := (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).isEmbedding.toIsInducing.noetherianSpace
  rw [SchemeGeometry_7.subscheme_comap_off_support π Z D]
  exact SchemeGeometry_7.comap_kernel_open_immersion _ _

private theorem closed_immersion_restrict_iso {X X₁ A₀ A₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (ι₀ : A₀ ⟶ X) (ι₁ : A₁ ⟶ X₁) (m : A₁ ⟶ A₀) (V : X.Opens)
    [AlgebraicGeometry.IsClosedImmersion ι₀] [AlgebraicGeometry.IsClosedImmersion ι₁]
    [CategoryTheory.IsIso (π ∣_ V)]
    (hm : m ≫ ι₀ = ι₁ ≫ π)
    (exists_det_difference_representation : (AlgebraicGeometry.Scheme.Hom.ker ι₁).comap (Scheme.Opens.ι (π ⁻¹ᵁ V))
      = ((AlgebraicGeometry.Scheme.Hom.ker ι₀).comap (Scheme.Opens.ι V)).comap (π ∣_ V)) :
    AlgebraicGeometry.IsOpenImmersion (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) := by
  have h_loc_9841 : AlgebraicGeometry.IsClosedImmersion ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) :=
    inferInstance
  have val_151 := SchemeGeometry_7.kernel_comap_open_immersion ι₁ (π ⁻¹ᵁ V)
  have matrix_comparison_of_local_data := SchemeGeometry_7.kernel_comap_open_immersion ι₀ V
  have hcomp := SchemeGeometry_7.comap_kernel_comp_open_immersion (ι₁ ∣_ (π ⁻¹ᵁ V)) (π ∣_ V)
  have h_loc_12223 : AlgebraicGeometry.Scheme.Hom.ker ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V))
      = AlgebraicGeometry.Scheme.Hom.ker (ι₀ ∣_ V) := by
    refine comap_iso_injective (π ∣_ V) _ _ ?_
    rw [hcomp, ← val_151, exists_det_difference_representation, matrix_comparison_of_local_data]
  have hle : AlgebraicGeometry.Scheme.Hom.ker (ι₀ ∣_ V)
      ≤ AlgebraicGeometry.Scheme.Hom.ker ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) := le_of_eq h_loc_12223.symm
  have hfac := AlgebraicGeometry.IsClosedImmersion.lift_fac (ι₀ ∣_ V)
    ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle
  have h_loc_16911 : CategoryTheory.IsIso (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
      ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) :=
    AlgebraicGeometry.IsClosedImmersion.isIso_of_ker_eq _ _ _ hfac h_loc_12223
  have hmono : (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) ≫ ι₀
      = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
          ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ Scheme.Opens.ι (ι₀ ⁻¹ᵁ V)) ≫ ι₀ := by
    calc (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) ≫ ι₀
        = Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ (m ≫ ι₀) := CategoryTheory.Category.assoc _ _ _
      _ = Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ (ι₁ ≫ π) := by rw [hm]
      _ = (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ ι₁) ≫ π :=
          (CategoryTheory.Category.assoc _ _ _).symm
      _ = ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ Scheme.Opens.ι (π ⁻¹ᵁ V)) ≫ π := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = (ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (Scheme.Opens.ι (π ⁻¹ᵁ V) ≫ π) :=
          CategoryTheory.Category.assoc _ _ _
      _ = (ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ ((π ∣_ V) ≫ Scheme.Opens.ι V) := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) ≫ Scheme.Opens.ι V :=
          (CategoryTheory.Category.assoc _ _ _).symm
      _ = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ (ι₀ ∣_ V)) ≫ Scheme.Opens.ι V := by
          rw [hfac]
      _ = (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ ((ι₀ ∣_ V) ≫ Scheme.Opens.ι V) :=
          CategoryTheory.Category.assoc _ _ _
      _ = (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ (Scheme.Opens.ι (ι₀ ⁻¹ᵁ V) ≫ ι₀) := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ Scheme.Opens.ι (ι₀ ⁻¹ᵁ V)) ≫ ι₀ :=
          (CategoryTheory.Category.assoc _ _ _).symm
  have hfin := (CategoryTheory.cancel_mono ι₀).mp hmono
  rw [hfin]
  infer_instance

private theorem transition_comp_structure (j : ℕ) :
    S.transition_morphism j ≫ S.stage_structure_morphism j = S.stage_structure_morphism (j + 1) := by
  have h := SchemeGeometry_7.BlowupSequence_1.structure_morphism_succ_1 S.blowup_sequence_1 j
  rw [AffineEmbeddingData.stage_structure_eq, AffineEmbeddingData.stage_structure_eq, h,
    CategoryTheory.Category.assoc]

private theorem affine_embedding_transitions (i : ℕ) :
    S.transition_morphism_1 i ≫ S.stage_morphism 0 ≫ S.stage_structure_morphism 0 = S.stage_morphism i ≫ S.stage_structure_morphism i := by
  induction i with
  | zero => rw [AffineEmbeddingData.transition_zero, CategoryTheory.Category.id_comp]
  | succ j ih =>
      rw [AffineEmbeddingData.transition_succ, CategoryTheory.Category.assoc, ih,
        ← CategoryTheory.Category.assoc, S.transition_comp_stage j, CategoryTheory.Category.assoc,
        transition_comp_structure S j]

private theorem stage_morphism_comp_base (i : ℕ) :
    S.stage_morphism_1 i ≫ self_adjoint_lie_projection_reindex = S.stage_structure_map_1 i ≫ S.stage_morphism i ≫ S.stage_structure_morphism i := by
  rw [AffineEmbeddingData.stage_morphism_factorization_1, CategoryTheory.Category.assoc,
    CategoryTheory.Category.assoc, AffineEmbeddingData.initial_stage_structure_comp,
    ← affine_embedding_transitions S i]

private theorem stalk_map_iso_on_good_locus
    (hN : ∀ j ≤ S.sum_nat_abs_coeff_le, AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate j)) (j : ℕ) :
    j ≤ S.sum_nat_abs_coeff_le → ∀ a : ↥(S.indexed_scheme j),
      S.assemble_scheme_data.chart_good_locus j ((S.stage_morphism j).base a) →
      CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap (S.transition_morphism_1 j) a) := by
  induction j with
  | zero =>
      intro _ a _
      rw [AffineEmbeddingData.transition_zero]
      exact is_iso_stalk_map_open_immersion
        (CategoryTheory.CategoryStruct.id (S.indexed_scheme 0)) a
  | succ j ih =>
      intro hj a ha
      have h_lt_447 : j < S.sum_nat_abs_coeff_le := Nat.lt_of_succ_le hj
      have h_loc_20041 : AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate (j + 1)) := hN (j + 1) hj
      have h_mem_1729 : TopologicalSpace.NoetherianSpace ↥(S.hom_congruence_of_trace_nondegenerate (j + 1)) := inferInstance
      obtain ⟨hnc, nonvanishing_on_closed_ball_of_frequently⟩ := (S.assemble_scheme_data.chart_good_locus_succ_iff j ((S.stage_morphism (j + 1)).base a)).mp ha
      have h_mem_745 : a ∈ (S.stage_morphism (j + 1) ⁻¹ᵁ
          (S.transition_morphism j ⁻¹ᵁ (S.stage_ideal_sheaf_2 j).support.compl)) := hnc
      have hiso : CategoryTheory.IsIso
          (S.transition_morphism j ∣_ ((S.stage_ideal_sheaf_2 j).support.compl)) :=
        S.assemble_scheme_data.is_iso_transition_restrict j h_lt_447
      have exists_det_difference_representation : (AlgebraicGeometry.Scheme.Hom.ker (S.stage_morphism (j + 1))).comap
            (Scheme.Opens.ι (S.transition_morphism j ⁻¹ᵁ (S.stage_ideal_sheaf_2 j).support.compl))
          = ((AlgebraicGeometry.Scheme.Hom.ker (S.stage_morphism j)).comap
              (Scheme.Opens.ι ((S.stage_ideal_sheaf_2 j).support.compl))).comap
              (S.transition_morphism j ∣_ ((S.stage_ideal_sheaf_2 j).support.compl)) := by
        rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι,
          AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, S.stage_ideal_succ j]
        exact transform_restrict_compl (S.transition_morphism j) (S.stage_ideal_sheaf_2 j) (S.stage_ideal_sheaf_3 j)
      have h_loc_16264 : AlgebraicGeometry.IsOpenImmersion
          (Scheme.Opens.ι (S.stage_morphism (j + 1) ⁻¹ᵁ
            (S.transition_morphism j ⁻¹ᵁ (S.stage_ideal_sheaf_2 j).support.compl)) ≫ S.stage_transition j) :=
        closed_immersion_restrict_iso (S.transition_morphism j) (S.stage_morphism j) (S.stage_morphism (j + 1))
          (S.stage_transition j) ((S.stage_ideal_sheaf_2 j).support.compl) (S.transition_comp_stage j) exists_det_difference_representation
      have h2 : CategoryTheory.IsIso
          (AlgebraicGeometry.Scheme.Hom.stalkMap (S.stage_transition j) a) :=
        stalk_map_is_iso_of_comp
          (Scheme.Opens.ι (S.stage_morphism (j + 1) ⁻¹ᵁ
            (S.transition_morphism j ⁻¹ᵁ (S.stage_ideal_sheaf_2 j).support.compl))) (S.stage_transition j)
          ⟨a, h_mem_745⟩ (is_iso_stalk_map_open_immersion _ _) (is_iso_stalk_map_open_immersion _ _)
      have hb : (S.stage_morphism j).base ((S.stage_transition j).base a)
          = (S.transition_morphism j).base ((S.stage_morphism (j + 1)).base a) := by
        have h := congrArg (fun f : S.indexed_scheme (j + 1) ⟶ S.hom_congruence_of_trace_nondegenerate j => f.base a)
          (S.transition_comp_stage j)
        simpa using h
      have h_loc_9273 : S.assemble_scheme_data.chart_good_locus j ((S.stage_morphism j).base ((S.stage_transition j).base a)) := by
        rw [hb]
        exact nonvanishing_on_closed_ball_of_frequently
      have h_loc_17198 := ih (Nat.le_of_succ_le hj) ((S.stage_transition j).base a) h_loc_9273
      rw [AffineEmbeddingData.transition_succ, AlgebraicGeometry.Scheme.Hom.stalkMap_comp]
      exact is_iso_ring_comp _ _ h_loc_17198 h2

private theorem formally_smooth_of_iso {A B : CommRingCat.{u}} (ψ : A ⟶ B)
    [CategoryTheory.IsIso ψ] : (CommRingCat.Hom.hom ψ).FormallySmooth := by
  have hb : Function.Bijective (CommRingCat.Hom.hom ψ) :=
    CategoryTheory.ConcreteCategory.bijective_of_isIso ψ
  exact RingHom.FormallySmooth.of_bijective hb

private theorem formally_smooth_of_comp_iso {R A B : CommRingCat.{u}} (φ : R ⟶ A) (ψ : A ⟶ B)
    [CategoryTheory.IsIso ψ]
    (h : (CommRingCat.Hom.hom (φ ≫ ψ)).FormallySmooth) :
    (CommRingCat.Hom.hom φ).FormallySmooth := by
  have h1 : (φ ≫ ψ) ≫ CategoryTheory.inv ψ = φ := by
    rw [CategoryTheory.Category.assoc, CategoryTheory.IsIso.hom_inv_id,
      CategoryTheory.Category.comp_id]
  rw [← h1, CommRingCat.hom_comp]
  exact RingHom.FormallySmooth.comp h (formally_smooth_of_iso (CategoryTheory.inv ψ))

theorem stage_smooth_at [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.sum_nat_abs_coeff_le, AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate j))
    (hopen : ∀ j < S.sum_nat_abs_coeff_le, IsOpen (S.indexed_scheme_locus j))
    (hsmooth : S.local_resolution_property)
    (i : ℕ) (hi : i < S.sum_nat_abs_coeff_le) (q : ↥(S.stage_scheme_1 i))
    (hq : S.assemble_scheme_data.chart_good_locus i ((S.stage_morphism i).base ((S.stage_structure_map_1 i).base q))) :
    (S.stage_morphism_1 i).base q ∉
      ((nonsmooth_locus self_adjoint_lie_projection_reindex : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  intro hmem
  have h_loc_10644 : AlgebraicGeometry.IsReduced (S.indexed_scheme i) :=
    S.indexed_scheme_reduced hN i (le_of_lt hi)
  have hnl : TopologicalSpace.NoetherianSpace ↥(S.hom_congruence_of_trace_nondegenerate i) := by
    have := hN i (le_of_lt hi)
    infer_instance
  have hna : TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme i) :=
    S.noetherian_space_stage i
  obtain ⟨e, he⟩ := S.exists_stage_open_iso i hna (hopen i hi)
  have hfi : AlgebraicGeometry.IsOpenImmersion (S.stage_structure_map_1 i) := by
    rw [← he]
    infer_instance
  have hab : AlgebraicGeometry.IsOpenImmersion S.initial_scheme_morphism :=
    SchemeGeometry_7.affine_embedding_scheme_property S
  have hchain := stalk_map_iso_on_good_locus S hN i (le_of_lt hi) ((S.stage_structure_map_1 i).base q) hq
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (S.stage_morphism_1 i ≫ self_adjoint_lie_projection_reindex) := by
    rw [stage_morphism_comp_base S i]
    exact hsmooth i hi
  have h_loc_3206 : CategoryTheory.IsIso
      (AlgebraicGeometry.Scheme.Hom.stalkMap (S.stage_morphism_1 i) q) := by
    have h1 : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap S.initial_scheme_morphism
        ((S.transition_morphism_1 i).base ((S.stage_structure_map_1 i).base q))) := is_iso_stalk_map_open_immersion _ _
    have h2 : CategoryTheory.IsIso
        (AlgebraicGeometry.Scheme.Hom.stalkMap (S.stage_structure_map_1 i) q) :=
      is_iso_stalk_map_open_immersion _ _
    rw [AffineEmbeddingData.stage_morphism_factorization_1, AlgebraicGeometry.Scheme.Hom.stalkMap_comp,
      AlgebraicGeometry.Scheme.Hom.stalkMap_comp]
    exact is_iso_ring_comp _ _ (is_iso_ring_comp _ _ h1 hchain) h2
  have htop : (S.stage_morphism_1 i ≫ self_adjoint_lie_projection_reindex).smoothLocus = ⊤ :=
    AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff.mpr eval2_smul_of_is_homogeneous
  have h_mem_1174 : q ∈ (S.stage_morphism_1 i ≫ self_adjoint_lie_projection_reindex).smoothLocus := by
    rw [htop]
    exact TopologicalSpace.Opens.mem_top q
  have pairing_sub_left := AlgebraicGeometry.Scheme.Hom.mem_smoothLocus.mp h_mem_1174
  rw [AlgebraicGeometry.Scheme.Hom.stalkMap_comp] at pairing_sub_left
  have h_loc_510 : (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.stalkMap self_adjoint_lie_projection_reindex
      ((S.stage_morphism_1 i).base q))).FormallySmooth :=
    formally_smooth_of_comp_iso _ _ pairing_sub_left
  have combine_arithmetic_bounds : (S.stage_morphism_1 i).base q ∈ self_adjoint_lie_projection_reindex.smoothLocus :=
    AlgebraicGeometry.Scheme.Hom.mem_smoothLocus.mpr h_loc_510
  exact hmem combine_arithmetic_bounds

theorem stage_transition_smooth_at [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.sum_nat_abs_coeff_le, AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate j))
    (hopen : ∀ j < S.sum_nat_abs_coeff_le, IsOpen (S.indexed_scheme_locus j))
    (hsmooth : S.local_resolution_property)
    (i : ℕ) (hi : i < S.sum_nat_abs_coeff_le) (q : ↥(S.stage_scheme_1 i))
    (hq : ∀ E ∈ S.boundary_1 i,
      (S.stage_morphism i).base ((S.stage_structure_map_1 i).base q) ∉
        ((E.support : TopologicalSpace.Closeds ↥(S.hom_congruence_of_trace_nondegenerate i)) : Set ↥(S.hom_congruence_of_trace_nondegenerate i))) :
    (S.stage_morphism_1 i).base q ∉
      ((nonsmooth_locus self_adjoint_lie_projection_reindex : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  have h_loc_20170 : S.assemble_scheme_data.chart_good_locus i ((S.stage_morphism i).base ((S.stage_structure_map_1 i).base q)) :=
    stage_boundary_avoidance S hN i (le_of_lt hi)
      ((S.stage_morphism i).base ((S.stage_structure_map_1 i).base q)) hq
  exact stage_smooth_at S hN hopen hsmooth i hi q h_loc_20170

end AffineEmbeddingData

private theorem affine_embedding_stage_property {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) :
    ∀ (i : ℕ), i ≤ S.initial_embedded_data.length →
      ∀ E : (S.initial_embedded_data.extend_by_product i).IdealSheafData, E ∈ S.initial_embedded_data.boundary i →
        ∀ x : ↥(S.initial_embedded_data.extend_by_product i), x ∈ (E.support : Set ↥(S.initial_embedded_data.extend_by_product i)) →
          ¬ S.assemble_scheme_data.chart_good_locus i x := by
  intro i
  induction i with
  | zero =>
      intro _ E hE x _ _
      rw [S.initial_embedded_data.boundary_zero] at hE
      simp at hE
  | succ i ih =>
      intro hi E hE x hx nonvanishing_on_closed_ball_of_frequently
      have hilt : i < S.initial_embedded_data.length := hi
      rw [S.initial_embedded_data.affine_embedding_stage_property_2 i hilt, List.mem_append] at hE
      have h_loc_19099 := (S.assemble_scheme_data.chart_good_locus_succ_iff i x).mp nonvanishing_on_closed_ball_of_frequently
      rcases hE with hE | hE
      · obtain ⟨E', hle_121, rfl⟩ := List.mem_map.mp hE
        have hmem : x ∈ ((E'.comap (S.initial_embedded_data.transition_map i)).support :
            Set ↥(S.initial_embedded_data.extend_by_product (i + 1))) :=
          AlgebraicGeometry.Scheme.IdealSheafData.support_antitone
            (SchemeGeometry_7.comap_le_transform_1 (S.initial_embedded_data.transition_map i)
              (S.initial_embedded_data.center i) E') hx
        have h_mem_378 : (S.initial_embedded_data.transition_map i).base x ∈
            (E'.support : Set ↥(S.initial_embedded_data.extend_by_product i)) :=
          dual_number_valuation_condition.mem_support_of_mem_comap_support_1 (S.initial_embedded_data.transition_map i) E' x hmem
        exact ih (Nat.le_of_succ_le hi) E' hle_121 _ h_mem_378 h_loc_19099.2
      · rw [List.mem_singleton] at hE
        subst hE
        rw [S.initial_embedded_data.exceptional_ideal_eq_comap i] at hx
        have h_mem_378 : (S.initial_embedded_data.transition_map i).base x ∈
            ((S.initial_embedded_data.center i).support : Set ↥(S.initial_embedded_data.extend_by_product i)) :=
          dual_number_valuation_condition.mem_support_of_mem_comap_support_1 (S.initial_embedded_data.transition_map i)
            (S.initial_embedded_data.center i) x hx
        exact h_loc_19099.1 h_mem_378

theorem affine_embedding_of_scheme_data (A : scheme_data_type.{u})
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_23664 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    (i : ℕ) (hi : i ≤ (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).sum_nat_abs_coeff_le)
    (E : ((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).hom_congruence_of_trace_nondegenerate i).IdealSheafData)
    (hE : E ∈ (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).boundary_1 i)
    (x : ↥((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).hom_congruence_of_trace_nondegenerate i))
    (hx : x ∈ ((E.support : TopologicalSpace.Closeds
        ↥((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).hom_congruence_of_trace_nondegenerate i)) :
      Set ↥((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).hom_congruence_of_trace_nondegenerate i))) :
    ¬ (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).assemble_scheme_data.chart_good_locus i x :=
  affine_embedding_stage_property (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex) i hi E hE
    x hx

theorem reduced_affine_embedding (A : scheme_data_type.{u})
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_23664 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex]
    (hopen : ∀ j < (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).sum_nat_abs_coeff_le,
      IsOpen ((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).indexed_scheme_locus j))
    (h_loc_24000 : (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_support_maps_into_nonsmooth_locus)
    (i : ℕ) (hi : i < (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).sum_nat_abs_coeff_le) :
    ⇑((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_map_1 i ≫
          (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_morphism i).base ⁻¹'
        (⋃ E ∈ (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).boundary_1 i,
          ((E.support : TopologicalSpace.Closeds
              ↥((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).hom_congruence_of_trace_nondegenerate i)) :
            Set ↥((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).hom_congruence_of_trace_nondegenerate i))) ⊆
      ⇑((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_morphism_1 i).base ⁻¹'
        ((nonsmooth_locus self_adjoint_lie_projection_reindex : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  intro q hq
  have hq' : ((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_map_1 i ≫
        (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_morphism i).base q ∈
      ⋃ E ∈ (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).boundary_1 i,
        ((E.support : TopologicalSpace.Closeds
            ↥((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).hom_congruence_of_trace_nondegenerate i)) :
          Set ↥((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).hom_congruence_of_trace_nondegenerate i)) := hq
  obtain ⟨E, hE, hmem⟩ := Set.mem_iUnion₂.mp hq'
  have hbase : ((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_map_1 i ≫
        (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_morphism i).base q
      = ((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_morphism i).base
          (((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_map_1 i).base q) :=
    scheme_comp_base_apply _ _ q
  rw [hbase] at hmem
  have hnc := affine_embedding_of_scheme_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex i (le_of_lt hi) E hE
    (((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_morphism i).base
      (((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_map_1 i).base q)) hmem
  have h_loc_13305 := (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_locus_at
    (affine_embedding_of_scheme_data_1 A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex) hopen h_loc_24000 i (le_of_lt hi)
    (((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_map_1 i).base q) hnc
  show ((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_morphism_1 i).base q ∈
    ((nonsmooth_locus self_adjoint_lie_projection_reindex : TopologicalSpace.Closeds ↥Y) : Set ↥Y)
  rw [AffineEmbeddingData.stage_morphism_factorization_1, scheme_comp_base_apply]
  exact h_loc_13305

theorem reduced_affine_resolution_1 (A : scheme_data_type.{u})
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_23664 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex]
    (hopen : ∀ j < (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).sum_nat_abs_coeff_le,
      IsOpen ((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).indexed_scheme_locus j))
    (hsmooth : (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).local_resolution_property)
    (h_loc_24000 : (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_support_maps_into_nonsmooth_locus) :
    (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).scheme_transition_condition := by
  intro i hi
  refine Set.Subset.antisymm ?_
    (reduced_affine_embedding A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex hopen h_loc_24000 i hi)
  intro q hq
  by_contra hcon
  have h_mem_1995 : ∀ E ∈ (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).boundary_1 i,
      ((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_morphism i).base
          (((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_map_1 i).base q) ∉
        ((E.support : TopologicalSpace.Closeds
            ↥((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).hom_congruence_of_trace_nondegenerate i)) :
          Set ↥((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).hom_congruence_of_trace_nondegenerate i)) := by
    intro E hE hmem
    refine hcon ?_
    have hb := scheme_comp_base_apply
      ((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_map_1 i)
      ((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_morphism i) q
    simp only [Set.mem_preimage, hb]
    exact Set.mem_iUnion₂.mpr ⟨E, hE, hmem⟩
  exact (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y
      self_adjoint_lie_projection_reindex).stage_transition_smooth_at
    (affine_embedding_of_scheme_data_1 A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex) hopen hsmooth i hi q h_mem_1995 hq

theorem scheme_condition_of_iso_smooth (A : scheme_data_type.{u})
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_23664 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u})
    (hiso : scheme_compatibility_condition A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous)
    (hsmooth : scheme_invariance_condition A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous)
    (h_arg_9915 : scheme_invariance_condition_1 A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous)
    (h_loc_24000 : scheme_selection_condition A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous h_arg_9915) :
    scheme_locus_criterion A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous := by
  intro k _ _ Y self_adjoint_lie_projection_reindex _ _ _ _
  refine reduced_affine_resolution_1 A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex (hiso k Y self_adjoint_lie_projection_reindex)
    (hsmooth k Y self_adjoint_lie_projection_reindex) ?_
  exact AffineEmbeddingData.blowup_condition_of_compatibility
    (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex) (h_arg_9915 k Y self_adjoint_lie_projection_reindex) (h_loc_24000 k Y self_adjoint_lie_projection_reindex)

end SchemeGeometry_7

end
