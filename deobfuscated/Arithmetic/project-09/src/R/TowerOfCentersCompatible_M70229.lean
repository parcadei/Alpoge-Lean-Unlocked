import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IsNoetherianOfIdealMorphism_M73586
import R.IdealSheafImageEqKernel_M61719
import R.SchemeResolution_M84029
import R.ChartConditionIffExistsCoordinates_M86516
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.IdealSheavesNilOfSmooth_M93428
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.FlatBaseChangeCompatible_M04576
import R.TenVariableDegreeInduction_M28136
import R.PlaneInterpolationBound_M40628
import R.PullbackSchemeValid_M50573
import R.StableUnderBaseChangedEndomorphism_M91027
import R.KernelLeMap_M50372
import R.ComapSubschemeInclusion_M43797
import R.ExistsLocalChartOnSupport_M39533
import R.LocalIdealPresentation_M19502
import R.LocalSqErrorCutoffEstimate_M59561
import R.RestrictRestrict_M52914
import R.CompatibleOfSequenceEquiv_M14736
import R.FlatOfPullback_M69620
import R.NonemptyBlowupComparison_M70941
import R.ContDiffClmApplyOfContDiff_M49707
import R.NoetherianSchemeCondition_M87560
import R.FiniteBlowupSequenceOfRelation_M38357
import R.CubicSplittingHeightTransfer_M17238
import R.FiniteTypeIdealProperty_M25903
import R.TowerAmbientEmbedding_M28606
import R.SchemeTowerOver_M88987
import R.SchemeIdealPrinciple_M07460
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.FiniteBlowupSequenceOfRelation_M95276
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

def smooth_center_condition_1 : Prop :=
  ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.structure_morphism_to_spec = q → (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing

theorem specialization_principle : smooth_center_condition_1.{u} := by
  intro T hV Y q h hs hqc hq
  have := hs
  have := hqc
  exact SchemeOverField.pullback_scheme_valid T hV Y q h hq

private theorem scheme_condition_of_complexity_le (matrix_radius_condition : SpecializationInduction.{u}) (k : Type u) [Field k]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) (N : ℕ) (h : scheme_complexity X ≤ N) :
    (matrix_radius_condition.scheme_data_at N).scheme_condition_12 (scheme_with_ideal k X p I E) = matrix_radius_condition.unit_order_boundary_sequence k X p I E :=
  matrix_radius_condition.scheme_condition_at_dim (scheme_with_ideal k X p I E) h

private theorem tower_of_centers_compatible {X : Scheme.{u}} (s : BlowupSequence_1 X) :
    (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.isomorphic_blowup_sequences s := by
  refine ⟨rfl, fun i _ => Iso.refl _, ?_, ?_, ?_⟩
  · exact Category.id_comp _
  · intro i hi
    simp only [SchemeTowerOver.tower_of_centers_transition_map, SchemeTowerOver.to_scheme_tower_map, Iso.refl_hom]
    exact (Category.id_comp (s.transition_map i)).trans (Category.comp_id (s.transition_map i)).symm
  · intro i hi
    exact Scheme.IdealSheafData.comap_id _

private theorem blowup_sequence_compatible_1 {S X : Scheme.{u}} {f g : S ⟶ X}
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (h : f = g) {series_evaluation_algebra : BlowupSequence_1 S} {AnalyticParametrization : BlowupSequence_1 X}
    (hp : blowup_sequences_compatible f series_evaluation_algebra AnalyticParametrization) : blowup_sequences_compatible g series_evaluation_algebra AnalyticParametrization := by
  subst h
  exact hp

private theorem locally_noetherian_tower_stage {X : Scheme.{u}} (s : BlowupSequence_1 X)
    [AlgebraicGeometry.IsNoetherian X] (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.IsLocallyNoetherian (s.extend_by_product i) := by
  have := noetherian_extend_by_product s i hi
  infer_instance

private theorem specialization_of_positive_order {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X')
    [AlgebraicGeometry.IsClosedImmersion τ] [AlgebraicGeometry.IsNoetherian X'] {c : ℕ}
    (hc : 1 ≤ c) (h_mem_2244 : relative_morphism_condition p τ c) :
    is_admissible_center (Scheme.Hom.ker τ) := by
  refine exists_local_chart_on_support p (Scheme.Hom.ker τ)
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ?_
  intro y hy
  have hsupp := Scheme.Hom.support_ker τ
  have hy' : y ∈ closure (Set.range (⇑τ)) := by
    rw [← hsupp]
    exact hy
  have nonvanishing_on_closed_ball_of_frequently : IsClosed (Set.range (⇑τ)) :=
    (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding τ).isClosed_range
  rw [nonvanishing_on_closed_ball_of_frequently.closure_eq] at hy'
  obtain ⟨x, rfl⟩ := hy'
  obtain ⟨U, hxU, mm, ch, S, hcard, heq⟩ := h_mem_2244 x
  exact ⟨U, hxU, mm, ch, S, Finset.card_pos.mp (by omega), heq⟩

namespace LocalIdealPresentation

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

theorem local_center_is_noetherian [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : LocalIdealPresentation p τ I c) :
    AlgebraicGeometry.IsNoetherian C.finite_local_ideals.lie_word_functional_of_graph_condition :=
  noetherian_of_quasi_compact_locally_finite_type (C.proj ≫ p)

instance noetherian_local_ideals_scheme [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : LocalIdealPresentation p τ I c) :
    AlgebraicGeometry.IsNoetherian C.finite_local_ideals.lie_word_functional_of_graph_condition :=
  local_center_is_noetherian C

theorem noetherian_local_ideal_subscheme_1 [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : LocalIdealPresentation p τ I c) :
    AlgebraicGeometry.IsNoetherian C.finite_local_ideals.local_ideal_sheaf.subscheme := by
  have := local_center_is_noetherian C
  exact noetherian_of_quasi_compact_locally_finite_type C.finite_local_ideals.local_ideal_sheaf.subschemeι

instance noetherian_local_ideal_subscheme [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : LocalIdealPresentation p τ I c) :
    AlgebraicGeometry.IsNoetherian C.finite_local_ideals.local_ideal_sheaf.subscheme :=
  noetherian_local_ideal_subscheme_1 C

end LocalIdealPresentation

private def specialization_at_order (matrix_radius_condition : SpecializationInduction.{u}) (c : ℕ) : Prop :=
  ∀ (k : Type u) [Field k], CharZero k → ∀ (X X' : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (p' : X' ⟶ Spec (CommRingCat.of k)) (j : X ⟶ X')
    [AlgebraicGeometry.IsClosedImmersion j],
    AlgebraicGeometry.Smooth p → AlgebraicGeometry.LocallyOfFiniteType p →
    AlgebraicGeometry.QuasiCompact p → AlgebraicGeometry.Smooth p' →
    AlgebraicGeometry.LocallyOfFiniteType p' → AlgebraicGeometry.QuasiCompact p' →
    j ≫ p' = p → 1 ≤ c → relative_morphism_condition p' j c →
    ∀ I : X.IdealSheafData, is_admissible_center I → is_admissible_center (ideal_sheaf_image_1 j I) →
      blowup_sequences_compatible j (matrix_radius_condition.unit_order_boundary_sequence k X p I []).toBlowupSequence_1
        (matrix_radius_condition.unit_order_boundary_sequence k X' p' (ideal_sheaf_image_1 j I) []).toBlowupSequence_1

private theorem specialization_all_orders (matrix_radius_condition : SpecializationInduction.{u}) (hB : matrix_radius_condition.SchemeInductionHypotheses)
    (h_loc_17970 : smooth_center_condition_1.{u}) : ∀ c : ℕ, specialization_at_order matrix_radius_condition c := by
  intro c
  induction c with
  | zero =>
      intro k _ _ X X' p p' j _ _ _ _ _ _ _ _ hc
      exact absurd hc (by omega)
  | succ c' ih =>
      intro k _ hcz X X' p p' j hji eval2_smul_of_is_homogeneous hft hqc h_loc_12147 h_finite_90 h_loc_7671 h_le_639 hc h_mem_2244 I hI h_loc_10143
      have := hcz
      have := eval2_smul_of_is_homogeneous
      have := hft
      have := hqc
      have := h_loc_12147
      have := h_finite_90
      have := h_loc_7671
      have hNX : AlgebraicGeometry.IsNoetherian X := noetherian_of_quasi_compact_locally_finite_type p
      have h_loc_9482 : AlgebraicGeometry.IsNoetherian X' := noetherian_of_quasi_compact_locally_finite_type p'
      have h_le_8802 : (scheme_with_ideal k X p I []).theta_value_entry_nonvanishing :=
        finite_type_ideal_property k X p I hI [] (ideal_sheaves_nil_of_smooth_1 p)
      have h_le_6138 : (scheme_with_ideal k X' p' (ideal_sheaf_image_1 j I) []).theta_value_entry_nonvanishing :=
        finite_type_ideal_property k X' p' (ideal_sheaf_image_1 j I) h_loc_10143 [] (ideal_sheaves_nil_of_smooth_1 p')
      rcases isEmpty_or_nonempty ↥X with hXe | h_mem_2113
      · have := hXe
        have h_loc_8919 : IsEmpty ↥I.subscheme := Function.isEmpty (fun y => I.subschemeι y)
        have h_loc_2541 : ideal_sheaf_image_1 j I = ⊤ := by
          rw [Scheme.IdealSheafData.eq_top_iff_support_empty, ideal_sheaf_image_eq_kernel j I,
            Scheme.Hom.support_ker (I.subschemeι ≫ j), Set.range_eq_empty, closure_empty]
        have h_le_4627 : order_at_least_locus I 1 = (∅ : Set ↥X) := Set.eq_empty_of_isEmpty _
        have h_lt_396 : order_at_least_locus (ideal_sheaf_image_1 j I) 1 = (∅ : Set ↥X') := by
          rw [h_loc_2541]
          exact order_locus_top 1 le_rfl
        have hspec := matrix_radius_condition.specialization_condition_at hB (scheme_complexity X + scheme_complexity X')
        have h1 := hspec.scheme_with_ideal_condition_1 (scheme_with_ideal k X p I []) h_le_8802
          (show scheme_complexity X ≤ scheme_complexity X + scheme_complexity X' by omega) h_le_4627
        have h2 := hspec.scheme_with_ideal_condition_1
          (scheme_with_ideal k X' p' (ideal_sheaf_image_1 j I) []) h_le_6138
          (show scheme_complexity X' ≤ scheme_complexity X + scheme_complexity X' by omega) h_lt_396
        rw [scheme_condition_of_complexity_le matrix_radius_condition k X p I [] (scheme_complexity X + scheme_complexity X')
          (show scheme_complexity X ≤ scheme_complexity X + scheme_complexity X' by omega)] at h1
        rw [scheme_condition_of_complexity_le matrix_radius_condition k X' p' (ideal_sheaf_image_1 j I) [] (scheme_complexity X + scheme_complexity X')
          (show scheme_complexity X' ≤ scheme_complexity X + scheme_complexity X' by omega)] at h2
        exact blowup_sequences_compatible.compatible_of_length_zero j _ _ h1 h2
      · have hch : structure_morphism_condition p' := by
          intro y
          obtain ⟨U, mm, hyU, h_loc_18154, eva_108⟩ := exists_affine_etale_chart p' y
          exact ⟨U, hyU, mm, eva_108⟩
        obtain ⟨C⟩ := local_presentation_of_codimension_1 p' j I (c' + 1) hc h_mem_2244 hch
        have h_loc_12515 : AlgebraicGeometry.IsNoetherian C.finite_local_ideals.lie_word_functional_of_graph_condition :=
          LocalIdealPresentation.local_center_is_noetherian C
        have h_loc_1383 : AlgebraicGeometry.IsNoetherian C.finite_local_ideals.local_ideal_sheaf.subscheme :=
          LocalIdealPresentation.noetherian_local_ideal_subscheme_1 C
        have h_loc_8768 : TopologicalSpace.NoetherianSpace ↥C.finite_local_ideals.lie_word_functional_of_graph_condition := inferInstance
        have h_loc_1108 : TopologicalSpace.NoetherianSpace ↥C.associated_scheme_2 := inferInstance
        have h_loc_11148 : AlgebraicGeometry.Smooth C.structure_morphism_to_field := C.smooth_local_presentation
        have h_loc_23108 : AlgebraicGeometry.Smooth C.proj := by
          rw [C.tower_proj_eq]
          exact C.finite_local_ideals.smooth_local_ideals_projection_1
        have h_surj_3 : AlgebraicGeometry.Surjective C.proj := C.surjective_presentation_projection
        have h_loc_16780 : AlgebraicGeometry.Smooth C.structure_morphism_3 := C.smooth_presentation_structure
        have h_surj_5 : AlgebraicGeometry.Surjective C.structure_morphism_3 := C.surjective_presentation_structure
        have h_loc_15370 : AlgebraicGeometry.QuasiCompact C.structure_morphism_to_field := inferInstance
        have h_loc_9461 : AlgebraicGeometry.QuasiCompact (C.proj ≫ p') := C.quasi_compact_chart_proj
        have h_loc_8987 : AlgebraicGeometry.IsClosedImmersion C.finite_local_ideals.local_ideal_sheaf.subschemeι :=
          inferInstance
        have h_loc_13729 : C.structure_morphism_3 ≫ j = C.chart_projection ≫ C.proj := C.chart_projection_is_pullback.w
        have h_loc_15567 : C.structure_morphism_3 ≫ p = C.chart_projection ≫ (C.proj ≫ p') := by
          rw [← h_le_639, ← Category.assoc, h_loc_13729, Category.assoc]
        have h_loc_22204 : AlgebraicGeometry.QuasiCompact (C.structure_morphism_3 ≫ p) := by
          rw [h_loc_15567]
          infer_instance
        obtain ⟨x0⟩ := h_mem_2113
        have h_loc_20790 : Nonempty ↥C.associated_scheme := by
          obtain ⟨y, -⟩ := AlgebraicGeometry.Surjective.surj (f := C.structure_morphism_3) x0
          exact ⟨y⟩
        have h_loc_20396 : Nonempty ↥C.associated_scheme_2 := by
          obtain ⟨y⟩ := h_loc_20790
          exact ⟨C.to_closed_subscheme.base y⟩
        have h_le_4621 : scheme_complexity C.associated_scheme_2 < scheme_complexity C.finite_local_ideals.lie_word_functional_of_graph_condition :=
          C.presentation_complexity_lt
        obtain ⟨m, hm⟩ : ∃ m : ℕ, m = scheme_complexity X + scheme_complexity X'
            + scheme_complexity C.finite_local_ideals.lie_word_functional_of_graph_condition + scheme_complexity C.associated_scheme
            + scheme_complexity C.associated_scheme_2 := ⟨_, rfl⟩
        have h_loc_11254 : AlgebraicGeometry.Smooth (j ≫ p') := by
          rw [h_le_639]
          infer_instance
        have h_loc_15500 : is_admissible_center (Scheme.Hom.ker j) :=
          specialization_of_positive_order p' j hc h_mem_2244
        have horder : ∀ x : ↥X', ideal_order_at (ideal_sheaf_image_1 j I) x ≤ 1 := by
          intro x
          exact smooth_kernel_condition p' j h_loc_15500 I x
        have h_loc_23977 : C.to_closed_subscheme ≫ C.structure_morphism_to_field = C.structure_morphism_3 ≫ p := by
          show C.to_closed_subscheme ≫ (C.finite_local_ideals.local_ideal_sheaf.subschemeι ≫ C.proj ≫ p')
            = C.structure_morphism_3 ≫ p
          rw [C.subscheme_inclusion_comp_eq (C.proj ≫ p'), ← Category.assoc, ← h_loc_13729,
            Category.assoc, h_le_639]
        have h_loc_5428 : (ideal_sheaf_image_1 j I).comap C.proj
            = ideal_sheaf_image_1 C.finite_local_ideals.local_ideal_sheaf.subschemeι C.subscheme_ideal := by
          rw [← C.chart_ideal_eq_comap_image]
          exact C.subscheme_ideal_image
        have h_loc_6394 : C.subscheme_ideal = ideal_sheaf_image_1 C.to_closed_subscheme (I.comap C.structure_morphism_3) :=
          C.subscheme_ideal_eq_image
        have h_le_18 : (scheme_with_ideal k C.finite_local_ideals.lie_word_functional_of_graph_condition (C.proj ≫ p')
            ((ideal_sheaf_image_1 j I).comap C.proj) []).theta_value_entry_nonvanishing :=
          @h_loc_17970 (scheme_with_ideal k X' p' (ideal_sheaf_image_1 j I) []) h_le_6138 C.finite_local_ideals.lie_word_functional_of_graph_condition
            (C.proj ≫ p') C.proj h_loc_23108 h_loc_9461 rfl
        have h_mem_1658 : (scheme_with_ideal k C.associated_scheme (C.structure_morphism_3 ≫ p)
            (I.comap C.structure_morphism_3) []).theta_value_entry_nonvanishing :=
          @h_loc_17970 (scheme_with_ideal k X p I []) h_le_8802 C.associated_scheme (C.structure_morphism_3 ≫ p)
            C.structure_morphism_3 h_loc_16780 h_loc_22204 rfl
        have h_loc_24976 : is_admissible_center (I.comap C.structure_morphism_3) := h_mem_1658.sheaf_membership_identity
        have h_loc_283 : is_admissible_center C.subscheme_ideal := by
          rcases Nat.eq_zero_or_pos c' with hc0 | hc1
          · have hiso : IsIso C.to_closed_subscheme := C.is_iso_of_codimension_one (by omega)
            have hinv : ideal_sheaf_image_1 C.to_closed_subscheme (I.comap C.structure_morphism_3)
                = (I.comap C.structure_morphism_3).comap (CategoryTheory.inv C.to_closed_subscheme) :=
              ideal_image_iso_eq_comap_inv C.to_closed_subscheme (I.comap C.structure_morphism_3)
            have h2 : is_admissible_center
                ((I.comap C.structure_morphism_3).comap (asIso C.to_closed_subscheme).symm.hom) :=
              admissible_center_comap_iso (asIso C.to_closed_subscheme).symm
                (I.comap C.structure_morphism_3) h_loc_24976
            rw [h_loc_6394, hinv]
            exact h2
          · have h_loc_16871 : relative_morphism_condition C.structure_morphism_to_field C.to_closed_subscheme c' :=
              C.presentation_codimension_step
            refine C.presentation_chart_ideal ?_
            intro x
            obtain ⟨U, hxU, mm, ch, S, hcard, heq⟩ := h_loc_16871 x
            exact ⟨U, hxU, mm, ch, S, Finset.card_pos.mp (by omega), heq⟩
        have h_mem_40 : (scheme_with_ideal k C.associated_scheme_2 C.structure_morphism_to_field C.subscheme_ideal []).theta_value_entry_nonvanishing :=
          finite_type_ideal_property k C.associated_scheme_2 C.structure_morphism_to_field C.subscheme_ideal h_loc_283 []
            (ideal_sheaves_nil_of_smooth_1 C.structure_morphism_to_field)
        have hspec := matrix_radius_condition.specialization_condition_at hB (m + 1)
        have h_loc_21075 := matrix_radius_condition.iterate_reduction_certificate hB (m + 1)
        have hA : blowup_sequences_compatible C.to_closed_subscheme
            (matrix_radius_condition.unit_order_boundary_sequence k C.associated_scheme (C.structure_morphism_3 ≫ p) (I.comap C.structure_morphism_3) []).toBlowupSequence_1
            (matrix_radius_condition.unit_order_boundary_sequence k C.associated_scheme_2 C.structure_morphism_to_field C.subscheme_ideal []).toBlowupSequence_1 := by
          rcases Nat.eq_zero_or_pos c' with hc0 | hc1
          · have hiso : IsIso C.to_closed_subscheme := C.is_iso_of_codimension_one (by omega)
            have h_loc_2917 : AlgebraicGeometry.Smooth C.to_closed_subscheme := inferInstance
            have h_surj_16 : AlgebraicGeometry.Surjective C.to_closed_subscheme := inferInstance
            have hcomap : C.subscheme_ideal.comap C.to_closed_subscheme = I.comap C.structure_morphism_3 := by
              rw [h_loc_6394]
              exact comap_image_closed_immersion C.to_closed_subscheme (I.comap C.structure_morphism_3)
            have h_loc_18906 : (scheme_with_ideal k C.associated_scheme (C.structure_morphism_3 ≫ p)
                (C.subscheme_ideal.comap C.to_closed_subscheme) []).theta_value_entry_nonvanishing := by
              rw [hcomap]
              exact h_mem_1658
            have commuting_matrix_polynomial_relation : scheme_data_compatible C.to_closed_subscheme
                ((matrix_radius_condition.scheme_data_at (m + 1)).scheme_condition_12 (scheme_with_ideal k C.associated_scheme
                  (C.structure_morphism_3 ≫ p) (C.subscheme_ideal.comap C.to_closed_subscheme) [])).toBlowupSequence_1
                ((matrix_radius_condition.scheme_data_at (m + 1)).scheme_condition_12 (scheme_with_ideal k C.associated_scheme_2
                  C.structure_morphism_to_field C.subscheme_ideal [])).toBlowupSequence_1 :=
              @MarkedReductionCertificate.smooth_pullback_dimension_property _ _ _ hspec
                (scheme_with_ideal k C.associated_scheme_2 C.structure_morphism_to_field C.subscheme_ideal []) h_mem_40
                (show scheme_complexity C.associated_scheme_2 ≤ m + 1 by omega)
                C.associated_scheme (C.structure_morphism_3 ≫ p) C.to_closed_subscheme h_loc_2917 h_surj_16 h_loc_23977 h_loc_18906
                (show scheme_complexity C.associated_scheme ≤ m + 1 by omega)
            rw [hcomap] at commuting_matrix_polynomial_relation
            rw [scheme_condition_of_complexity_le matrix_radius_condition k C.associated_scheme (C.structure_morphism_3 ≫ p)
                (I.comap C.structure_morphism_3) [] (m + 1) (by omega),
              scheme_condition_of_complexity_le matrix_radius_condition k C.associated_scheme_2 C.structure_morphism_to_field C.subscheme_ideal []
                (m + 1) (by omega)] at commuting_matrix_polynomial_relation
            exact blowup_sequences_compatible.compatible_of_scheme_data C.to_closed_subscheme commuting_matrix_polynomial_relation
          · have h_loc_16871 : relative_morphism_condition C.structure_morphism_to_field C.to_closed_subscheme c' :=
              C.presentation_codimension_step
            rw [h_loc_6394]
            exact ih k hcz C.associated_scheme C.associated_scheme_2 (C.structure_morphism_3 ≫ p) C.structure_morphism_to_field
              C.to_closed_subscheme inferInstance inferInstance h_loc_22204 h_loc_11148 inferInstance h_loc_15370
              h_loc_23977 hc1 h_loc_16871 (I.comap C.structure_morphism_3) h_loc_24976
              (by rw [← h_loc_6394]; exact h_loc_283)
        have h_loc_3747 : (scheme_with_ideal k C.finite_local_ideals.lie_word_functional_of_graph_condition (C.proj ≫ p')
            ((ideal_sheaf_image_1 j I).comap C.proj) []).admissible_scheme_with_ideal := by
          rw [SchemeOverField.order_bound_iff]
          intro x
          have h1 : ideal_order_at ((ideal_sheaf_image_1 j I).comap C.proj) x ≤ 1 := by
            rw [ideal_order_at_smooth_comap k p' C.proj (ideal_sheaf_image_1 j I) x]
            exact horder (C.proj.base x)
          refine le_trans h1 (le_of_eq ?_)
          exact Nat.cast_one.symm
        have height_ratio_le : ideal_sheaf_over_field_condition (C.proj ≫ p')
            (Scheme.Hom.ker C.finite_local_ideals.local_ideal_sheaf.subschemeι) := by
          rw [Scheme.IdealSheafData.ker_subschemeι]
          exact C.local_coordinate_chart_condition
        have h_loc_6443 : blowup_sequences_compatible C.finite_local_ideals.local_ideal_sheaf.subschemeι
            ((matrix_radius_condition.iterate_scheme_transform (m + 1)).scheme_condition_12 (scheme_with_ideal k C.associated_scheme_2 C.structure_morphism_to_field
              C.subscheme_ideal [])).toBlowupSequence_1
            ((matrix_radius_condition.scheme_data_at (m + 1)).scheme_with_ideal_condition (scheme_with_ideal k C.finite_local_ideals.lie_word_functional_of_graph_condition
              (C.proj ≫ p') ((ideal_sheaf_image_1 j I).comap C.proj) [])).toBlowupSequence_1 :=
          @IdealSequenceCertificate.pushforward _ _ _ h_loc_21075
            (scheme_with_ideal k C.finite_local_ideals.lie_word_functional_of_graph_condition (C.proj ≫ p')
              ((ideal_sheaf_image_1 j I).comap C.proj) []) h_le_18
            (show scheme_complexity C.finite_local_ideals.lie_word_functional_of_graph_condition ≤ m + 1 by omega) h_loc_3747 rfl rfl
            C.associated_scheme_2 C.structure_morphism_to_field C.finite_local_ideals.local_ideal_sheaf.subschemeι h_loc_8987 rfl height_ratio_le
            C.subscheme_ideal h_mem_40 h_le_4621 h_loc_5428
        rw [matrix_radius_condition.iterate_transform_succ m, scheme_condition_of_complexity_le matrix_radius_condition k C.associated_scheme_2 C.structure_morphism_to_field
          C.subscheme_ideal [] m (by omega)] at h_loc_6443
        have h_loc_3276 : ((matrix_radius_condition.scheme_data_at (m + 1)).scheme_condition_12 (scheme_with_ideal k
            C.finite_local_ideals.lie_word_functional_of_graph_condition (C.proj ≫ p') ((ideal_sheaf_image_1 j I).comap C.proj) [])).isomorphic_blowup_sequences
            ((matrix_radius_condition.scheme_data_at (m + 1)).scheme_with_ideal_condition (scheme_with_ideal k C.finite_local_ideals.lie_word_functional_of_graph_condition
              (C.proj ≫ p') ((ideal_sheaf_image_1 j I).comap C.proj) [])).toBlowupSequence_1 :=
          hspec.dimension_reduction_eq (scheme_with_ideal k C.finite_local_ideals.lie_word_functional_of_graph_condition (C.proj ≫ p')
            ((ideal_sheaf_image_1 j I).comap C.proj) []) h_le_18
            (show scheme_complexity C.finite_local_ideals.lie_word_functional_of_graph_condition ≤ m + 1 by omega) rfl h_loc_3747
        rw [scheme_condition_of_complexity_le matrix_radius_condition k C.finite_local_ideals.lie_word_functional_of_graph_condition (C.proj ≫ p')
          ((ideal_sheaf_image_1 j I).comap C.proj) [] (m + 1) (by omega)] at h_loc_3276
        have h_loc_5646 := blowup_sequences_compatible.finite_blowup_sequence_of_relation C.finite_local_ideals.local_ideal_sheaf.subschemeι
          h_loc_6443 (BlowupSequence_1.isomorphic_blowup_sequences.symm h_loc_3276)
        have h_loc_10921 : ∀ i : ℕ, i ≤ (matrix_radius_condition.unit_order_boundary_sequence k C.associated_scheme_2 C.structure_morphism_to_field
            C.subscheme_ideal []).toBlowupSequence_1.length →
            AlgebraicGeometry.IsNoetherian ((matrix_radius_condition.unit_order_boundary_sequence k C.associated_scheme_2 C.structure_morphism_to_field
              C.subscheme_ideal []).toBlowupSequence_1.extend_by_product i) :=
          fun i hi => noetherian_extend_by_product _ i hi
        have h_loc_1085 : ∀ i : ℕ, i ≤ (matrix_radius_condition.unit_order_boundary_sequence k C.finite_local_ideals.lie_word_functional_of_graph_condition (C.proj ≫ p')
            ((ideal_sheaf_image_1 j I).comap C.proj) []).toBlowupSequence_1.length →
            AlgebraicGeometry.IsNoetherian ((matrix_radius_condition.unit_order_boundary_sequence k C.finite_local_ideals.lie_word_functional_of_graph_condition (C.proj ≫ p')
              ((ideal_sheaf_image_1 j I).comap C.proj) []).toBlowupSequence_1.extend_by_product i) :=
          fun i hi => noetherian_extend_by_product _ i hi
        have hcomp := blowup_sequences_compatible.comp C.to_closed_subscheme C.finite_local_ideals.local_ideal_sheaf.subschemeι
          h_loc_10921 h_loc_1085 hA h_loc_5646
        have h_loc_8352 : blowup_sequences_compatible C.chart_projection
            (matrix_radius_condition.unit_order_boundary_sequence k C.associated_scheme (C.structure_morphism_3 ≫ p) (I.comap C.structure_morphism_3) []).toBlowupSequence_1
            (matrix_radius_condition.unit_order_boundary_sequence k C.finite_local_ideals.lie_word_functional_of_graph_condition (C.proj ≫ p')
              ((ideal_sheaf_image_1 j I).comap C.proj) []).toBlowupSequence_1 :=
          blowup_sequence_compatible_1 C.closed_subscheme_lift_comp hcomp
        have hres : scheme_resolution_property_3.{u} := scheme_resolution
        have h_loc_21380 : scheme_resolution_hypothesis.{u} := scheme_ideal_principle
        have h_loc_6127 := IdealBoundarySequence.compatible_tower_admissible_1 h_loc_21380 h_le_8802
          (matrix_radius_condition.unit_order_boundary_sequence k X p I [])
        have h_loc_3154 := closed_immersion_resolution_comparison j
          (SchemeTowerOver.to_scheme_tower (matrix_radius_condition.unit_order_boundary_sequence k X p I []).toBlowupSequence_1) hres
          noetherian_scheme_condition h_loc_6127
        obtain ⟨u0, h_ne_zero_277⟩ : ∃ u0 : BlowupSequence_1 X',
            blowup_sequences_compatible j (matrix_radius_condition.unit_order_boundary_sequence k X p I []).toBlowupSequence_1 u0 :=
          ⟨_, blowup_sequences_compatible.compatible_of_sequence_equiv j (tower_of_centers_compatible _) h_loc_3154⟩
        have ht' : scheme_data_compatible C.proj (u0.flat_pullback C.proj) u0 :=
          flat_base_change_compatible u0 C.proj
        have hsS : scheme_data_compatible C.structure_morphism_3
            ((matrix_radius_condition.scheme_data_at (m + 1)).scheme_condition_12 (scheme_with_ideal k C.associated_scheme
              (C.structure_morphism_3 ≫ p) (I.comap C.structure_morphism_3) [])).toBlowupSequence_1
            ((matrix_radius_condition.scheme_data_at (m + 1)).scheme_condition_12 (scheme_with_ideal k X p I [])).toBlowupSequence_1 :=
          @MarkedReductionCertificate.smooth_pullback_dimension_property _ _ _ hspec
            (scheme_with_ideal k X p I []) h_le_8802 (show scheme_complexity X ≤ m + 1 by omega)
            C.associated_scheme (C.structure_morphism_3 ≫ p) C.structure_morphism_3 h_loc_16780 h_surj_5 rfl h_mem_1658
            (show scheme_complexity C.associated_scheme ≤ m + 1 by omega)
        rw [scheme_condition_of_complexity_le matrix_radius_condition k C.associated_scheme (C.structure_morphism_3 ≫ p) (I.comap C.structure_morphism_3) []
            (m + 1) (by omega),
          scheme_condition_of_complexity_le matrix_radius_condition k X p I [] (m + 1) (by omega)] at hsS
        have h_mem_603 : scheme_data_compatible C.proj
            ((matrix_radius_condition.scheme_data_at (m + 1)).scheme_condition_12 (scheme_with_ideal k C.finite_local_ideals.lie_word_functional_of_graph_condition
              (C.proj ≫ p') ((ideal_sheaf_image_1 j I).comap C.proj) [])).toBlowupSequence_1
            ((matrix_radius_condition.scheme_data_at (m + 1)).scheme_condition_12
              (scheme_with_ideal k X' p' (ideal_sheaf_image_1 j I) [])).toBlowupSequence_1 :=
          @MarkedReductionCertificate.smooth_pullback_dimension_property _ _ _ hspec
            (scheme_with_ideal k X' p' (ideal_sheaf_image_1 j I) []) h_le_6138
            (show scheme_complexity X' ≤ m + 1 by omega) C.finite_local_ideals.lie_word_functional_of_graph_condition (C.proj ≫ p')
            C.proj h_loc_23108 h_surj_3 rfl h_le_18
            (show scheme_complexity C.finite_local_ideals.lie_word_functional_of_graph_condition ≤ m + 1 by omega)
        rw [scheme_condition_of_complexity_le matrix_radius_condition k C.finite_local_ideals.lie_word_functional_of_graph_condition (C.proj ≫ p')
            ((ideal_sheaf_image_1 j I).comap C.proj) [] (m + 1) (by omega),
          scheme_condition_of_complexity_le matrix_radius_condition k X' p' (ideal_sheaf_image_1 j I) [] (m + 1) (by omega)] at h_mem_603
        have height_linear_forms_le := blowup_sequences_compatible.blowup_sequence_pullback_compatible j C.chart_projection C.proj C.structure_morphism_3
          C.chart_projection_is_pullback.flip (matrix_radius_condition.unit_order_boundary_sequence k X p I []).toBlowupSequence_1 u0
          (matrix_radius_condition.unit_order_boundary_sequence k C.associated_scheme (C.structure_morphism_3 ≫ p) (I.comap C.structure_morphism_3) []).toBlowupSequence_1
          (u0.flat_pullback C.proj)
          (fun i hi => locally_noetherian_tower_stage u0 i hi)
          (fun i hi => locally_noetherian_tower_stage (u0.flat_pullback C.proj) i hi)
          h_ne_zero_277 hsS ht'
        have huniq := blowup_sequences_compatible.blowup_sequence_compatible_of_restriction C.chart_projection height_linear_forms_le h_loc_8352
        have hdesc := scheme_data_compatible.ten_variable_degree_induction ht' h_mem_603 huniq
        exact blowup_sequences_compatible.finite_blowup_sequence_of_relation j h_ne_zero_277 hdesc

theorem scheme_induction_of_specialization (B : SpecializationInduction.{u}) (hB : B.SchemeInductionHypotheses)
    (h_loc_17970 : smooth_center_condition_1.{u}) : specialization_induction_condition.{u} B := by
  intro k integrable_fderiv_smul h_arg_7360 X X' p ism exists_local_implicit_solution h_arg_6174 p' h_arg_7544 h_arg_8058 h_arg_1472 j weighted_polynomial_degree h_le_639 c hc h_mem_2244 I hI h_loc_10143 _ _
  exact specialization_all_orders B hB h_loc_17970 c k h_arg_7360 X X' p p' j ism exists_local_implicit_solution h_arg_6174 h_arg_7544 h_arg_8058 h_arg_1472 h_le_639 hc h_mem_2244 I hI h_loc_10143

theorem scheme_condition_of_induction (B : SpecializationInduction.{u}) (hB : B.SchemeInductionHypotheses) :
    specialization_induction_condition.{u} B :=
  scheme_induction_of_specialization B hB specialization_principle

end SchemeGeometry_7
