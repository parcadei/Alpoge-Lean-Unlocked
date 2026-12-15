import Mathlib
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.TenVariableDegreeInduction_M28136
import R.MatrixMeasureMulLe_M80962
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.FiniteBlowupSequenceOfRelation_M38357
import R.CubicSplittingHeightTransfer_M17238
import R.CubicSplittingHeightTransfer_M97270
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

private theorem support_eq_range_subscheme {X : Scheme.{u}} (I : X.IdealSheafData) :
    (↑I.support : Set ↥X) = Set.range (⇑I.subschemeι.base) := by
  simp

private theorem is_empty_top_subscheme (X : Scheme.{u}) :
    IsEmpty ↥((⊤ : X.IdealSheafData).subscheme) := by
  have h2 : (↑(⊤ : X.IdealSheafData).support : Set ↥X) = ∅ :=
    (Scheme.IdealSheafData.eq_top_iff_support_empty (⊤ : X.IdealSheafData)).mp rfl
  rw [support_eq_range_subscheme] at h2
  exact Set.range_eq_empty_iff.mp h2

theorem eq_top_of_image_eq_top {S X : Scheme.{u}} (σ : S ⟶ X) (J : S.IdealSheafData)
    (h : ideal_sheaf_image_1 σ J = ⊤) : J = ⊤ := by
  have exists_det_difference_representation : (J.subschemeι ≫ σ).ker = ⊤ := by
    rw [← ideal_sheaf_image_eq_kernel]
    exact h
  have hle : (⊤ : X.IdealSheafData).subschemeι.ker ≤ (J.subschemeι ≫ σ).ker :=
    le_of_eq (by rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, exists_det_difference_representation])
  have int_109 : IsEmpty ↥J.subscheme := by
    refine ⟨fun z => ?_⟩
    exact (is_empty_top_subscheme X).elim
      ((IsClosedImmersion.lift (⊤ : X.IdealSheafData).subschemeι (J.subschemeι ≫ σ) hle).base z)
  rw [Scheme.IdealSheafData.eq_top_iff_support_empty, support_eq_range_subscheme,
    Set.range_eq_empty_iff]
  exact int_109

private theorem transform_boundary_nil (T : SchemeOverField.{u}) (h : T.boundary = []) :
    (SchemeGeometry_1.cubic_splitting_height_transfer T).boundary = [] := by
  unfold SchemeGeometry_1.cubic_splitting_height_transfer
  simp [h]

private theorem finite_type_condition_of_mult_one (T : SchemeOverField.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec) (h : T.mult = 1) :
    T.finite_type_ideal_condition hft := by
  unfold SchemeOverField.finite_type_ideal_condition
  simp only [h]
  apply ideal_order_condition_one

private theorem tower_heq_of_eq {S₁ S₂ : SchemeOverField.{u}} (h : S₁ = S₂)
    (L : scheme_parameter_type.{u}) : HEq (L S₁).toBlowupSequence_1 (L S₂).toBlowupSequence_1 := by
  cases h
  rfl

namespace SchemeConstructions_1

theorem scheme_induction_of_proper_center
    (hinv : IdealSheafLocusInvariance.{u}) (P Q : ℕ → Prop) (A : ℕ → scheme_parameter_type.{u})
    (L L' : scheme_parameter_type.{u})
    (h_loc_6437 : ProperCenterCondition hinv P A)
    (h_loc_6657 : SchemeInductionRules hinv P A L)
    (height_ratio_le : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) L)
    (hei_109 : MarkedReductionCertificate Q L L')
    (h_arg_9589 : ∀ a b : ℕ, a < b → P b → Q a)
    (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) (hP : P T.dim) (h_loc_11950 : T.admissible_scheme_with_ideal)
    (h_loc_8609 : T.boundary = []) (h_loc_2456 : T.mult = 1)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
    [IsClosedImmersion e] (hq : e ≫ T.structure_morphism_to_spec = q)
    (eval2_smul_of_is_homogeneous : ideal_sheaf_over_field_condition T.structure_morphism_to_spec (Scheme.Hom.ker e))
    (J : Y.IdealSheafData) (h_arg_10139 : (T.subst Y q J []).theta_value_entry_nonvanishing)
    (h_arg_6310 : (T.subst Y q J []).dim < T.dim)
    (h_loc_9447 : T.ideal = ideal_sheaf_image_1 e J) :
    blowup_sequences_compatible e (L (T.subst Y q J [])).toBlowupSequence_1
      (combine_ideal_sheaf_loci hinv A T).toBlowupSequence_1 := by
  have h_loc_24133 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞) :=
    (SchemeOverField.order_bound_iff T).mp h_loc_11950
  have h_loc_15167 : Q (T.subst Y q J []).dim := h_arg_9589 _ _ h_arg_6310 hP
  by_cases hemp : order_at_least_locus T.ideal T.mult = ∅
  · have hlen0 : (combine_ideal_sheaf_loci hinv A T).length = 0 :=
      combined_length_zero hinv P A T wed_100 hP h_loc_24133 hemp
    have h1 : order_at_least_locus T.ideal 1 = ∅ := by
      rw [← h_loc_2456]
      exact hemp
    have hsupp : (↑T.ideal.support : Set ↥T.scheme) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have hx1 : x ∈ order_at_least_locus T.ideal 1 := (order_one_locus_iff_support T.ideal x).mpr hx
      rw [h1] at hx1
      exact hx1
    have htop : T.ideal = ⊤ :=
      (Scheme.IdealSheafData.eq_top_iff_support_empty T.ideal).mpr hsupp
    have h_loc_21070 : J = ⊤ := by
      refine eq_top_of_image_eq_top e J ?_
      rw [← h_loc_9447]
      exact htop
    have hS : (L (T.subst Y q J [])).length = 0 := by
      refine hei_109.scheme_with_ideal_condition_1 (T.subst Y q J []) h_arg_10139 h_loc_15167 ?_
      rw [SchemeOverField.subst_ideal, SchemeOverField.subst_mult, h_loc_21070, h_loc_2456]
      exact order_locus_top 1 le_rfl
    exact blowup_sequences_compatible.compatible_of_length_zero e _ _ hS hlen0
  · have eva_108 : (order_at_least_locus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hH : CubicSplittingHeightData P T := ⟨hP, h_loc_24133, eva_108, wed_100⟩
    have h_mem_412 : CubicSplittingHeightData P (SchemeGeometry_1.cubic_splitting_height_transfer T) := hH.cubic_splitting_height_transfer h_loc_6657
    have h_le_6888 : (SchemeGeometry_1.cubic_splitting_height_transfer T).boundary = [] := transform_boundary_nil T h_loc_8609
    have h_loc_22687 : (SchemeGeometry_1.cubic_splitting_height_transfer T).mult = 1 := h_loc_2456
    have h_loc_16225 : e ≫ (SchemeGeometry_1.cubic_splitting_height_transfer T).structure_morphism_to_spec = q := hq
    have h_loc_18316 : ideal_sheaf_over_field_condition (SchemeGeometry_1.cubic_splitting_height_transfer T).structure_morphism_to_spec (Scheme.Hom.ker e) := eval2_smul_of_is_homogeneous
    have h_mem_1940 : ((SchemeGeometry_1.cubic_splitting_height_transfer T).subst Y q J []).theta_value_entry_nonvanishing := h_arg_10139
    have h_loc_2134 : (SchemeGeometry_1.cubic_splitting_height_transfer T).ideal = ideal_sheaf_image_1 e J := h_loc_9447
    have hci : @IsClosedImmersion Y (SchemeGeometry_1.cubic_splitting_height_transfer T).scheme e :=
      inferInstanceAs (IsClosedImmersion e)
    have h_loc_16081 : scheme_data_compatible (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_mem_412.valid)
        (transform_tower hinv A (SchemeGeometry_1.cubic_splitting_height_transfer T) h_mem_412.valid).blowup_sequence_of_tower_with_centers
        (A 0 ((SchemeGeometry_1.cubic_splitting_height_transfer T).with_boundary [Scheme.Hom.ker e])).toBlowupSequence_1 :=
      h_loc_6437.exists_quotient_derivation_of_etale (SchemeGeometry_1.cubic_splitting_height_transfer T) h_mem_412 h_le_6888 h_loc_22687 Y q e h_loc_16225 h_loc_18316 J h_mem_1940 h_loc_2134
    obtain ⟨d, hm, hpb, h_loc_3471⟩ := exists_compatible_scheme_tower hinv P A L h_loc_6437 h_loc_6657 T hH
    have exists_chain_preimage := h_loc_6657.structure_map_flat (SchemeGeometry_1.cubic_splitting_height_transfer T) h_mem_412
    have hsurj := h_loc_6657.surjective_of_finite_local_ideals (SchemeGeometry_1.cubic_splitting_height_transfer T) h_mem_412
    have hequiv : d.blowup_sequence_of_tower_with_centers.isomorphic_blowup_sequences
        (A 0 ((SchemeGeometry_1.cubic_splitting_height_transfer T).with_boundary [Scheme.Hom.ker e])).toBlowupSequence_1 :=
      @scheme_data_compatible.ten_variable_degree_induction _ _ _ exists_chain_preimage hsurj _ _ _ _ hpb h_loc_16081 (BlowupSequence_1.blowup_sequence_compatible_refl _)
    have h_loc_18568 : (combine_ideal_sheaf_loci hinv A T).toBlowupSequence_1 = d.blowup_sequence_of_tower_with_centers := by
      rw [h_loc_3471, ← SchemeAlgebra.maximal_boundary_tower_condition_1 T d hm]
      exact SchemeAlgebra.tower_of_centers_eq T d hm
    have h_loc_16603 :
        (A 0 ((SchemeGeometry_1.cubic_splitting_height_transfer T).with_boundary [Scheme.Hom.ker e])).toBlowupSequence_1.isomorphic_blowup_sequences
          (combine_ideal_sheaf_loci hinv A T).toBlowupSequence_1 := by
      rw [h_loc_18568]
      exact hequiv.symm
    have h_integrable_29 : (ker_subscheme_iso_source e).inv ≫ (Scheme.Hom.ker e).subschemeι = e :=
      ker_subscheme_iso_inv_comp e
    have h_loc_3682 : AlgebraicGeometry.Smooth ((ker_subscheme_iso_source e).inv) := inferInstance
    have h_surj_22 : AlgebraicGeometry.Surjective ((ker_subscheme_iso_source e).inv) := inferInstance
    have h_loc_19503 := h_loc_6657.normalized_gap_reduction_2 T wed_100 Y q e hq J h_arg_10139 (ker_subscheme_iso_source e).inv h_integrable_29
    have h_loc_4586 : ((SchemeGeometry_1.cubic_splitting_height_transfer T).with_boundary [Scheme.Hom.ker e]).theta_value_entry_nonvanishing :=
      h_loc_6657.empty_boundary_case T wed_100 h_loc_8609 Y q e hq eval2_smul_of_is_homogeneous
    have h_loc_16747 : P ((SchemeGeometry_1.cubic_splitting_height_transfer T).with_boundary [Scheme.Hom.ker e]).dim := by
      rw [SchemeOverField.with_boundary_dim]
      exact hP
    have h_loc_16473 : ((SchemeGeometry_1.cubic_splitting_height_transfer T).with_boundary [Scheme.Hom.ker e]).admissible_scheme_with_ideal := by
      rw [SchemeOverField.order_bound_iff]
      exact h_loc_24133
    have h_finite_6 : AlgebraicGeometry.LocallyOfFiniteType
        ((SchemeGeometry_1.cubic_splitting_height_transfer T).with_boundary [Scheme.Hom.ker e]).structure_morphism_to_spec :=
      h_loc_4586.membership_eq
    have h_loc_5998 : ((SchemeGeometry_1.cubic_splitting_height_transfer T).with_boundary [Scheme.Hom.ker e]).mult = 1 := by
      rw [SchemeOverField.with_boundary_mult]
      exact h_loc_22687
    have h_loc_14893 : ((SchemeGeometry_1.cubic_splitting_height_transfer T).with_boundary [Scheme.Hom.ker e]).finite_type_ideal_condition h_finite_6 :=
      finite_type_condition_of_mult_one _ h_finite_6 h_loc_5998
    have h_lt_701 : 0 < ((SchemeGeometry_1.cubic_splitting_height_transfer T).with_boundary [Scheme.Hom.ker e]).boundary.length := by
      rw [SchemeOverField.with_boundary_boundary]
      exact Nat.zero_lt_one
    have h_loc_1727 : (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structure_morphism_to_spec)
        (ideal_sheaf_image_1 (ker_subscheme_iso_source e).inv J) []).theta_value_entry_nonvanishing := h_loc_19503.1
    have h_subset_66 : (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structure_morphism_to_spec)
        (ideal_sheaf_image_1 (ker_subscheme_iso_source e).inv J) []).dim < T.dim := by
      rw [h_loc_19503.2]
      exact h_arg_6310
    have h_loc_11280 : T.ideal
        = ideal_sheaf_image_1 (Scheme.Hom.ker e).subschemeι
            (ideal_sheaf_image_1 (ker_subscheme_iso_source e).inv J) := by
      have h1 := ideal_image_comp_comap (ker_subscheme_iso_source e).inv
        (Scheme.Hom.ker e).subschemeι (ideal_sheaf_image_1 (ker_subscheme_iso_source e).inv J)
      rw [comap_image_closed_immersion, h_integrable_29] at h1
      rw [h_loc_9447]
      exact h1
    have h_loc_7536 : blowup_sequences_compatible (Scheme.Hom.ker e).subschemeι
        (L (T.subst (Scheme.Hom.ker e).subscheme
            ((Scheme.Hom.ker e).subschemeι ≫ T.structure_morphism_to_spec)
            (ideal_sheaf_image_1 (ker_subscheme_iso_source e).inv J) [])).toBlowupSequence_1
        (A 0 ((SchemeGeometry_1.cubic_splitting_height_transfer T).with_boundary [Scheme.Hom.ker e])).toBlowupSequence_1 :=
      (height_ratio_le 0).pushforward ((SchemeGeometry_1.cubic_splitting_height_transfer T).with_boundary [Scheme.Hom.ker e]) h_loc_4586
        h_loc_16747 h_loc_16473 h_loc_14893 h_lt_701 h_loc_5998 (ideal_sheaf_image_1 (ker_subscheme_iso_source e).inv J) h_loc_1727 h_subset_66 h_loc_11280
    have h_loc_13 : Q (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structure_morphism_to_spec)
        (ideal_sheaf_image_1 (ker_subscheme_iso_source e).inv J) []).dim := h_arg_9589 _ _ h_subset_66 hP
    have h_loc_7370 : (ker_subscheme_iso_source e).inv ≫ (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structure_morphism_to_spec)
        (ideal_sheaf_image_1 (ker_subscheme_iso_source e).inv J) []).structure_morphism_to_spec = q := by
      have h0 : (ker_subscheme_iso_source e).inv
          ≫ ((Scheme.Hom.ker e).subschemeι ≫ T.structure_morphism_to_spec) = q := by
        rw [← Category.assoc, h_integrable_29]
        exact hq
      exact h0
    have h_loc_20166 : ((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structure_morphism_to_spec)
        (ideal_sheaf_image_1 (ker_subscheme_iso_source e).inv J) []).pullback_scheme_data Y q
          (ker_subscheme_iso_source e).inv).with_boundary []
        = T.subst Y q J [] := by
      show T.subst Y q
          ((ideal_sheaf_image_1 (ker_subscheme_iso_source e).inv J).comap (ker_subscheme_iso_source e).inv) []
        = T.subst Y q J []
      rw [comap_image_closed_immersion]
    have hbe : SchemeOverField.boundary_list_relation
        ((T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.structure_morphism_to_spec)
          (ideal_sheaf_image_1 (ker_subscheme_iso_source e).inv J) []).pullback_scheme_data Y q
            (ker_subscheme_iso_source e).inv).boundary [] :=
      SchemeOverField.boundary_list_relation.exists_root_reflection_matrix []
    have hvalid' : (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structure_morphism_to_spec)
        (ideal_sheaf_image_1 (ker_subscheme_iso_source e).inv J) []).pullback_scheme_data Y q
          (ker_subscheme_iso_source e).inv).with_boundary []).theta_value_entry_nonvanishing := by
      rw [h_loc_20166]
      exact h_arg_10139
    have hQ' : Q (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structure_morphism_to_spec)
        (ideal_sheaf_image_1 (ker_subscheme_iso_source e).inv J) []).pullback_scheme_data Y q
          (ker_subscheme_iso_source e).inv).with_boundary []).dim := by
      rw [h_loc_20166]
      exact h_loc_15167
    have hstrict := @MarkedReductionCertificate.char_zero_scheme_condition Q L L' hei_109
      (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structure_morphism_to_spec)
        (ideal_sheaf_image_1 (ker_subscheme_iso_source e).inv J) []) h_loc_1727 h_loc_13 Y q ((ker_subscheme_iso_source e).inv)
      h_loc_3682 h_surj_22 h_loc_7370 [] hbe hvalid' hQ'
    have h_loc_2546 : (L (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structure_morphism_to_spec)
        (ideal_sheaf_image_1 (ker_subscheme_iso_source e).inv J) []).pullback_scheme_data Y q
          (ker_subscheme_iso_source e).inv).with_boundary [])).toBlowupSequence_1
        = (L (T.subst Y q J [])).toBlowupSequence_1 :=
      eq_of_heq (tower_heq_of_eq h_loc_20166 L)
    have h_loc_17365 : scheme_data_compatible ((ker_subscheme_iso_source e).inv)
        (L (T.subst Y q J [])).toBlowupSequence_1
        (L (T.subst (Scheme.Hom.ker e).subscheme
            ((Scheme.Hom.ker e).subschemeι ≫ T.structure_morphism_to_spec)
            (ideal_sheaf_image_1 (ker_subscheme_iso_source e).inv J) [])).toBlowupSequence_1 := by
      rw [← h_loc_2546]
      exact hstrict
    have h_loc_1396 : blowup_sequences_compatible e (L (T.subst Y q J [])).toBlowupSequence_1
        (A 0 ((SchemeGeometry_1.cubic_splitting_height_transfer T).with_boundary [Scheme.Hom.ker e])).toBlowupSequence_1 :=
      blowup_sequences_compatible.blowup_compatible_of_iso (ker_subscheme_iso_source e).inv (Scheme.Hom.ker e).subschemeι e
        h_integrable_29.symm h_loc_17365 h_loc_7536
    exact blowup_sequences_compatible.finite_blowup_sequence_of_relation e h_loc_1396 h_loc_16603

end SchemeConstructions_1

end SchemeGeometry_7
