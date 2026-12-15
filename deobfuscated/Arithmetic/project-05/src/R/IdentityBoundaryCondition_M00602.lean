import Mathlib
import R.LiftUnique_M92452
import R.SchemeResolutionProperty_M25534
import R.IsNoetherianOfIdealMorphism_M73586
import R.LaurentCoefficientBound_M09965
import R.BlowupChartCoordinateApply_M68617
import R.NotMemSupportOfRestrictEqTop_M78761
import R.RestrictCoordinateIdeal_M86799
import R.SupportSubschemeOpenIdeal_M38065
import R.EtaleCoordinateChart_M97060
import R.TransformListTopCons_M72361
import R.IdealBoundaryOfSmoothCenter_M97966
import R.MemOrderAtLeastLocus_M29553
import R.MapComapClosedImmersion_M18840
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M10244
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

theorem boundary_subscheme_noetherian (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) :
    TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme := by
  have := hV.is_noetherian_of_ideal_morphism
  have h_loc_6245 := AlgebraicGeometry.Scheme.Hom.isClosedEmbedding
    (T.boundary.get ⟨j, hj⟩).subschemeι
  exact h_loc_6245.toIsEmbedding.toIsInducing.noetherianSpace

abbrev boundary_component_locus (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    Set ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
  {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
    connectedComponent x ⊆
      ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' order_at_least_locus T.ideal T.mult}

theorem is_closed_boundary_component_locus (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) :
    IsClosed (boundary_component_locus T j hj) := by
  have := boundary_subscheme_noetherian T hV j hj
  exact TopologicalSpace.NoetherianSpace.is_closed_component_subset_locus
    ↥(T.boundary.get ⟨j, hj⟩).subscheme
    (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' order_at_least_locus T.ideal T.mult)

theorem boundary_ideal_eq_open_subscheme_ideal (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen (boundary_component_locus T j hj)) :
    SchemeGeometry.boundary_ideal_sheaf T j hj =
      ideal_sheaf_of_subscheme_open (T.boundary.get ⟨j, hj⟩) ⟨boundary_component_locus T j hj, h⟩ :=
  SchemeGeometry.boundary_ideal_eq_of_locus_1 T j hj h

theorem boundary_ideal_top_of_not_open (T : SchemeOverField.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (h : ¬ IsOpen (boundary_component_locus T j hj)) :
    SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤ :=
  SchemeGeometry.boundary_eq_of_order_locus T j hj h

theorem boundary_member_over_field (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) :
    ideal_sheaf_over_field_condition T.structure_morphism_to_spec (T.boundary.get ⟨j, hj⟩) := by
  have hmem : T.boundary.get ⟨j, hj⟩ ∈ T.boundary := by
    simp only [List.get_eq_getElem]
    exact List.getElem_mem hj
  exact ((boundary_condition_iff T.structure_morphism_to_spec T.boundary).1 hV.scheme_compatibility).1 _ hmem

theorem boundary_support_subset_order_locus (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) :
    (((SchemeGeometry.boundary_ideal_sheaf T j hj).support : Set ↥T.scheme)) ⊆ order_at_least_locus T.ideal T.mult := by
  by_cases h : IsOpen (boundary_component_locus T j hj)
  · have nonvanishing_on_closed_ball_of_frequently : IsClosed (((⟨boundary_component_locus T j hj, h⟩ :
        (T.boundary.get ⟨j, hj⟩).subscheme.Opens) :
          Set ↥(T.boundary.get ⟨j, hj⟩).subscheme)) := is_closed_boundary_component_locus T hV j hj
    rw [boundary_ideal_eq_open_subscheme_ideal T j hj h,
      support_subscheme_open_ideal (T.boundary.get ⟨j, hj⟩) ⟨boundary_component_locus T j hj, h⟩ nonvanishing_on_closed_ball_of_frequently]
    rintro y ⟨x, hx, rfl⟩
    have hx' : connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' order_at_least_locus T.ideal T.mult := hx
    exact hx' mem_connectedComponent
  · rw [boundary_ideal_top_of_not_open T j hj h]
    intro x hx
    have hx' : x ∈ (⊤ : T.scheme.IdealSheafData).support := hx
    rw [mem_support_iff_stalk_ne_top] at hx'
    exact absurd (ideal_sheaf_stalk_top x) hx'

theorem boundary_subscheme_smooth (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) :
    Smooth ((SchemeGeometry.boundary_ideal_sheaf T j hj).subschemeι ≫ T.structure_morphism_to_spec) := by
  have h_loc_14775 : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := hV.smooth
  by_cases h : IsOpen (boundary_component_locus T j hj)
  · have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) :=
      ((smooth_condition_iff T.structure_morphism_to_spec (T.boundary.get ⟨j, hj⟩)).1
        (boundary_member_over_field T hV j hj)).2
    rw [boundary_ideal_eq_open_subscheme_ideal T j hj h]
    exact smooth_open_subscheme (T.boundary.get ⟨j, hj⟩)
      ⟨boundary_component_locus T j hj, h⟩ (is_closed_boundary_component_locus T hV j hj) T.structure_morphism_to_spec
  · rw [boundary_ideal_top_of_not_open T j hj h]
    exact ((smooth_condition_iff T.structure_morphism_to_spec (⊤ : T.scheme.IdealSheafData)).1
      (top_ideal_over_smooth_field T.structure_morphism_to_spec)).2

theorem exists_boundary_coordinate_chart_1 (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) (x : ↥T.scheme)
    (hx : x ∈ (SchemeGeometry.boundary_ideal_sheaf T j hj).support) :
    ∃ (U : T.scheme.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart T.structure_morphism_to_spec U n)
      (a : ℕ → Option (Fin n)) (b : Fin n),
      a j = some b ∧
      (∀ (i : ℕ) (hi : i < T.boundary.length), a i = none →
        restrict_ideal_sheaf (T.boundary.get ⟨i, hi⟩) U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < T.boundary.length) (t : Fin n), a i = some t →
        restrict_ideal_sheaf (T.boundary.get ⟨i, hi⟩) U = c.coordinate_stratum_ideal_1 {t}) ∧
      (∀ (i i' : ℕ), i < T.boundary.length → i' < T.boundary.length →
        ∀ t : Fin n, a i = some t → a i' = some t → i = i') ∧
      restrict_ideal_sheaf (SchemeGeometry.boundary_ideal_sheaf T j hj) U = c.coordinate_stratum_ideal_1 {b} := by
  classical
  by_cases hopen : IsOpen (boundary_component_locus T j hj)
  · have h_loc_8541 : IsClosed (boundary_component_locus T j hj) := is_closed_boundary_component_locus T hV j hj
    have hpre : SchemeGeometry.boundary_ideal_sheaf T j hj =
        ideal_sheaf_of_subscheme_open (T.boundary.get ⟨j, hj⟩)
          (⟨boundary_component_locus T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) :=
      boundary_ideal_eq_open_subscheme_ideal T j hj hopen
    have h1 : x ∈ ((ideal_sheaf_of_subscheme_open (T.boundary.get ⟨j, hj⟩)
        (⟨boundary_component_locus T j hj, hopen⟩ :
          (T.boundary.get ⟨j, hj⟩).subscheme.Opens)).support : Set ↥T.scheme) := by
      rw [← hpre]
      exact hx
    rw [support_subscheme_open_ideal (T.boundary.get ⟨j, hj⟩)
      (⟨boundary_component_locus T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) h_loc_8541] at h1
    obtain ⟨U₀, h_arg_9068, hU₀⟩ := exists_open_preimage_le (T.boundary.get ⟨j, hj⟩)
      (⟨boundary_component_locus T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) x h1
    obtain ⟨U₁, h_arg_3544, n, c, a, hinj, hnone, hsome⟩ :=
      (((boundary_condition_iff T.structure_morphism_to_spec T.boundary).1 hV.scheme_compatibility).2 x).exists_siegel_combination_matrix
    have hUle : U₀ ⊓ U₁ ≤ U₁ := inf_le_right
    have hxU : x ∈ U₀ ⊓ U₁ := ⟨h_arg_9068, h_arg_3544⟩
    have h_le_2586 : ((T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹ᵁ (U₀ ⊓ U₁)) ≤
        (⟨boundary_component_locus T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) := by
      intro y hy
      exact hU₀ hy.1
    have h_loc_3043 : restrict_ideal_sheaf (SchemeGeometry.boundary_ideal_sheaf T j hj) (U₀ ⊓ U₁) =
        restrict_ideal_sheaf (T.boundary.get ⟨j, hj⟩) (U₀ ⊓ U₁) := by
      rw [hpre]
      exact restrict_subscheme_open_eq _ _ h_loc_8541 _ h_le_2586
    have h_ne_117 : a j ≠ none := by
      intro haj
      have h2 : restrict_ideal_sheaf (T.boundary.get ⟨j, hj⟩) U₁ = ⊤ := by
        simpa only [List.get_eq_getElem] using hnone j hj haj
      have h3 : restrict_ideal_sheaf (SchemeGeometry.boundary_ideal_sheaf T j hj) (U₀ ⊓ U₁) = ⊤ := by
        rw [h_loc_3043]
        exact restrict_eq_top_of_le _ hUle h2
      exact not_mem_support_of_restrict_eq_top _ _ x hxU h3 hx
    have hsplit : ∀ o : Option (Fin n), o ≠ none → ∃ b : Fin n, o = some b := by
      intro o ho
      cases o with
      | none => exact absurd rfl ho
      | some b => exact ⟨b, rfl⟩
    obtain ⟨b, hb⟩ := hsplit (a j) h_ne_117
    refine ⟨U₀ ⊓ U₁, hxU, n, c.exists_algebraically_closed_lift hUle, a, b, hb, ?_, ?_, ?_, ?_⟩
    · intro i hi hai
      refine restrict_eq_top_of_le _ hUle ?_
      simpa only [List.get_eq_getElem] using hnone i hi hai
    · intro i hi t hai
      refine restrict_coordinate_ideal hUle c _ {t} ?_
      simpa only [List.get_eq_getElem] using hsome i hi t hai
    · intro i i' hi hi' t h4 h5
      exact hinj i hi i' hi' t h4 h5
    · rw [h_loc_3043]
      refine restrict_coordinate_ideal hUle c _ {b} ?_
      simpa only [List.get_eq_getElem] using hsome j hj b hb
  · exfalso
    rw [boundary_ideal_top_of_not_open T j hj hopen] at hx
    exact (mem_support_iff_stalk_ne_top (⊤ : T.scheme.IdealSheafData) x).1 hx
      (ideal_sheaf_stalk_top x)

theorem boundary_ideal_condition (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) :
    ideal_sheaf_condition_3 (SchemeGeometry.boundary_ideal_sheaf T j hj) := by
  have h_loc_14775 : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := hV.smooth
  by_cases h : IsOpen (boundary_component_locus T j hj)
  · rw [boundary_ideal_eq_open_subscheme_ideal T j hj h]
    exact ideal_condition_open_subscheme (T.boundary.get ⟨j, hj⟩)
      ⟨boundary_component_locus T j hj, h⟩ (is_closed_boundary_component_locus T hV j hj)
      (((smooth_condition_iff T.structure_morphism_to_spec (T.boundary.get ⟨j, hj⟩)).1
        (boundary_member_over_field T hV j hj)).1)
  · rw [boundary_ideal_top_of_not_open T j hj h]
    exact ((smooth_condition_iff T.structure_morphism_to_spec (⊤ : T.scheme.IdealSheafData)).1
      (top_ideal_over_smooth_field T.structure_morphism_to_spec)).1

theorem boundary_condition_of_normalized_gap_basis (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) :
    boundary_resolution_condition T.structure_morphism_to_spec (SchemeGeometry.boundary_ideal_sheaf T j hj) T.boundary := by
  refine exists_etale_chart_on_support ?_
  intro x hx
  obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, int_109⟩ :=
    exists_boundary_coordinate_chart_1 T hV j hj x hx
  refine ⟨U, hxU, n, c, a, {b}, ?_, ?_, ?_, int_109⟩
  · intro i hi i' hi' t hti h_le_7388
    exact hinj i i' hi hi' t hti h_le_7388
  · intro i hi hni
    exact hnone i hi hni
  · intro i hi t hti
    exact hsome i hi t hti

theorem identity_boundary_condition (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) :
    ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj) :=
  ideal_morphism_id _ (boundary_ideal_condition T hV j hj)

theorem exists_boundary_power_factor (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) :
    ∃ J : T.scheme.IdealSheafData,
      SchemeGeometry.boundary_ideal_sheaf T j hj ^ T.mult * J = T.ideal := by
  have := hV.is_noetherian_of_ideal_morphism
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := hV.smooth
  have hle : T.ideal ≤ SchemeGeometry.boundary_ideal_sheaf T j hj ^ T.mult :=
    ideal_boundary_of_smooth_center T.structure_morphism_to_spec (SchemeGeometry.boundary_ideal_sheaf T j hj) T.ideal T.boundary
      (boundary_condition_of_normalized_gap_basis T hV j hj) T.mult (boundary_support_subset_order_locus T hV j hj)
  exact ideal_sheaf_condition_3.exists_adjoin_denominator
    ((boundary_ideal_condition T hV j hj).pow T.mult) hle

theorem boundary_support_subset_order_locus_2 :
    ∀ (T : SchemeOverField.{u}) (_ : T.theta_value_entry_nonvanishing) (j : ℕ) (hj : j < T.boundary.length),
      (((SchemeGeometry.boundary_ideal_sheaf T j hj).support : Set ↥T.scheme)) ⊆
        order_at_least_locus T.ideal T.mult :=
  fun T hV j hj => boundary_support_subset_order_locus T hV j hj

theorem boundary_ideal_morphism_id :
    ∀ (T : SchemeOverField.{u}) (_ : T.theta_value_entry_nonvanishing) (j : ℕ) (hj : j < T.boundary.length),
      ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj) :=
  fun T hV j hj => identity_boundary_condition T hV j hj

theorem boundary_subscheme_structure :
    ∀ (T : SchemeOverField.{u}) (_ : T.theta_value_entry_nonvanishing) (j : ℕ) (hj : j < T.boundary.length),
      Smooth ((SchemeGeometry.boundary_ideal_sheaf T j hj).subschemeι ≫ T.structure_morphism_to_spec) :=
  fun T hV j hj => boundary_subscheme_smooth T hV j hj

theorem boundary_ideal_condition_2 :
    ∀ (T : SchemeOverField.{u}) (_ : T.theta_value_entry_nonvanishing) (j : ℕ) (hj : j < T.boundary.length),
      boundary_resolution_condition T.structure_morphism_to_spec (SchemeGeometry.boundary_ideal_sheaf T j hj) T.boundary :=
  fun T hV j hj => boundary_condition_of_normalized_gap_basis T hV j hj

theorem exists_boundary_ideal_1 :
    ∀ (T : SchemeOverField.{u}) (_ : T.theta_value_entry_nonvanishing)
      (_ : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞)) (j : ℕ)
      (hj : j < T.boundary.length),
      ∃ J : T.scheme.IdealSheafData,
        SchemeGeometry.boundary_ideal_sheaf T j hj ^ T.mult * J = T.ideal :=
  fun T hV _ j hj => exists_boundary_power_factor T hV j hj

end SchemeGeometry_7

end
