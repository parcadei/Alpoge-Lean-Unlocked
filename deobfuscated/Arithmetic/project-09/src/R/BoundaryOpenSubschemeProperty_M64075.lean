import Mathlib
import R.BlowupChartCoordinateApply_M68617
import R.RestrictCoordinateIdeal_M86799
import R.SupportSubschemeOpenIdeal_M38065
import R.EtaleCoordinateChart_M97060
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsIndependentLinearProjections_M37445
import R.BoundaryOrderEqOne_M83030
import R.FiniteBoundaryStrata_M11374
import R.BoundaryIntersectionBounds_M42939
import R.IntegralLieBracketBasis_M20838
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeSections

theorem closed_union_boundary_components (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ exists_independent_linear_projections T.boundary J) :
    IsClosed (⋃₀ 𝒞) := by
  classical
  have hfin : 𝒞.Finite := Set.Finite.subset (finite_boundary_strata T hT J) h𝒞
  rw [Set.sUnion_eq_biUnion]
  exact hfin.isClosed_biUnion
    (fun C hC => indexed_component_closed T.boundary J C (h𝒞 hC))

theorem boundary_component_preimage_closed (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ exists_independent_linear_projections T.boundary J)
    (pri_108 : IsOpen (⇑(indexed_ideal_product T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    IsClosed ((product_subscheme_open T.boundary J 𝒞 pri_108 : Set ↥(indexed_ideal_product T.boundary J).subscheme)) := by
  have hK : IsClosed (⋃₀ 𝒞) := closed_union_boundary_components T hT J 𝒞 h𝒞
  have h1 : IsOpen ((⇑(indexed_ideal_product T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)ᶜ) := by
    rw [← Set.preimage_compl]
    exact ((indexed_ideal_product T.boundary J).subschemeι ⁻¹ᵁ ⟨(⋃₀ 𝒞)ᶜ, hK.isOpen_compl⟩).isOpen
  exact isOpen_compl_iff.mp h1

theorem boundary_open_ideal_eq_subscheme_ideal (T : SchemeOverField.{u})
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (pri_108 : IsOpen (⇑(indexed_ideal_product T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    boundary_open_ideal T.boundary J 𝒞 pri_108
      = ideal_sheaf_of_subscheme_open (indexed_ideal_product T.boundary J) (product_subscheme_open T.boundary J 𝒞 pri_108) := by
  rw [ideal_eq_ker_open_comp, subscheme_open_ideal_eq_ker]

theorem smooth_boundary_strata : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (J : Finset (Fin T.boundary.length)),
      ∀ 𝒞 ⊆ exists_independent_linear_projections T.boundary J,
        ∀ (pri_108 : IsOpen (⇑(indexed_ideal_product T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
          AlgebraicGeometry.Smooth
            ((boundary_open_ideal T.boundary J 𝒞 pri_108).subschemeι ≫ T.structure_morphism_to_spec) := by
  intro T hT J 𝒞 h𝒞 pri_108
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth ((indexed_ideal_product T.boundary J).subschemeι ≫ T.structure_morphism_to_spec) :=
    IdealSheafPullback_1.smooth_boundary_intersection T hT J
  rw [boundary_open_ideal_eq_subscheme_ideal T J 𝒞 pri_108]
  exact smooth_open_subscheme (indexed_ideal_product T.boundary J)
    (product_subscheme_open T.boundary J 𝒞 pri_108)
    (boundary_component_preimage_closed T hT J 𝒞 h𝒞 pri_108) T.structure_morphism_to_spec

theorem boundary_open_subscheme_property : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (J : Finset (Fin T.boundary.length)),
      ∀ 𝒞 ⊆ exists_independent_linear_projections T.boundary J,
        ∀ (pri_108 : IsOpen (⇑(indexed_ideal_product T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
          boundary_resolution_condition T.structure_morphism_to_spec (boundary_open_ideal T.boundary J 𝒞 pri_108) T.boundary := by
  classical
  intro T hT J 𝒞 h𝒞 pri_108
  refine exists_etale_chart_on_support ?_
  intro x hx
  have h_loc_2532 : IsClosed
      ((product_subscheme_open T.boundary J 𝒞 pri_108 : Set ↥(indexed_ideal_product T.boundary J).subscheme)) :=
    boundary_component_preimage_closed T hT J 𝒞 h𝒞 pri_108
  have hce : boundary_open_ideal T.boundary J 𝒞 pri_108
      = ideal_sheaf_of_subscheme_open (indexed_ideal_product T.boundary J) (product_subscheme_open T.boundary J 𝒞 pri_108) :=
    boundary_open_ideal_eq_subscheme_ideal T J 𝒞 pri_108
  have h_mem_751 : x ∈ ⇑(indexed_ideal_product T.boundary J).subschemeι.base ''
      ((product_subscheme_open T.boundary J 𝒞 pri_108 : Set ↥(indexed_ideal_product T.boundary J).subscheme)) := by
    rw [← support_subscheme_open_ideal (indexed_ideal_product T.boundary J)
      (product_subscheme_open T.boundary J 𝒞 pri_108) h_loc_2532, ← hce]
    exact hx
  obtain ⟨U₁, h_arg_3544, hU₁⟩ := exists_open_preimage_le (indexed_ideal_product T.boundary J)
    (product_subscheme_open T.boundary J 𝒞 pri_108) x h_mem_751
  obtain ⟨U₀, h_arg_9068, m, c₀, a, harnack_imaginary_part, polynomial_differentiation, analytic_germ_condition_holds⟩ :=
    (((boundary_condition_iff T.structure_morphism_to_spec T.boundary).mp hT.scheme_compatibility).2 x).exists_siegel_combination_matrix
  have hxV : x ∈ U₀ ⊓ U₁ := ⟨h_arg_9068, h_arg_3544⟩
  have h_mem_1123 : x ∈ ((indexed_ideal_product T.boundary J).support : Set ↥T.scheme) := by
    have hxs : x ∈ ⋃₀ 𝒞 := by
      rw [← boundary_open_support T hT J 𝒞 h𝒞 pri_108]
      exact hx
    obtain ⟨C, hC, hxC⟩ := hxs
    exact (h𝒞 hC).2.1 hxC
  have hbs : restrict_ideal_sheaf (indexed_ideal_product T.boundary J) (U₀ ⊓ U₁)
      = ⨆ j ∈ J, restrict_ideal_sheaf (T.boundary.get j) (U₀ ⊓ U₁) :=
    IdealSheafPullback_1.restrict_ideal_finset_sup (U₀ ⊓ U₁) (fun j => T.boundary.get j) J
  have h4 : restrict_ideal_sheaf (boundary_open_ideal T.boundary J 𝒞 pri_108) (U₀ ⊓ U₁)
      = restrict_ideal_sheaf (indexed_ideal_product T.boundary J) (U₀ ⊓ U₁) := by
    rw [hce]
    exact restrict_subscheme_open_eq (indexed_ideal_product T.boundary J)
      (product_subscheme_open T.boundary J 𝒞 pri_108) h_loc_2532 (U₀ ⊓ U₁)
      (le_trans (Scheme.Hom.preimage_mono _ inf_le_right) hU₁)
  have h_exists_111 : ∀ j ∈ J, ∃ t : Fin m, a (j : ℕ) = some t := by
    intro j hj
    by_cases hn : a (j : ℕ) = none
    · exfalso
      have htop : restrict_ideal_sheaf (T.boundary.get j) (U₀ ⊓ U₁) = ⊤ :=
        restrict_eq_top_of_le (T.boundary.get j) inf_le_left
          (polynomial_differentiation (j : ℕ) j.isLt hn)
      have hle : restrict_ideal_sheaf (T.boundary.get j) (U₀ ⊓ U₁)
          ≤ ⨆ i ∈ J, restrict_ideal_sheaf (T.boundary.get i) (U₀ ⊓ U₁) :=
        le_iSup₂ (f := fun (i : Fin T.boundary.length) (_ : i ∈ J) =>
          restrict_ideal_sheaf (T.boundary.get i) (U₀ ⊓ U₁)) j hj
      rw [htop] at hle
      have h_mem_1482 : restrict_ideal_sheaf (indexed_ideal_product T.boundary J) (U₀ ⊓ U₁) = ⊤ :=
        hbs.trans (top_le_iff.mp hle)
      exact Scheme.IdealSheafData.not_mem_support_of_comap_top (indexed_ideal_product T.boundary J)
        h_mem_1482 hxV h_mem_1123
    · exact Option.ne_none_iff_exists'.mp hn
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin m), ∀ t : Fin m, t ∈ S ↔ ∃ j ∈ J, a (j : ℕ) = some t :=
    ⟨Finset.univ.filter (fun t => ∃ j ∈ J, a (j : ℕ) = some t), by intro t; simp⟩
  have key : ∀ j ∈ J, ∃ t : Fin m, t ∈ S ∧
      restrict_ideal_sheaf (T.boundary.get j) (U₀ ⊓ U₁)
        = (c₀.exists_algebraically_closed_lift (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).coordinate_stratum_ideal_1 {t} := by
    intro j hj
    obtain ⟨t, hat⟩ := h_exists_111 j hj
    exact ⟨t, (hS t).mpr ⟨j, hj, hat⟩,
      restrict_coordinate_ideal inf_le_left c₀ (T.boundary.get j) {t}
        (analytic_germ_condition_holds (j : ℕ) j.isLt t hat)⟩
  have grading_compatibility_of_conjugation : ∀ t ∈ S, ∃ j ∈ J,
      (c₀.exists_algebraically_closed_lift (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).coordinate_stratum_ideal_1 {t}
        = restrict_ideal_sheaf (T.boundary.get j) (U₀ ⊓ U₁) := by
    intro t ht
    obtain ⟨j, hj, hat⟩ := (hS t).mp ht
    exact ⟨j, hj, (restrict_coordinate_ideal inf_le_left c₀ (T.boundary.get j) {t}
      (analytic_germ_condition_holds (j : ℕ) j.isLt t hat)).symm⟩
  refine ⟨U₀ ⊓ U₁, hxV, m, c₀.exists_algebraically_closed_lift (inf_le_left : U₀ ⊓ U₁ ≤ U₀), a, S, harnack_imaginary_part, ?_, ?_, ?_⟩
  · intro i hi combine_arithmetic_bounds
    exact restrict_eq_top_of_le _ inf_le_left (polynomial_differentiation i hi combine_arithmetic_bounds)
  · intro i hi t exists_strip_exp_power
    exact restrict_coordinate_ideal inf_le_left c₀ _ {t} (analytic_germ_condition_holds i hi t exists_strip_exp_power)
  · rw [h4, hbs, IdealSheafPullback_1.coordinate_stratum_eq_sup_singletons T.structure_morphism_to_spec (U₀ ⊓ U₁) m
      (c₀.exists_algebraically_closed_lift (inf_le_left : U₀ ⊓ U₁ ≤ U₀)) S]
    refine le_antisymm (iSup₂_le ?_) (iSup₂_le ?_)
    · intro j hj
      obtain ⟨t, htS, heq⟩ := key j hj
      rw [heq]
      exact le_iSup₂ (f := fun (t : Fin m) (_ : t ∈ S) =>
        (c₀.exists_algebraically_closed_lift (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).coordinate_stratum_ideal_1 {t}) t htS
    · intro t ht
      obtain ⟨j, hj, heq⟩ := grading_compatibility_of_conjugation t ht
      rw [heq]
      exact le_iSup₂ (f := fun (j : Fin T.boundary.length) (_ : j ∈ J) =>
        restrict_ideal_sheaf (T.boundary.get j) (U₀ ⊓ U₁)) j hj

end SchemeSections

end SchemeGeometry_7

end
