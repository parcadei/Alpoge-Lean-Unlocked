import Mathlib
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.SupportComapIso_M53566
import R.BoundaryOpennessCriterion_M48496
import R.ContDiffClmApplyOfContDiff_M10244
import R.BoundaryIdealsEq_M76172
import R.CubicSplittingHeightTransfer_M17238
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeGeometry

private theorem le_ker_comp_subscheme {X : Scheme.{u}} (D : X.IdealSheafData) {W : Scheme.{u}}
    (g : W ⟶ D.subscheme) : D ≤ AlgebraicGeometry.Scheme.Hom.ker (g ≫ D.subschemeι) :=
  (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι D).ge.trans
    (AlgebraicGeometry.Scheme.Hom.le_ker_comp g _)

abbrev boundary_component_locus_2 (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    Set ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
  {x | connectedComponent x ⊆
    ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' SchemeGeometry_7.order_at_least_locus T.ideal T.mult}

abbrev boundary_component_open_1 (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen (boundary_component_locus_2 T j hj)) :
    (T.boundary.get ⟨j, hj⟩).subscheme.Opens :=
  ⟨boundary_component_locus_2 T j hj, h⟩

theorem one_le_multiplicity (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) : 1 ≤ T.mult :=
  hV.one_le_mult

theorem initial_boundary_comap (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) (s : T.UltrafilterSpecialization) :
    ideal_sheaf_over_field_condition (s.boundary_structure_morphism 0) ((T.boundary.get ⟨j, hj⟩).comap s.isoZero.hom) := by
  have hmem : T.boundary.get ⟨j, hj⟩ ∈ T.boundary := by
    simp only [List.get_eq_getElem]
    exact List.getElem_mem hj
  have hD : ideal_sheaf_over_field_condition T.structure_morphism_to_spec (T.boundary.get ⟨j, hj⟩) :=
    ((boundary_condition_iff T.structure_morphism_to_spec T.boundary).1 hV.scheme_compatibility).1 _ hmem
  rw [IdealBoundarySequence.boundary_structure_map_zero]
  exact SchemeResolution.ideal_over_field_iso T.structure_morphism_to_spec s.toBlowupSequence_1.isoZero _ hD

theorem boundary_ideal_of_is_open (T : SchemeOverField.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (h : IsOpen (boundary_component_locus_2 T j hj)) :
    boundary_ideal_sheaf T j hj =
      AlgebraicGeometry.Scheme.Hom.ker
        ((boundary_component_open_1 T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) :=
  boundary_ideal_of_order_preimage T j hj h

theorem boundary_ideal_of_not_is_open (T : SchemeOverField.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (h : ¬ IsOpen (boundary_component_locus_2 T j hj)) :
    boundary_ideal_sheaf T j hj = ⊤ :=
  boundary_ideal_eq_of_locus T j hj h

theorem support_subset_boundary (T : SchemeOverField.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    ((boundary_ideal_sheaf T j hj).support : Set ↥T.scheme) ⊆
      ((T.boundary.get ⟨j, hj⟩).support : Set ↥T.scheme) := by
  by_cases h : IsOpen (boundary_component_locus_2 T j hj)
  · rw [boundary_ideal_of_is_open T j hj h]
    exact SetLike.coe_subset_coe.mpr
      (AlgebraicGeometry.Scheme.IdealSheafData.support_antitone
        (le_ker_comp_subscheme (T.boundary.get ⟨j, hj⟩) (boundary_component_open_1 T j hj h).ι))
  · rw [boundary_ideal_of_not_is_open T j hj h,
      AlgebraicGeometry.Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot]
    exact Set.empty_subset _

def boundary_entry_condition (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length) : Prop :=
  ∀ h : IsOpen (boundary_component_locus_2 T j hj),
    ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
        ((AlgebraicGeometry.Scheme.Hom.ker
            ((boundary_component_open_1 T j hj h).ι ≫
              (T.boundary.get ⟨j, hj⟩).subschemeι)).support : Set ↥T.scheme) =
      boundary_component_locus_2 T j hj

theorem boundary_support_preimage (T : SchemeOverField.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (hc : boundary_entry_condition T j hj) :
    IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((boundary_ideal_sheaf T j hj).support : Set ↥T.scheme)) := by
  by_cases h : IsOpen (boundary_component_locus_2 T j hj)
  · rw [boundary_ideal_of_is_open T j hj h, hc h]
    exact h
  · rw [boundary_ideal_of_not_is_open T j hj h,
      AlgebraicGeometry.Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot,
      Set.preimage_empty]
    exact isOpen_empty

end SchemeGeometry

end SchemeGeometry_7

end
