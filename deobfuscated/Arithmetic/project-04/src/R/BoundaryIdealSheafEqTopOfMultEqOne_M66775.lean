import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.SupportSubschemeOpenIdeal_M38065
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.MapComapClosedImmersion_M18840
import R.StableUnderBaseChangedEndomorphism_M91027
import R.IdentityBoundaryCondition_M00602
import R.ContDiffClmApplyOfContDiff_M10244
import R.BoundarySubschemeNoetherian_M18104
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeGeometry

theorem boundary_ideal_sheaf_eq_top_of_mult_eq_one
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (j : ℕ) (hj : j < T.boundary.length)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (hm : T.mult = 1)
    (hei_109 : (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j))).theta_value_entry_nonvanishing)
    (h_loc_12400 : T.ideal = ideal_sheaf_image_1 (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤ := by
  by_cases h : IsOpen (boundary_component_locus T j hj)
  · have hnz : is_admissible_center J := hei_109.sheaf_membership_identity
    have hcomap : T.ideal.comap (T.boundary.get ⟨j, hj⟩).subschemeι = J := by
      rw [h_loc_12400]
      exact map_comap_closed_immersion _ J
    have hsub : ∀ y : ↥(T.boundary.get ⟨j, hj⟩).subscheme,
        (T.boundary.get ⟨j, hj⟩).subschemeι y ∈ (T.ideal.support : Set ↥T.scheme) →
        y ∈ (J.support : Set ↥(T.boundary.get ⟨j, hj⟩).subscheme) := by
      intro y hy
      have h1 := (one_le_ideal_order_iff_mem_support T.ideal
        ((T.boundary.get ⟨j, hj⟩).subschemeι y)).mpr hy
      have h2 := order_le_comap_order (T.boundary.get ⟨j, hj⟩).subschemeι T.ideal y
      rw [hcomap] at h2
      exact (one_le_ideal_order_iff_mem_support J y).mp (le_trans h1 h2)
    have hempty : boundary_component_locus T j hj = ∅ := by
      ext x
      refine ⟨fun hx => ?_, fun hx => ((Set.mem_empty_iff_false x).mp hx).elim⟩
      exfalso
      obtain ⟨C, h_arg_2352, hxC, h_le_3171⟩ :=
        exists_preirreducible ({x} : Set ↥(T.boundary.get ⟨j, hj⟩).subscheme)
          isIrreducible_singleton.2
      have h_mem_794 : x ∈ C := hxC rfl
      have hC : C ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
        ⟨⟨⟨x, h_mem_794⟩, h_arg_2352⟩, fun u hu h_loc_20016 => le_of_eq (h_le_3171 u hu.2 h_loc_20016)⟩
      refine hnz C hC ?_
      intro y h_loc_14410
      have hyc : y ∈ connectedComponent x :=
        h_arg_2352.isPreconnected.subset_connectedComponent h_mem_794 h_loc_14410
      have h1 := hx hyc
      rw [hm] at h1
      have h_loc_21736 : (T.boundary.get ⟨j, hj⟩).subschemeι y ∈ order_at_least_locus T.ideal 1 := h1
      exact hsub y ((order_one_locus_iff_support T.ideal _).mp h_loc_21736)
    rw [boundary_ideal_eq_open_subscheme_ideal T j hj h,
      AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty,
      support_subscheme_open_ideal (T.boundary.get ⟨j, hj⟩) ⟨boundary_component_locus T j hj, h⟩
        (is_closed_boundary_component_locus T hV j hj), Set.image_eq_empty]
    exact hempty
  · exact boundary_ideal_top_of_not_open T j hj h

end SchemeGeometry

end SchemeGeometry_7

end
