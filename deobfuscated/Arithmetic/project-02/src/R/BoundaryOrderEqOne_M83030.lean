import Mathlib
import R.CoordinateHyperplaneIdeal_M00076
import R.BlowupChartCoordinateApply_M68617
import R.RestrictCoordinateIdeal_M86799
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.OrderCoordinateStratumLeOne_M00989
import R.NotMemSupportOfRestrictTop_M90830
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsIndependentLinearProjections_M37445
import R.BoundaryIntersectionBounds_M42939
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u v

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace IdealSheafPullback_1

theorem comap_finset_sup_2 {X Y : Scheme.{u}} {ι : Type v} (f : X ⟶ Y)
    (I : ι → Y.IdealSheafData) (S : Finset ι) :
    (⨆ j ∈ S, I j).comap f = ⨆ j ∈ S, (I j).comap f := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.iSup_insert, Finset.iSup_insert, Scheme.IdealSheafData.comap_sup, ih]

theorem restrict_ideal_finset_sup {X : Scheme.{u}} {ι : Type v} (U : X.Opens)
    (I : ι → X.IdealSheafData) (S : Finset ι) :
    restrict_ideal_sheaf (⨆ j ∈ S, I j) U = ⨆ j ∈ S, restrict_ideal_sheaf (I j) U :=
  comap_finset_sup_2 U.ι I S

private theorem of_ideal_top_sup {X : Scheme.{u}} [IsAffine X] (I J : Ideal Γ(X, ⊤)) :
    Scheme.IdealSheafData.ofIdealTop (I ⊔ J) =
      Scheme.IdealSheafData.ofIdealTop I ⊔ Scheme.IdealSheafData.ofIdealTop J := by
  ext U : 2
  simp [Scheme.IdealSheafData.ofIdealTop, Ideal.map_sup]

theorem coordinate_ideal_insert (k : Type u) [Field k] (m : ℕ) (j : Fin m)
    (S : Finset (Fin m)) :
    coordinate_ideal_sheaf k m (insert j S) =
      coordinate_ideal_sheaf k m {j} ⊔ coordinate_ideal_sheaf k m S := by
  classical
  rw [affine_coordinate_span, affine_coordinate_span, affine_coordinate_span,
    Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, Finset.coe_singleton,
    Set.image_singleton, of_ideal_top_sup]

theorem coordinate_ideal_eq_sup (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    coordinate_ideal_sheaf k m S = ⨆ j ∈ S, coordinate_ideal_sheaf k m {j} := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp [coordinate_ideal_sheaf_empty]
  · intro a s _ ih
    rw [coordinate_ideal_insert, ih, Finset.iSup_insert]

theorem coordinate_stratum_eq_sup_singletons {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (m : ℕ) (c : EtaleCoordinateChart p U m)
    (S : Finset (Fin m)) :
    c.coordinate_stratum_ideal_1 S = ⨆ j ∈ S, c.coordinate_stratum_ideal_1 {j} := by
  rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, coordinate_ideal_eq_sup, comap_finset_sup_2]
  exact iSup_congr fun j => iSup_congr fun _ => (c.coordinate_ideal_eq_comap {j}).symm

theorem boundary_order_eq_one : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ D ∈ T.boundary, ∀ x : ↥T.scheme, x ∈ D.support → ideal_order_at D x = 1 := by
  intro T hT D hD x hx
  have : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := hT.smooth
  obtain ⟨_, hpos⟩ := (boundary_condition_iff T.structure_morphism_to_spec T.boundary).1 hT.scheme_compatibility
  obtain ⟨U, hxU, m, c, a, _, hnone, hsome⟩ := (hpos x).exists_siegel_combination_matrix
  obtain ⟨i, hi, h_loc_20039⟩ := List.mem_iff_getElem.1 hD
  cases hai : a i with
  | none =>
      refine absurd hx (not_mem_support_of_restrict_top D U ?_ x hxU)
      rw [← h_loc_20039]
      exact hnone i hi hai
  | some t =>
      obtain ⟨V, m', hxV, hVU', hV, -⟩ := exists_affine_etale_chart_1 T.structure_morphism_to_spec x U hxU
      have h_loc_16229 : restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {t} := by
        rw [← h_loc_20039]
        exact hsome i hi t hai
      have h_loc_3782 : restrict_ideal_sheaf D V = (c.exists_algebraically_closed_lift hVU').coordinate_stratum_ideal_1 {t} :=
        restrict_coordinate_ideal hVU' c D {t} h_loc_16229
      exact coordinate_order_eq_one T.structure_morphism_to_spec hV
        (c.exists_algebraically_closed_lift hVU') t D h_loc_3782 x hxV hx

theorem smooth_boundary_intersection : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ J : Finset (Fin T.boundary.length),
      AlgebraicGeometry.Smooth ((indexed_ideal_product T.boundary J).subschemeι ≫ T.structure_morphism_to_spec) := by
  classical
  intro T hT J
  refine smooth_of_local_coordinate_strata (p := T.structure_morphism_to_spec) (indexed_ideal_product T.boundary J) ?_
  intro x hx
  obtain ⟨_, hpos⟩ := (boundary_condition_iff T.structure_morphism_to_spec T.boundary).1 hT.scheme_compatibility
  obtain ⟨U, hxU, m, c, a, _, hnone, hsome⟩ := (hpos x).exists_siegel_combination_matrix
  have hle : ∀ j ∈ J, T.boundary.get j ≤ indexed_ideal_product T.boundary J := by
    intro j hj
    rw [indexed_ideal_product_eq_sup]
    exact le_iSup₂ (f := fun j (_ : j ∈ J) => T.boundary.get j) j hj
  have hxj : ∀ j ∈ J, x ∈ (T.boundary.get j).support := by
    intro j hj
    rw [mem_support_iff_stalk_ne_top]
    intro hcon
    have h2 := ideal_sheaf_stalk_mono (hle j hj) x
    rw [hcon] at h2
    exact (mem_support_iff_stalk_ne_top _ _).1 hx (top_le_iff.1 h2)
  have h_exists_16 : ∀ j ∈ J, ∃ t : Fin m, a (j : ℕ) = some t := by
    intro j hj
    cases haj : a (j : ℕ) with
    | none =>
        refine absurd (hxj j hj)
          (not_mem_support_of_restrict_top _ U ?_ x hxU)
        rw [List.get_eq_getElem]
        exact hnone (j : ℕ) j.isLt haj
    | some t => exact ⟨t, rfl⟩
  refine ⟨U, hxU, m, c, J.biUnion (fun j => (a (j : ℕ)).toFinset), ?_⟩
  have h1 : restrict_ideal_sheaf (indexed_ideal_product T.boundary J) U
      = ⨆ j ∈ J, restrict_ideal_sheaf (T.boundary.get j) U := by
    rw [indexed_ideal_product_eq_sup]
    exact restrict_ideal_finset_sup U (fun j => T.boundary.get j) J
  have h2 : c.coordinate_stratum_ideal_1 (J.biUnion (fun j => (a (j : ℕ)).toFinset))
      = ⨆ t ∈ J.biUnion (fun j => (a (j : ℕ)).toFinset), c.coordinate_stratum_ideal_1 {t} :=
    coordinate_stratum_eq_sup_singletons T.structure_morphism_to_spec U m c _
  rw [h1, h2]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j => iSup_le fun hj => ?_
    obtain ⟨t, ht⟩ := h_exists_16 j hj
    have hres : restrict_ideal_sheaf (T.boundary.get j) U = c.coordinate_stratum_ideal_1 {t} := by
      rw [List.get_eq_getElem]
      exact hsome (j : ℕ) j.isLt t ht
    have htS : t ∈ J.biUnion (fun j => (a (j : ℕ)).toFinset) :=
      Finset.mem_biUnion.2 ⟨j, hj, by simp [ht]⟩
    rw [hres]
    exact le_iSup₂
      (f := fun t (_ : t ∈ J.biUnion (fun j => (a (j : ℕ)).toFinset)) =>
        c.coordinate_stratum_ideal_1 ({t} : Finset (Fin m))) t htS
  · refine iSup_le fun t => iSup_le fun htS => ?_
    obtain ⟨j, hj, integral_polynomial_relation_holds⟩ := Finset.mem_biUnion.1 htS
    have ht : a (j : ℕ) = some t := Option.mem_def.1 (Option.mem_toFinset.1 integral_polynomial_relation_holds)
    have hres : restrict_ideal_sheaf (T.boundary.get j) U = c.coordinate_stratum_ideal_1 {t} := by
      rw [List.get_eq_getElem]
      exact hsome (j : ℕ) j.isLt t ht
    rw [← hres]
    exact le_iSup₂ (f := fun j (_ : j ∈ J) => restrict_ideal_sheaf (T.boundary.get j) U) j hj

end IdealSheafPullback_1

end SchemeGeometry_7

end
