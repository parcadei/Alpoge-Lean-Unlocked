import Mathlib
import R.IdealSheafPullbackEqComap_M66304
import R.CompAppTopApply_M28711
import R.TransformBoundaryLength_M82921
import R.EtaleCoordinateChart_M97060
import R.IsNoetherianOfAffineSections_M62918
import R.MemOrderAtLeastLocus_M29553
import R.SmoothPullbackDifferentialIdeal_M29073
import R.OrderLocusSubsetSupport_M99909
import R.MatrixMeasureMulLe_M80962
import R.ChartCoordinateConditionIff_M88869
import R.StableUnderBaseChangedEndomorphism_M91027
import R.TransformBoundaryLength_M91976
import R.CubicSplittingHeightTransfer_M17238
import R.ProperCenterCondition_M47130
import R.SchemeTowerOver_M88987
import R.SchemeIdealPrinciple_M07460
import R.EventuallySiegelFamilyEstimate_M47355
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem ideal_data_congr (k : Type u) [Field k] {P : Scheme.{u}}
    {p p' : P ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.LocallyOfFiniteType p']
    {A A' H H' : P.IdealSheafData} {μ : ℕ}
    (hp : p = p') (hA : A = A') (hH : H = H')
    (h : ideal_sheaf_order_condition_1 k p A μ H) :
    ideal_sheaf_order_condition_1 k p' A' μ H' := by
  subst hp
  subst hA
  subst hH
  exact h

private theorem locally_finite_type_of_smooth {X Y : Scheme.{u}} {f : X ⟶ Y}
    (h : AlgebraicGeometry.Smooth f) : AlgebraicGeometry.LocallyOfFiniteType f := by
  have := h
  infer_instance

private theorem ideal_pair_congr (k : Type u) [h_loc_6061 : Field k] {P : Scheme.{u}}
    {p p' : P ⟶ Spec (CommRingCat.of k)}
    (ist_101 : AlgebraicGeometry.LocallyOfFiniteType p)
    (ite_101 : AlgebraicGeometry.LocallyOfFiniteType p')
    {A A' H H' : P.IdealSheafData} {μ : ℕ}
    (hp : p = p') (hA : A = A') (hH : H = H')
    (h : @ideal_sheaf_order_condition_1 k h_loc_6061 P p ist_101 A μ H) :
    @ideal_sheaf_order_condition_1 k h_loc_6061 P p' ite_101 A' μ H' := by
  subst hp
  subst hA
  subst hH
  exact h

private theorem ideal_condition_of_scheme_iso (k : Type u) [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] (e : X ≅ Y)
    [AlgebraicGeometry.LocallyOfFiniteType (e.hom ≫ q)]
    (A : Y.IdealSheafData) (m : ℕ) (H : Y.IdealSheafData)
    (h : ideal_sheaf_order_condition_1 k q A m H) :
    ideal_sheaf_order_condition_1 k (e.hom ≫ q) (A.comap e.hom) m (H.comap e.hom) := by
  have : AlgebraicGeometry.Smooth e.hom := inferInstance
  have hmax : ideal_sheaf_transform k (e.hom ≫ q) (A.comap e.hom) m
      = (ideal_sheaf_transform k q A m).comap e.hom := by
    rw [ideal_transform_eq_iterate, ideal_transform_eq_iterate]
    exact smooth_pullback_differential_ideal k q e.hom (m - 1) A
  rw [locally_top_or_coordinate] at h
  rw [locally_top_or_coordinate]
  intro x
  obtain ⟨U, hU, hxU, h_mem_2233⟩ := h (e.hom.base x)
  refine ⟨(TopologicalSpace.Opens.map e.hom.base).obj U, hU.preimage_of_isIso e.hom, hxU, ?_⟩
  rcases h_mem_2233 with ⟨hdisj, htop⟩ | ⟨n, c, j, h_le_936, parabolic_automorphism_and_mul_inv⟩
  · left
    constructor
    · have hd : Disjoint (⇑e.hom.base ⁻¹' order_at_least_locus A m) (⇑e.hom.base ⁻¹' (U : Set ↥Y)) :=
        hdisj.preimage _
      rw [order_locus_comap_iso]
      exact hd
    · rw [restrict_comap_ideal, htop]
      simp
  · right
    refine ⟨n, EtaleCoordinateChart.eventually_siegel_family_estimate q e c, j, ?_, ?_⟩
    · rw [restrict_comap_ideal, h_le_936, EtaleCoordinateChart.coordinate_stratum_comap_iso]
    · rw [coordinate_condition_iff_le] at parabolic_automorphism_and_mul_inv
      rw [coordinate_condition_iff_le, EtaleCoordinateChart.coordinate_stratum_comap_iso, hmax, restrict_comap_ideal]
      exact Scheme.IdealSheafData.comap_mono _ parabolic_automorphism_and_mul_inv

theorem proper_center_boundary_compatibility (h_loc_6437 : ProperCenterCondition.{u})
    (S : SchemeOverField.{u}) (wed_100 : S.theta_value_entry_nonvanishing)
    (h_loc_11950 : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (H : S.scheme.IdealSheafData)
    (hH : @ideal_sheaf_order_condition_1 S.base _ S.scheme S.structure_morphism_to_spec wed_100.membership_eq
      S.ideal S.mult H)
    (u : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (t : ℕ) (ht : t ≤ u.length)
    [AlgebraicGeometry.LocallyOfFiniteType (u.proj t ≫ S.structure_morphism_to_spec)] :
    ideal_sheaf_order_condition_1 S.base (u.proj t ≫ S.structure_morphism_to_spec) (u.ideal t) S.mult
      (SchemeGeometry_1.iterated_ideal_transform u H t) := by
  have h_finite_134 : ∀ i : ℕ, i ≤ u.length →
      AlgebraicGeometry.LocallyOfFiniteType (u.proj i ≫ S.structure_morphism_to_spec) := by
    intro i hi
    have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (u.boundary_tower_of_maximal.boundary_structure_morphism i) :=
      IdealBoundarySequence.smooth_boundary_morphism scheme_ideal_principle wed_100 u.boundary_tower_of_maximal i
        (by rw [IdealSheafTowerWithProjections.induced_tower_length]; exact hi)
    rw [IdealSheafTowerWithProjections.boundary_morphism_eq_proj_comp] at eval2_smul_of_is_homogeneous
    exact locally_finite_type_of_smooth eval2_smul_of_is_homogeneous
  have key : ∀ i : ℕ, i ≤ u.length →
      ∀ inst : AlgebraicGeometry.LocallyOfFiniteType (u.proj i ≫ S.structure_morphism_to_spec),
        @ideal_sheaf_order_condition_1 S.base _ _ (u.proj i ≫ S.structure_morphism_to_spec) inst
          (u.ideal i) S.mult (SchemeGeometry_1.iterated_ideal_transform u H i) := by
    intro i
    induction i with
    | zero =>
        intro _ inst
        have hiso : AlgebraicGeometry.LocallyOfFiniteType (u.isoZero.hom ≫ S.structure_morphism_to_spec) := by
          rw [← u.proj_zero]
          exact inst
        refine ideal_pair_congr S.base hiso inst ?_ (u.eq_zero_of_pderiv_closed).symm
          (SchemeGeometry_1.iterated_transform_zero_1 u H).symm
          (@ideal_condition_of_scheme_iso S.base _ _ _ S.structure_morphism_to_spec wed_100.smooth
            wed_100.membership_eq u.isoZero hiso S.ideal S.mult H hH)
        rw [u.proj_zero]
    | succ j ih =>
        intro hj inst
        have hjl : j < u.length := hj
        have h_finite_17 : AlgebraicGeometry.LocallyOfFiniteType (u.proj j ≫ S.structure_morphism_to_spec) :=
          h_finite_134 j (le_of_lt hjl)
        have h_finite_49 : AlgebraicGeometry.LocallyOfFiniteType (u.boundary_tower_of_maximal.boundary_structure_morphism j) := by
          rw [IdealSheafTowerWithProjections.boundary_morphism_eq_proj_comp]
          exact h_finite_17
        have h_finite_118 : AlgebraicGeometry.LocallyOfFiniteType
            (u.boundary_tower_of_maximal.boundary_structure_morphism (j + 1)) := by
          rw [IdealSheafTowerWithProjections.boundary_morphism_eq_proj_comp]
          exact inst
        have hlt : j < u.boundary_tower_of_maximal.toBlowupSequence_1.length := by
          rw [IdealSheafTowerWithProjections.induced_tower_length]
          exact hjl
        have hadm := ideal_pair_congr S.base h_finite_17 h_finite_49
          (IdealSheafTowerWithProjections.boundary_morphism_eq_proj_comp u j).symm
          (IdealSheafTowerWithProjections.boundary_tower_ideal_eq u j).symm
          (rfl : SchemeGeometry_1.iterated_ideal_transform u H j = SchemeGeometry_1.iterated_ideal_transform u H j)
          (ih (le_of_lt hjl) h_finite_17)
        have exists_square_parameter_configuration := @ProperCenterCondition.proper_center_at_stage h_loc_6437 S wed_100 h_loc_11950 u.boundary_tower_of_maximal
          j hlt h_finite_49 h_finite_118 (SchemeGeometry_1.iterated_ideal_transform u H j) hadm
        have h_mem_2347 : transform_ideal_sheaf (u.boundary_tower_of_maximal.transition_map j) (u.boundary_tower_of_maximal.center j)
            (SchemeGeometry_1.iterated_ideal_transform u H j) = SchemeGeometry_1.iterated_ideal_transform u H (j + 1) := by
          simp only [IdealSheafTowerWithProjections.boundary_tower_transition_eq, IdealSheafTowerWithProjections.boundary_tower_center_eq,
            SchemeGeometry_1.iterated_transform_succ_1]
          rfl
        exact ideal_pair_congr S.base h_finite_118 inst
          (IdealSheafTowerWithProjections.boundary_morphism_eq_proj_comp u (j + 1))
          (IdealSheafTowerWithProjections.boundary_tower_ideal_eq u (j + 1)) h_mem_2347 exists_square_parameter_configuration
  exact key t ht (h_finite_134 t ht)

private theorem radical_le_of_reduced_subscheme {X : Scheme.{u}} (I : X.IdealSheafData)
    (h_loc_10644 : AlgebraicGeometry.IsReduced I.subscheme) : I.radical ≤ I := by
  have := h_loc_10644
  have exists_det_difference_representation : Scheme.Hom.ker I.subschemeι = I := Scheme.IdealSheafData.ker_subschemeι I
  have hmem : I ≤ Scheme.IdealSheafData.ofIdeals
      (fun U : X.affineOpens =>
        RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.app I.subschemeι U.1))) :=
    le_of_eq exists_det_difference_representation.symm
  have hle := Scheme.IdealSheafData.le_ofIdeals_iff.mp hmem
  have hgoal : I.radical ≤ Scheme.IdealSheafData.ofIdeals
      (fun U : X.affineOpens =>
        RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.app I.subschemeι U.1))) := by
    refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
    intro U
    rw [Scheme.IdealSheafData.radical_ideal]
    intro x hx
    obtain ⟨n, hn⟩ := hx
    have hR := AlgebraicGeometry.IsReduced.component_reduced
      (X := I.subscheme) (I.subschemeι ⁻¹ᵁ U.1)
    refine RingHom.mem_ker.mpr (hR.eq_zero _ ⟨n, ?_⟩)
    rw [← map_pow]
    exact RingHom.mem_ker.mp (hle U hn)
  exact le_trans hgoal (le_of_eq exists_det_difference_representation)

theorem proper_center_of_order_condition (h_loc_6437 : ProperCenterCondition.{u})
    (S : SchemeOverField.{u}) (wed_100 : S.theta_value_entry_nonvanishing)
    (h_loc_11950 : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (H : S.scheme.IdealSheafData)
    (hH : @ideal_sheaf_order_condition_1 S.base _ S.scheme S.structure_morphism_to_spec wed_100.membership_eq
      S.ideal S.mult H)
    (u : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (h0 : ideal_sheaves_over_field (u.proj 0 ≫ S.structure_morphism_to_spec) [SchemeGeometry_1.iterated_ideal_transform u H 0])
    (t : ℕ) (ht : t ≤ u.length) :
    ideal_sheaves_over_field (u.proj t ≫ S.structure_morphism_to_spec)
      (SchemeGeometry_1.iterated_ideal_transform u H t :: (u.boundary t).drop S.boundary.length) := by
  have hsmooth : ∀ i : ℕ, i ≤ u.length →
      AlgebraicGeometry.Smooth (u.proj i ≫ S.structure_morphism_to_spec) := by
    intro i hi
    have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (u.boundary_tower_of_maximal.boundary_structure_morphism i) :=
      IdealBoundarySequence.smooth_boundary_morphism scheme_ideal_principle wed_100 u.boundary_tower_of_maximal i
        (by rw [IdealSheafTowerWithProjections.induced_tower_length]; exact hi)
    rw [IdealSheafTowerWithProjections.boundary_morphism_eq_proj_comp] at eval2_smul_of_is_homogeneous
    exact eval2_smul_of_is_homogeneous
  have hlo_102 : ∀ i : ℕ, i < u.length →
      SchemeGeometry_1.iterated_ideal_transform u H i ≤ u.center i := by
    intro i hi
    have h_loc_23841 : AlgebraicGeometry.Smooth (u.proj i ≫ S.structure_morphism_to_spec) := hsmooth i (le_of_lt hi)
    have h_finite_50 : AlgebraicGeometry.LocallyOfFiniteType (u.proj i ≫ S.structure_morphism_to_spec) :=
      locally_finite_type_of_smooth h_loc_23841
    have hcz : CharZero S.base := wed_100.charZero
    have hadm := proper_center_boundary_compatibility h_loc_6437 S wed_100 h_loc_11950 H hH u i (le_of_lt hi)
    have hcos := hadm.order_locus_subset_support wed_100.one_le_mult
    have hsupp : (((u.center i).support : Set ↥(u.obj i))) ⊆
        (((SchemeGeometry_1.iterated_ideal_transform u H i).support : Set ↥(u.obj i))) :=
      Set.Subset.trans (u.invariant_boundary_lt_eq i hi) hcos
    have h_loc_24556 : (u.center i).support ≤ (SchemeGeometry_1.iterated_ideal_transform u H i).support :=
      SetLike.coe_subset_coe.mp hsupp
    have h1 : SchemeGeometry_1.iterated_ideal_transform u H i ≤
        Scheme.IdealSheafData.vanishingIdeal (u.center i).support :=
      (Scheme.IdealSheafData.gc _ _).mp h_loc_24556
    rw [Scheme.IdealSheafData.vanishingIdeal_support] at h1
    have h_loc_17038 : AlgebraicGeometry.Smooth
        ((u.center i).subschemeι ≫ (u.proj i ≫ S.structure_morphism_to_spec)) := u.smooth_boundary_strata i hi
    have h_loc_10644 : AlgebraicGeometry.IsReduced (u.center i).subscheme :=
      reduced_of_smooth_field ((u.center i).subschemeι ≫ (u.proj i ≫ S.structure_morphism_to_spec))
    exact le_trans h1 (radical_le_of_reduced_subscheme (u.center i) h_loc_10644)
  revert ht
  induction t with
  | zero =>
      intro _
      have hb : (u.boundary 0).drop S.boundary.length = [] := by
        rw [u.boundary_zero]
        simp
      rw [hb]
      exact h0
  | succ j ih =>
      intro hj
      have hjl : j < u.length := hj
      have h_le_535 : j ≤ u.length := le_of_lt hjl
      have h_loc_23441 : AlgebraicGeometry.Smooth (u.proj j ≫ S.structure_morphism_to_spec) := hsmooth j h_le_535
      have hlj : AlgebraicGeometry.LocallyOfFiniteType (u.proj j ≫ S.structure_morphism_to_spec) :=
        locally_finite_type_of_smooth h_loc_23441
      have h_loc_7548 : AlgebraicGeometry.IsNoetherian (u.obj (j + 1)) :=
        IdealBoundarySequence.is_noetherian_extend_by_product scheme_ideal_principle wed_100 u.boundary_tower_of_maximal (j + 1)
          (by rw [IdealSheafTowerWithProjections.induced_tower_length]; exact hj)
      have hnsp : TopologicalSpace.NoetherianSpace ↥(u.obj (j + 1)) := inferInstance
      have h_loc_10057 : ideal_sheaves_over_field (u.proj j ≫ S.structure_morphism_to_spec)
          (SchemeGeometry_1.iterated_ideal_transform u H j :: (u.boundary j).drop S.boundary.length) := ih h_le_535
      have h_loc_20193 : boundary_resolution_condition (u.proj j ≫ S.structure_morphism_to_spec) (u.center j)
          ((u.boundary j).drop S.boundary.length) := by
        have h_loc_12449 := u.boundary_open_subscheme_property j hjl
        rw [← List.take_append_drop S.boundary.length (u.boundary j)] at h_loc_12449
        exact boundary_resolution_condition.boundary_resolution_append_right h_loc_12449
      have hcons : boundary_resolution_condition (u.proj j ≫ S.structure_morphism_to_spec) (u.center j)
          (SchemeGeometry_1.iterated_ideal_transform u H j :: (u.boundary j).drop S.boundary.length) := by
        have h_loc_12147 : AlgebraicGeometry.Smooth (u.boundary_tower_of_maximal.boundary_structure_morphism j) := by
          rw [IdealSheafTowerWithProjections.boundary_morphism_eq_proj_comp]
          exact h_loc_23441
        have hlt : j < u.boundary_tower_of_maximal.toBlowupSequence_1.length := by
          rw [IdealSheafTowerWithProjections.induced_tower_length]
          exact hjl
        have h_loc_352 : ideal_sheaves_over_field (u.boundary_tower_of_maximal.boundary_structure_morphism j)
            (SchemeGeometry_1.iterated_ideal_transform u H j :: (u.boundary j).drop S.boundary.length) := by
          rw [IdealSheafTowerWithProjections.boundary_morphism_eq_proj_comp]
          exact h_loc_10057
        have h_loc_8717 : boundary_resolution_condition (u.boundary_tower_of_maximal.boundary_structure_morphism j) (u.boundary_tower_of_maximal.center j)
            ((u.boundary j).drop S.boundary.length) := by
          rw [IdealSheafTowerWithProjections.boundary_morphism_eq_proj_comp, IdealSheafTowerWithProjections.boundary_tower_center_eq]
          exact h_loc_20193
        have h_le_2356 : SchemeGeometry_1.iterated_ideal_transform u H j ≤ u.boundary_tower_of_maximal.center j := by
          rw [IdealSheafTowerWithProjections.boundary_tower_center_eq]
          exact hlo_102 j hjl
        have hres := @ProperCenterCondition.stage_ideal_boundary_condition h_loc_6437 S u.boundary_tower_of_maximal j hlt h_loc_12147
          (SchemeGeometry_1.iterated_ideal_transform u H j) ((u.boundary j).drop S.boundary.length)
          h_loc_352 h_loc_8717 h_le_2356
        rw [IdealSheafTowerWithProjections.boundary_morphism_eq_proj_comp, IdealSheafTowerWithProjections.boundary_tower_center_eq] at hres
        exact hres
      have noe_100 : (u.boundary (j + 1)).drop S.boundary.length =
          ((u.boundary j).drop S.boundary.length).map
              (transform_ideal_sheaf (u.map j) (u.center j)) ++
            [pullback_ideal_sheaf (u.map j) (u.center j)] :=
        u.boundary_eq_transform_append_exceptional hjl S.boundary.length
          (by rw [u.transform_boundary_length j h_le_535]; omega)
      rw [noe_100, SchemeGeometry_1.iterated_transform_succ_1, u.proj_succ j, Category.assoc]
      exact boundary_transform_over_field (u.proj j ≫ S.structure_morphism_to_spec) (u.map j)
        (u.center j) (SchemeGeometry_1.iterated_ideal_transform u H j)
        ((u.boundary j).drop S.boundary.length) (u.boundary_lt_eq j hjl) h_loc_10057 hcons

end SchemeGeometry_7

end
