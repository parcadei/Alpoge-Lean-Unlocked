import Mathlib
import R.LiftUnique_M92452
import R.CompBaseApply_M09175
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.QuasiCompactIdealInclusion_M43716
import R.EtaleCoordinateChart_M97060
import R.RightInjectionRangeEqualsLeftComplemen_M83389
import R.MemSupportComapOfMemSupport_M17658
import R.OrderLocusSubsetSupport_M99909
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.GapBasisMembership_M80040
import R.CubicSplittingHeightTransfer_M17238
import R.TerminalBoundaryBound_M96559
import R.GapIdealCenterAdmissibility_M35643
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7.SchemeFibers

private theorem map_iinf_ideal {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : Function.Bijective φ) {ι : Type*} (K : ι → Ideal A) :
    Ideal.map φ (⨅ i, K i) = ⨅ i, Ideal.map φ (K i) :=
  (Ideal.relIsoOfBijective φ hφ).symm.map_iInf K

private theorem app_image_ideal {A B : Scheme.{u}} (g : A ⟶ B) [IsOpenImmersion g]
    (S : A.Opens) (e : S ≤ g ⁻¹ᵁ (g ''ᵁ S)) :
    Function.Bijective (CommRingCat.Hom.hom (Scheme.Hom.appLE g (g ''ᵁ S) S e)) := by
  have : IsIso (Scheme.Hom.appLE g (g ''ᵁ S) S e) := by
    rw [← Scheme.Hom.appIso_hom' g S]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

private theorem ideal_fin_iinf {X : Scheme.{u}} {ι : Type v} [Finite ι]
    (I : ι → X.IdealSheafData) (U : X.affineOpens) :
    (⨅ i, I i).ideal U = ⨅ i, (I i).ideal U := by
  simp only [AlgebraicGeometry.Scheme.IdealSheafData.ideal_iInf, iInf_apply]

theorem comap_finite_infimum {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {ι : Type v} [Finite ι] (J : ι → Y.IdealSheafData) :
    (⨅ i, J i).comap f = ⨅ i, (J i).comap f := by
  refine Scheme.IdealSheafData.ext ?_
  funext V
  have hU : IsAffineOpen (f ''ᵁ (V : X.Opens)) := V.2.image_of_isOpenImmersion f
  have e : (V : X.Opens) ≤ f ⁻¹ᵁ (f ''ᵁ (V : X.Opens)) :=
    (f.preimage_image_eq (V : X.Opens)).ge
  have hbij : Function.Bijective
      (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom :=
    app_image_ideal f (V : X.Opens) e
  have key : ∀ I : Y.IdealSheafData, (I.comap f).ideal V =
      (I.ideal ⟨f ''ᵁ (V : X.Opens), hU⟩).map
        (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom := fun I =>
    Scheme.IdealSheafData.comap_ideal_affine I f ⟨f ''ᵁ (V : X.Opens), hU⟩ V e
  have h1 : (⨅ i, J i).ideal ⟨f ''ᵁ (V : X.Opens), hU⟩
      = ⨅ i, (J i).ideal ⟨f ''ᵁ (V : X.Opens), hU⟩ :=
    ideal_fin_iinf J ⟨f ''ᵁ (V : X.Opens), hU⟩
  have h2 : (⨅ i, (J i).comap f).ideal V = ⨅ i, ((J i).comap f).ideal V :=
    ideal_fin_iinf (fun i => (J i).comap f) V
  rw [h2, key (⨅ i, J i), h1, map_iinf_ideal _ hbij]
  exact iInf_congr fun i => (key (J i)).symm

theorem kernel_subscheme_comp_comap {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] [QuasiCompact f]
    (I : X.IdealSheafData) :
    ((I.subschemeι ≫ f).ker).comap f = I := by
  exact SchemeGeometry_7.comap_kernel_open_immersion I f

theorem kernel_comap_eq_top {X X' Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (g : X' ⟶ Y) [QuasiCompact g]
    (hdisj : ∀ (x : ↥X) (x' : ↥X'), f.base x ≠ g.base x') (J : X'.IdealSheafData) :
    ((J.subschemeι ≫ g).ker).comap f = ⊤ := by
  refine SchemeGeometry_7.comap_eq_top_of_avoids_support_1 f ((J.subschemeι ≫ g).ker) ?_
  intro x hx
  have hx' : f.base x ∈ (((J.subschemeι ≫ g).ker).support : Set ↥Y) := hx
  rw [Scheme.Hom.support_ker] at hx'
  have hopen : IsOpen (Set.range ⇑f.base) := f.isOpenEmbedding.isOpen_range
  obtain ⟨y, hy1, hy2⟩ :=
    mem_closure_iff.mp hx' (Set.range ⇑f.base) hopen (Set.mem_range_self x)
  obtain ⟨x₀, hx₀⟩ := hy1
  obtain ⟨w, hw⟩ := hy2
  have hwe : g.base (J.subschemeι.base w) = y := by
    rw [← hw]
    simp
  exact hdisj x₀ (J.subschemeι.base w) (hx₀.trans hwe.symm)

variable (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)

instance transform_projection_closed_immersion (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) :
    IsClosedImmersion (SchemeGeometry_4.transform_projection T wed_100 i) :=
  SchemeGeometry_7.is_closed_immersion_sigma_inclusion
    (fun j : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx => SchemeGeometry_4.local_ideal_scheme T wed_100 j) i

theorem closed_immersion_transform_projection (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) :
    IsClosedImmersion (SchemeGeometry_4.transform_projection T wed_100 i) :=
  transform_projection_closed_immersion T wed_100 i

theorem transform_projection_quasi_compact (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) :
    QuasiCompact (SchemeGeometry_4.transform_projection T wed_100 i) :=
  SchemeGeometry_7.quasi_compact_sigma_inclusion_1
    (fun j : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx => SchemeGeometry_4.local_ideal_scheme T wed_100 j) i

instance quasi_compact_transform_projection (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) :
    QuasiCompact (SchemeGeometry_4.transform_projection T wed_100 i) :=
  transform_projection_quasi_compact T wed_100 i

theorem transform_projection_disjoint {i j : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx} (hij : i ≠ j)
    (x : ↥(SchemeGeometry_4.local_ideal_scheme T wed_100 i)) (y : ↥(SchemeGeometry_4.local_ideal_scheme T wed_100 j)) :
    (SchemeGeometry_4.transform_projection T wed_100 i).base x ≠ (SchemeGeometry_4.transform_projection T wed_100 j).base y := by
  exact SchemeGeometry_7.sigma_inclusions_ne
    (fun k : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx => SchemeGeometry_4.local_ideal_scheme T wed_100 k) hij x y

theorem local_ideal_eq_binary_coordinate (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) :
    ((((SchemeAlgebra.finite_local_ideals_1 T wed_100).binary_coordinate_ideal i).subschemeι ≫
        SchemeGeometry_4.transform_projection T wed_100 i).ker).comap (SchemeGeometry_4.transform_projection T wed_100 i) =
      (SchemeAlgebra.finite_local_ideals_1 T wed_100).binary_coordinate_ideal i := by
  exact kernel_subscheme_comp_comap (SchemeGeometry_4.transform_projection T wed_100 i) _

theorem transform_projection_comap_eq_top {i j : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx} (hij : i ≠ j) :
    ((((SchemeAlgebra.finite_local_ideals_1 T wed_100).binary_coordinate_ideal j).subschemeι ≫
        SchemeGeometry_4.transform_projection T wed_100 j).ker).comap (SchemeGeometry_4.transform_projection T wed_100 i) = ⊤ := by
  exact kernel_comap_eq_top (SchemeGeometry_4.transform_projection T wed_100 i) (SchemeGeometry_4.transform_projection T wed_100 j)
    (transform_projection_disjoint T wed_100 hij) _

theorem comap_chart_projection (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) :
    (SchemeAlgebra.normalized_gap_ideal T wed_100).comap (SchemeGeometry_4.transform_projection T wed_100 i) =
      (SchemeAlgebra.finite_local_ideals_1 T wed_100).binary_coordinate_ideal i := by
  have key : (⨅ j : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx,
      (((SchemeAlgebra.finite_local_ideals_1 T wed_100).binary_coordinate_ideal j).subschemeι ≫
        SchemeGeometry_4.transform_projection T wed_100 j).ker).comap (SchemeGeometry_4.transform_projection T wed_100 i) =
      (SchemeAlgebra.finite_local_ideals_1 T wed_100).binary_coordinate_ideal i := by
    rw [comap_finite_infimum]
    refine le_antisymm (le_trans (iInf_le _ i) (le_of_eq (local_ideal_eq_binary_coordinate T wed_100 i)))
      (le_iInf fun j => ?_)
    rcases eq_or_ne j i with rfl | h
    · exact le_of_eq (local_ideal_eq_binary_coordinate T wed_100 _).symm
    · rw [transform_projection_comap_eq_top T wed_100 h.symm]
      exact le_top
  exact key

theorem restrict_local_transform_ideal (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) :
    restrict_ideal_sheaf (X := (SchemeAlgebra.scheme_transform T wed_100).scheme)
        (SchemeAlgebra.normalized_gap_ideal T wed_100) (SchemeGeometry_4.transform_chart_open T wed_100 i) =
      ((SchemeAlgebra.finite_local_ideals_1 T wed_100).binary_coordinate_ideal i).comap (SchemeGeometry_4.chart_iso T wed_100 i).inv := by
  rw [SchemeGeometry_4.chart_iso_comap_boundary T wed_100 i (SchemeAlgebra.normalized_gap_ideal T wed_100)]
  exact congrArg
    (fun J : (SchemeGeometry_4.local_ideal_scheme T wed_100 i).IdealSheafData =>
      J.comap (SchemeGeometry_4.chart_iso T wed_100 i).inv)
    (comap_chart_projection T wed_100 i)

theorem normalized_gap_order_condition
    [AlgebraicGeometry.LocallyOfFiniteType (SchemeAlgebra.scheme_transform T wed_100).structure_morphism_to_spec]
    (hlo_168 : SchemeGeometry_1.AffineIdealCover T (SchemeAlgebra.finite_local_ideals_1 T wed_100) wed_100.membership_eq
      (SchemeAlgebra.gap_basis_ideal T wed_100) (SchemeAlgebra.boundary_length_1 T)) :
    ideal_sheaf_order_condition_1 (SchemeAlgebra.scheme_transform T wed_100).base
      (SchemeAlgebra.scheme_transform T wed_100).structure_morphism_to_spec (SchemeAlgebra.scheme_transform T wed_100).ideal
      (SchemeAlgebra.boundary_length_1 T) (SchemeAlgebra.normalized_gap_ideal T wed_100) :=
  SchemeGeometry_7.gap_basis_membership T wed_100 hlo_168 (comap_chart_projection T wed_100)

theorem transform_structure_morphism_1
    (hlo_168 : SchemeGeometry_1.AffineIdealCover T (SchemeAlgebra.finite_local_ideals_1 T wed_100) wed_100.membership_eq
      (SchemeAlgebra.gap_basis_ideal T wed_100) (SchemeAlgebra.boundary_length_1 T))
    (x : ↥(SchemeAlgebra.scheme_transform T wed_100).scheme) :
    local_ideal_sheaf_condition (SchemeAlgebra.scheme_transform T wed_100).structure_morphism_to_spec
      [SchemeAlgebra.normalized_gap_ideal T wed_100] x :=
  SchemeGeometry_7.local_binary_coordinate_condition T wed_100 hlo_168 (comap_chart_projection T wed_100) x

theorem normalized_gap_ideal_condition
    (hlo_168 : SchemeGeometry_1.AffineIdealCover T (SchemeAlgebra.finite_local_ideals_1 T wed_100) wed_100.membership_eq
      (SchemeAlgebra.gap_basis_ideal T wed_100) (SchemeAlgebra.boundary_length_1 T))
    (eval2_smul_of_is_homogeneous : ideal_sheaf_over_field_condition (SchemeAlgebra.scheme_transform T wed_100).structure_morphism_to_spec
      (SchemeAlgebra.normalized_gap_ideal T wed_100)) :
    ideal_sheaves_over_field (SchemeAlgebra.scheme_transform T wed_100).structure_morphism_to_spec
      [SchemeAlgebra.normalized_gap_ideal T wed_100] :=
  SchemeGeometry_7.normalized_affine_cover_reduction T wed_100 hlo_168 (comap_chart_projection T wed_100) eval2_smul_of_is_homogeneous

end SchemeGeometry_7.SchemeFibers

end
