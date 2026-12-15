import Mathlib
import R.SupportSubschemeOpenIdeal_M38065
import R.RestrictComapEqComapRestrict_M33221
import R.EtaleCoordinateChart_M97060
import R.SpanEqTopOfBasicOpenCover_M69892
import R.MemOrderAtLeastLocus_M29553
import R.ExistsAffineOpenNeighborhood_M95754
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsBoundAfterMatrixMap_M56247
import R.IdentityBoundaryCondition_M00602
import R.SmoothOfIsPullback_M73022
import R.ContDiffClmApplyOfContDiff_M10244
import R.BoundaryStepSpec_M33294
import R.BoundarySubschemeNoetherian_M18104
import R.ComapNeTopOfNeTop_M41129
import R.SmoothPushforward_M01475
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.SchemeResolutionCriterion_M45287
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

theorem irreducible_boundary_component (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing)
    (j : ℕ) (hj : j < T.boundary.length) (z : ↥(T.boundary.get ⟨j, hj⟩).subscheme) :
    IsIrreducible (connectedComponent z) := by
  have : TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    boundary_subscheme_noetherian T hV j hj
  have module_condition_of_valuation_and_aut : ideal_sheaf_over_field_condition T.structure_morphism_to_spec (T.boundary.get ⟨j, hj⟩) :=
    boundary_member_over_field T hV j hj
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) :=
    ((smooth_condition_iff T.structure_morphism_to_spec (T.boundary.get ⟨j, hj⟩)).mp module_condition_of_valuation_and_aut).2
  have hsep := scheme_resolution_criterion_1 T.base (T.boundary.get ⟨j, hj⟩).subscheme
    ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) eval2_smul_of_is_homogeneous
  have h1 : connectedComponent z ⊆ irreducibleComponent z :=
    component_of_disjoint_components hsep
      (irreducibleComponent_mem_irreducibleComponents z) mem_irreducibleComponent
  have h2 : irreducibleComponent z ⊆ connectedComponent z :=
    (isIrreducible_irreducibleComponent (x := z)).2.isPreconnected.subset_connectedComponent
      mem_irreducibleComponent
  have he : connectedComponent z = irreducibleComponent z := Set.Subset.antisymm h1 h2
  rw [he]
  exact isIrreducible_irreducibleComponent

theorem boundary_component_open {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g] (D : X.IdealSheafData) (A : Set X) (hA : IsClosed A)
    (hirr : ∀ w : ↥D.subscheme, IsIrreducible (connectedComponent w))
    (hN : TopologicalSpace.NoetherianSpace ↥D.subscheme)
    (hN' : TopologicalSpace.NoetherianSpace ↥(D.comap g).subscheme)
    (hopen : IsOpen {w : ↥D.subscheme | connectedComponent w ⊆ ⇑D.subschemeι.base ⁻¹' A})
    (h_loc_7629 : IsOpen {w : ↥(D.comap g).subscheme |
      connectedComponent w ⊆ ⇑(D.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A)}) :
    ideal_sheaf_of_subscheme_open (D.comap g)
        ⟨{w : ↥(D.comap g).subscheme |
            connectedComponent w ⊆ ⇑(D.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A)}, h_loc_7629⟩ =
      (ideal_sheaf_of_subscheme_open D
        ⟨{w : ↥D.subscheme | connectedComponent w ⊆ ⇑D.subschemeι.base ⁻¹' A}, hopen⟩).comap g := by
  have := hN
  have := hN'
  exact component_open_pullback g D A hA ⟨_, hopen⟩ ⟨_, h_loc_7629⟩ rfl rfl
    (TopologicalSpace.NoetherianSpace.is_closed_component_subset_locus ↥D.subscheme
      (⇑D.subschemeι.base ⁻¹' A))
    (TopologicalSpace.NoetherianSpace.is_closed_component_subset_locus
      ↥(D.comap g).subscheme
      (⇑(D.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A))) hirr

private theorem boundary_get_comap {X Y : Scheme.{u}} (g : Y ⟶ X) (E : List X.IdealSheafData)
    (F : List Y.IdealSheafData) (hF : F = E.map (fun D => D.comap g)) (j : ℕ)
    (hj : j < E.length) (hj' : j < F.length) :
    F.get ⟨j, hj'⟩ = (E.get ⟨j, hj⟩).comap g := by
  subst hF
  simp [List.get_eq_getElem]

private theorem boundary_component_compatibility (T T' : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing)
    (hV' : T'.theta_value_entry_nonvanishing) (g : T'.scheme ⟶ T.scheme) (exists_chain_preimage : AlgebraicGeometry.Flat g) (j : ℕ)
    (hj : j < T.boundary.length) (hj' : j < T'.boundary.length)
    (hD : T'.boundary.get ⟨j, hj'⟩ = (T.boundary.get ⟨j, hj⟩).comap g)
    (hcs : order_at_least_locus T'.ideal T'.mult = ⇑g.base ⁻¹' order_at_least_locus T.ideal T.mult)
    (nonvanishing_on_closed_ball_of_frequently : IsClosed (order_at_least_locus T.ideal T.mult)) :
    SchemeGeometry.boundary_ideal_sheaf T' j hj' = (SchemeGeometry.boundary_ideal_sheaf T j hj).comap g := by
  have := exists_chain_preimage
  have hopen := is_open_boundary_component_order_locus T hV j hj
  have h_loc_7629 := is_open_boundary_component_order_locus T' hV' j hj'
  have hirr : ∀ w : ↥(T.boundary.get ⟨j, hj⟩).subscheme, IsIrreducible (connectedComponent w) :=
    fun w => irreducible_boundary_component T hV j hj w
  have hN : TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    boundary_subscheme_noetherian T hV j hj
  have hN' : TopologicalSpace.NoetherianSpace ↥(T'.boundary.get ⟨j, hj'⟩).subscheme :=
    boundary_subscheme_noetherian T' hV' j hj'
  have key : ∀ (D' : T'.scheme.IdealSheafData), D' = (T.boundary.get ⟨j, hj⟩).comap g →
      ∀ (S' : Set ↥D'.subscheme),
        S' = {w : ↥D'.subscheme | connectedComponent w ⊆
            ⇑D'.subschemeι.base ⁻¹' (⇑g.base ⁻¹' order_at_least_locus T.ideal T.mult)} →
        ∀ (h_loc_17811 : IsOpen S'), TopologicalSpace.NoetherianSpace ↥D'.subscheme →
          ideal_sheaf_of_subscheme_open D' ⟨S', h_loc_17811⟩ =
            (ideal_sheaf_of_subscheme_open (T.boundary.get ⟨j, hj⟩) ⟨boundary_component_locus T j hj, hopen⟩).comap g := by
    rintro D' rfl S' rfl h_loc_17811 hNN
    exact boundary_component_open g (T.boundary.get ⟨j, hj⟩)
      (order_at_least_locus T.ideal T.mult) nonvanishing_on_closed_ball_of_frequently hirr hN hNN hopen h_loc_17811
  have h_loc_4613 : boundary_component_locus T' j hj' =
      {w : ↥(T'.boundary.get ⟨j, hj'⟩).subscheme | connectedComponent w ⊆
        ⇑(T'.boundary.get ⟨j, hj'⟩).subschemeι.base ⁻¹'
          (⇑g.base ⁻¹' order_at_least_locus T.ideal T.mult)} :=
    congrArg (fun A : Set ↥T'.scheme =>
      {w : ↥(T'.boundary.get ⟨j, hj'⟩).subscheme | connectedComponent w ⊆
        ⇑(T'.boundary.get ⟨j, hj'⟩).subschemeι.base ⁻¹' A}) hcs
  rw [boundary_ideal_eq_open_subscheme_ideal T j hj hopen, boundary_ideal_eq_open_subscheme_ideal T' j hj' h_loc_7629]
  exact key _ hD _ h_loc_4613 h_loc_7629 hN'

theorem boundary_basis_of_pullback (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.structure_morphism_to_spec = q) (hV' : (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) (hj' : j < (T.pullback_scheme_data Y q h).boundary.length) :
    SchemeGeometry.boundary_ideal_sheaf (T.pullback_scheme_data Y q h) j hj' =
      (SchemeGeometry.boundary_ideal_sheaf T j hj).comap h := by
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := hV.smooth
  have hfl : AlgebraicGeometry.Flat h := inferInstance
  have hD : (T.pullback_scheme_data Y q h).boundary.get ⟨j, hj'⟩ =
      (T.boundary.get ⟨j, hj⟩).comap h :=
    boundary_get_comap h T.boundary (T.pullback_scheme_data Y q h).boundary
      (SchemeOverField.pullback_boundary_eq_map T Y q h) j hj hj'
  have hcs : order_at_least_locus (T.pullback_scheme_data Y q h).ideal (T.pullback_scheme_data Y q h).mult =
      ⇑h.base ⁻¹' order_at_least_locus T.ideal T.mult :=
    SchemeGeometry.order_locus_comap T hV Y q h hq T.mult
  have nonvanishing_on_closed_ball_of_frequently : IsClosed (order_at_least_locus T.ideal T.mult) :=
    is_closed_order_at_least_locus T.base T.structure_morphism_to_spec T.ideal T.mult
  exact boundary_component_compatibility T (T.pullback_scheme_data Y q h) hV hV' h hfl j hj hj' hD hcs nonvanishing_on_closed_ball_of_frequently

theorem boundary_ideal_base_change (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (L : Type u) [Field L]
    [CharZero L] (f : T.base →+* L) (hV' : (T.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) (hj' : j < (T.stable_under_base_changed_endomorphism L f).boundary.length) :
    SchemeGeometry.boundary_ideal_sheaf (T.stable_under_base_changed_endomorphism L f) j hj' =
      (SchemeGeometry.boundary_ideal_sheaf T j hj).comap
        (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) := by
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := hV.smooth
  have hfl : AlgebraicGeometry.Flat (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) :=
    flat_base_field_fiber T L f
  have hD : (T.stable_under_base_changed_endomorphism L f).boundary.get ⟨j, hj'⟩ =
      (T.boundary.get ⟨j, hj⟩).comap (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) :=
    boundary_get_comap (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) T.boundary
      (T.stable_under_base_changed_endomorphism L f).boundary (SchemeOverField.base_change_boundary T L f) j hj hj'
  have hcs : order_at_least_locus (T.stable_under_base_changed_endomorphism L f).ideal (T.stable_under_base_changed_endomorphism L f).mult =
      ⇑(pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)).base ⁻¹'
        order_at_least_locus T.ideal T.mult :=
    ideal_sheaf_field_extension T.structure_morphism_to_spec (CommRingCat.ofHom f) T.ideal T.mult
  have nonvanishing_on_closed_ball_of_frequently : IsClosed (order_at_least_locus T.ideal T.mult) :=
    is_closed_order_at_least_locus T.base T.structure_morphism_to_spec T.ideal T.mult
  exact boundary_component_compatibility T (T.stable_under_base_changed_endomorphism L f) hV hV'
    (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) hfl j hj hj' hD hcs nonvanishing_on_closed_ball_of_frequently

end SchemeGeometry_7

end
