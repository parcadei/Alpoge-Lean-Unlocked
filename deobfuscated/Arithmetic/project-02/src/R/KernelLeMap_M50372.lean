import Mathlib
import R.CoordinateHyperplaneIdeal_M00076
import R.EtaleCoordinateChart_M97060
import R.CoordinateIdealSpanRestriction_M33473
import R.OrderCoordinateStratumLeOne_M00989
import R.MemOrderAtLeastLocus_M29553
import R.SupportComapEqPreimage_M12810
import R.CoeIrreducibleClosedImage_M89387
import R.KrullDimensionLtTop_M30102
import R.SchemeOverField_M99152

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7

private theorem smooth_kernel_subscheme {k : Type u} [Field k] {X X' : Scheme.{u}}
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X')
    [AlgebraicGeometry.IsClosedImmersion τ] [AlgebraicGeometry.Smooth (τ ≫ p)] :
    AlgebraicGeometry.Smooth (τ.ker.subschemeι ≫ p) := by
  have key : inv τ.toImage ≫ τ = τ.ker.subschemeι :=
    (IsIso.inv_comp_eq _).mpr τ.toImage_imageι.symm
  have h2 : τ.ker.subschemeι ≫ p = inv τ.toImage ≫ (τ ≫ p) := by
    rw [← Category.assoc, key]
  rw [h2]
  infer_instance

theorem kernel_le_map {X X' : Scheme.{u}} (f : X ⟶ X') (I : X.IdealSheafData) :
    f.ker ≤ I.map f := by
  have h : (⊥ : X.IdealSheafData).map f ≤ I.map f :=
    Scheme.IdealSheafData.map_mono f bot_le
  rwa [Scheme.IdealSheafData.map_bot] at h

theorem smooth_kernel_condition {k : Type u} [Field k] [CharZero k]
    {X X' : Scheme.{u}} (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (τ : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion τ]
    [AlgebraicGeometry.Smooth (τ ≫ p)]
    (exists_det_difference_representation : is_admissible_center τ.ker) (I : X.IdealSheafData) (x : ↥X') :
    ideal_order_at (I.map τ) x ≤ 1 := by
  refine le_trans (ideal_order_antitone_2 (kernel_le_map τ I) x) ?_
  by_cases hx : x ∈ τ.ker.support
  · have : AlgebraicGeometry.Smooth (τ.ker.subschemeι ≫ p) := smooth_kernel_subscheme p τ
    obtain ⟨U, m, c, S, hxU, hU, hD⟩ :=
      exists_chart_of_smooth_subscheme p τ.ker x hx
    have hD' : τ.ker.comap U.ι = c.coordinate_stratum_ideal_1 S := hD
    rcases S.eq_empty_or_nonempty with hS | ⟨j, hj⟩
    · subst hS
      exfalso
      have h_loc_18213 : c.coordinate_stratum_ideal_1 (∅ : Finset (Fin m))
          = (⊥ : (coordinate_space k m).IdealSheafData).comap c.map := by
        rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, coordinate_ideal_sheaf_empty]
      have h_loc_21142 : (U : Set ↥X') ⊆ (τ.ker.support : Set ↥X') := by
        intro y hy
        have hy' : y ∈ Set.range ⇑U.ι.base := by
          rw [Scheme.Opens.range_ι]
          exact hy
        obtain ⟨z, rfl⟩ := hy'
        have h1 : z ∈ ((τ.ker.comap U.ι).support : Set ↥U.toScheme) := by
          rw [hD', h_loc_18213, support_comap_eq_preimage_3]
          simp [Scheme.IdealSheafData.support_bot]
        rw [support_comap_eq_preimage_3] at h1
        exact h1
      have h_mem_1238 : irreducibleComponent x ∈ irreducibleComponents ↥X' :=
        irreducibleComponent_mem_irreducibleComponents x
      refine exists_det_difference_representation _ h_mem_1238 ?_
      have nonvanishing_on_closed_ball_of_frequently := closure_inter_open_eq (isClosed_irreducibleComponent)
        (isIrreducible_irreducibleComponent) U.2 ⟨x, mem_irreducibleComponent, hxU⟩
      rw [← nonvanishing_on_closed_ball_of_frequently]
      refine closure_minimal ?_ (τ.ker.support).2
      exact fun y hy => h_loc_21142 hy.2
    · exact stratum_order_le_one p hU c S j hj τ.ker hD x hxU
  · have h0 : ideal_order_at τ.ker x = 0 := (ideal_order_zero_iff_not_mem_support τ.ker x).mpr hx
    rw [h0]
    exact zero_le

theorem closed_immersion_finite_type_condition {k : Type u} [Field k]
    {X X' : Scheme.{u}} (p : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    (τ : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion τ] [Nonempty ↥X]
    (exists_det_difference_representation : is_admissible_center τ.ker) :
    scheme_complexity X < scheme_complexity X' := by
  have hfin : topologicalKrullDim ↥X' < ⊤ :=
    topological_dimension_lt_top p ‹AlgebraicGeometry.LocallyOfFiniteType p›
      ‹AlgebraicGeometry.QuasiCompact p›
  have h_loc_6245 : Topology.IsClosedEmbedding ⇑τ.base :=
    AlgebraicGeometry.Scheme.Hom.isClosedEmbedding τ
  obtain ⟨z⟩ := ‹Nonempty ↥X›
  refine krull_dim_lt_of_no_component X' X (Set.range ⇑τ.base) h_loc_6245.isClosed_range
    ⟨τ.base z, z, rfl⟩ ?_ hfin h_loc_6245.toIsEmbedding.toHomeomorph
  intro C hC hsub
  exact exists_det_difference_representation C hC (hsub.trans τ.range_subset_ker_support)

end SchemeGeometry_7
