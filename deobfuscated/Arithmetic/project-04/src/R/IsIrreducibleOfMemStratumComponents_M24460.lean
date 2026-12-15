import Mathlib
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.IsNoetherianOfIdealMorphism_M73586
import R.IdealSheafPullbackEqComap_M66304
import R.LaurentCoefficientBound_M09965
import R.EtaleCoordinateChart_M97060
import R.IdealBoundaryOfSmoothCenter_M97966
import R.MemOrderAtLeastLocus_M29553
import R.DifferentialBasisOfUnitDet_M20108
import R.IdealOrderAtSmoothComap_M55916
import R.ExistsAffineOpenNeighborhood_M95754
import R.MemSupportComapOfMemSupport_M17658
import R.SupportComapEqPreimage_M12810
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsIndependentLinearProjections_M37445
import R.BoundaryIntersectionBounds_M42939
import R.IntegralLieBracketBasis_M20838
import R.FinsetIndicesImageStrictMono_M65158
import R.IsBoundaryCompatibleGapBasis_M63390
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem is_closed_boundary_component {Y : Scheme.{u}} {L : List Y.IdealSheafData}
    {J : Finset (Fin L.length)} {C : Set ↥Y} (hC : C ∈ exists_independent_linear_projections L J) : IsClosed C := by
  have h : scheme_subset_condition C (↑(indexed_ideal_product L J).support : Set ↥Y) :=
    (independent_projections_iff_support L J C).1 hC
  have hclosed : IsClosed (↑(indexed_ideal_product L J).support : Set ↥Y) :=
    (indexed_ideal_product L J).support.2
  have nonvanishing_on_closed_ball_of_frequently : closure C = C :=
    h.2.2 (closure C) h.1.closure subset_closure (closure_minimal h.2.1 hclosed)
  exact isClosed_of_closure_subset nonvanishing_on_closed_ball_of_frequently.subset

theorem is_irreducible_of_mem_stratum_components {Y : Scheme.{u}} {L : List Y.IdealSheafData}
    {J : Finset (Fin L.length)} {C : Set ↥Y} (hC : C ∈ exists_independent_linear_projections L J) : IsIrreducible C := by
  have h : scheme_subset_condition C (↑(indexed_ideal_product L J).support : Set ↥Y) :=
    (independent_projections_iff_support L J C).1 hC
  exact h.1

theorem stratum_generic_point {Y : Scheme.{u}}
    {L : List Y.IdealSheafData} {J : Finset (Fin L.length)} {C : Set ↥Y}
    (hC : C ∈ exists_independent_linear_projections L J) :
    IsGenericPoint (is_irreducible_of_mem_stratum_components hC).genericPoint C := by
  have nonvanishing_on_closed_ball_of_frequently : closure C = C := (is_closed_boundary_component hC).closure_eq
  have h : closure {(is_irreducible_of_mem_stratum_components hC).genericPoint} = closure C := by
    simp
  exact h.trans nonvanishing_on_closed_ball_of_frequently

theorem order_eq_order_at_generic_point {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {L : List Y.IdealSheafData} {J : Finset (Fin L.length)} {C : Set ↥Y}
    (hC : C ∈ exists_independent_linear_projections L J) :
    ideal_sheaf_order_on I C = ideal_order_at I (is_irreducible_of_mem_stratum_components hC).genericPoint := by
  unfold ideal_sheaf_order_on
  exact dif_pos (is_irreducible_of_mem_stratum_components hC)

theorem order_on_eq_generic_order {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {C : Set ↥Y} (h : IsIrreducible C) : ideal_sheaf_order_on I C = ideal_order_at I h.genericPoint := by
  unfold ideal_sheaf_order_on
  exact dif_pos h

theorem ideal_order_eq_of_closure_eq {Y : Scheme.{u}} (I : Y.IdealSheafData) {S : Set ↥Y}
    (hS : IsIrreducible S) {C : Set ↥Y} (hC : IsIrreducible C)
    (nonvanishing_on_closed_ball_of_frequently : closure S = closure C) : ideal_sheaf_order_on I S = ideal_sheaf_order_on I C := by
  rw [order_on_eq_generic_order I hS, order_on_eq_generic_order I hC]
  have e1 : closure ({hS.genericPoint} : Set ↥Y) = closure S := by simp
  have e2 : closure ({hC.genericPoint} : Set ↥Y) = closure C := by simp
  have h1 : closure ({hS.genericPoint} : Set ↥Y) = closure ({hC.genericPoint} : Set ↥Y) := by
    rw [e1, e2, nonvanishing_on_closed_ball_of_frequently]
  rw [(inseparable_iff_closure_eq.mpr h1).eq]

private theorem mem_support_bot {Y : Scheme.{u}} (x : ↥Y) :
    x ∈ (⊥ : Y.IdealSheafData).support := by
  rw [mem_support_iff_stalk_le_maximal_ideal, ideal_sheaf_stalk_bot]
  exact bot_le

private theorem mem_support_sup {Y : Scheme.{u}} {I J : Y.IdealSheafData} {x : ↥Y}
    (hI : x ∈ I.support) (blo_104 : x ∈ J.support) : x ∈ (I ⊔ J).support := by
  rw [mem_support_iff_stalk_le_maximal_ideal] at hI blo_104 ⊢
  rw [ideal_stalk_sup]
  exact sup_le hI blo_104

private theorem mem_support_finset_sup {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (x : ↥Y) (S : Finset (Fin L.length)) (hx : ∀ j ∈ S, x ∈ (L.get j).support) :
    x ∈ (S.sup fun j => L.get j).support := by
  revert hx
  refine Finset.induction_on S ?_ ?_
  · intro _
    rw [Finset.sup_empty]
    exact mem_support_bot x
  · intro a s ha ih hS
    rw [Finset.sup_insert]
    exact mem_support_sup (hS a (Finset.mem_insert_self a s))
      (ih fun j hj => hS j (Finset.mem_insert_of_mem hj))

theorem mem_support_indexed_product {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (x : ↥Y) (hx : ∀ j ∈ J, x ∈ (L.get j).support) :
    x ∈ (indexed_ideal_product L J).support := by
  have he : indexed_ideal_product L J = J.sup fun j => L.get j :=
    (indexed_ideal_product_eq_sup L J).trans (Finset.sup_eq_iSup J fun j => L.get j).symm
  rw [he]
  exact mem_support_finset_sup L x J hx

theorem stratum_subset_boundary_support (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}} (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (hC : C ∈ exists_independent_linear_projections T.boundary J) (i : Fin T.boundary.length) :
    C ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J :=
  h_arg_190.subset_boundary_support_iff T hT.valid J C hC i

theorem generic_point_mem_boundary (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}} (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (hC : C ∈ exists_independent_linear_projections T.boundary J) (i : Fin T.boundary.length) :
    (is_irreducible_of_mem_stratum_components hC).genericPoint ∈ (T.boundary.get i).support ↔ i ∈ J := by
  have hgen : closure {(is_irreducible_of_mem_stratum_components hC).genericPoint} = C :=
    stratum_generic_point hC
  have hsub := stratum_subset_boundary_support h_arg_190 hT hC i
  have nonvanishing_on_closed_ball_of_frequently : IsClosed (↑(T.boundary.get i).support : Set ↥T.scheme) :=
    (T.boundary.get i).support.2
  constructor
  · intro hx
    refine hsub.1 ?_
    have hx' : ({(is_irreducible_of_mem_stratum_components hC).genericPoint} : Set ↥T.scheme) ⊆
        (↑(T.boundary.get i).support : Set ↥T.scheme) := Set.singleton_subset_iff.2 hx
    have h_subset_116 := nonvanishing_on_closed_ball_of_frequently.closure_subset_iff.2 hx'
    rwa [hgen] at h_subset_116
  · intro hi
    have hmem : (is_irreducible_of_mem_stratum_components hC).genericPoint ∈
        closure ({(is_irreducible_of_mem_stratum_components hC).genericPoint} : Set ↥T.scheme) :=
      subset_closure rfl
    rw [hgen] at hmem
    exact hsub.2 hi hmem

theorem subset_order_locus_of_le_order {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (hC : C ∈ exists_independent_linear_projections T.boundary J) (c : ℕ) (hc : (c : ℕ∞) ≤ ideal_sheaf_order_on T.ideal C) :
    C ⊆ order_at_least_locus T.ideal c := by
  have : CharZero T.base := hT.charZero
  have : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := hT.smooth
  have hmem : (is_irreducible_of_mem_stratum_components hC).genericPoint ∈ order_at_least_locus T.ideal c := by
    rw [mem_order_at_least_locus, ← order_eq_order_at_generic_point T.ideal hC]
    exact hc
  have hclosed : IsClosed (order_at_least_locus T.ideal c) :=
    is_closed_order_at_least_locus T.base T.structure_morphism_to_spec T.ideal c
  have h2 : closure ({(is_irreducible_of_mem_stratum_components hC).genericPoint} : Set ↥T.scheme) = C :=
    stratum_generic_point hC
  have hsub :
      closure ({(is_irreducible_of_mem_stratum_components hC).genericPoint} : Set ↥T.scheme) ⊆
        order_at_least_locus T.ideal c :=
    closure_minimal (Set.singleton_subset_iff.2 hmem) hclosed
  rw [← h2]
  exact hsub

def active_ideal_indices {Y : Scheme.{u}} (L : List Y.IdealSheafData) (x : ↥Y) :
    Finset (Fin L.length) :=
  @Finset.filter _ (fun j => x ∈ (L.get j).support) (Classical.decPred _) Finset.univ

theorem mem_boundary_indices {Y : Scheme.{u}} (L : List Y.IdealSheafData) (x : ↥Y)
    (j : Fin L.length) : j ∈ active_ideal_indices L x ↔ x ∈ (L.get j).support := by
  simp [active_ideal_indices]

theorem order_foldr_mul (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (x : ↥X) (L : List X.IdealSheafData) :
    ideal_order_at (L.foldr (· * ·) ⊤) x = (L.map (fun I => ideal_order_at I x)).sum := by
  induction L with
  | nil => simp [ideal_order_top_1]
  | cons I L ih => simp [ideal_order_mul k p, ih]

theorem local_monomial_boundary_order (h_arg_190 : BoundaryIntersectionBounds.{u}) {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T) (U : T.scheme.Opens)
    (a : Fin T.boundary.length → ℕ)
    (h_monic_17 : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤)
    (x : ↥T.scheme) (hx : x ∈ U) :
    ideal_order_at T.ideal x =
      ∑ j : Fin T.boundary.length,
        (a j : ℕ∞) *
          (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := hT.valid.smooth
  have : AlgebraicGeometry.Smooth U.ι := inferInstance
  have : AlgebraicGeometry.Smooth (U.ι ≫ T.structure_morphism_to_spec) := inferInstance
  have h1 : ideal_order_at (T.ideal.comap U.ι) ⟨x, hx⟩ = ideal_order_at T.ideal x :=
    ideal_order_at_smooth_comap T.base T.structure_morphism_to_spec U.ι T.ideal ⟨x, hx⟩
  have h2 : ideal_order_at (T.ideal.comap U.ι) ⟨x, hx⟩
      = ∑ i : Fin T.boundary.length,
          ideal_order_at ((T.boundary.get i).comap U.ι ^ a i) ⟨x, hx⟩ := by
    rw [h_monic_17, order_foldr_mul T.base (U.ι ≫ T.structure_morphism_to_spec) ⟨x, hx⟩]
    simp [List.map_ofFn, List.sum_ofFn]
  have h3 : ∀ i : Fin T.boundary.length,
      ideal_order_at ((T.boundary.get i).comap U.ι ^ a i) ⟨x, hx⟩
        = (a i : ℕ∞) *
            (↑(T.boundary.get i).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x := by
    intro i
    have h_mem_2354 : T.boundary.get i ∈ T.boundary := by simp
    have hcomap : ideal_order_at ((T.boundary.get i).comap U.ι) ⟨x, hx⟩
        = ideal_order_at (T.boundary.get i) x :=
      ideal_order_at_smooth_comap T.base T.structure_morphism_to_spec U.ι (T.boundary.get i) ⟨x, hx⟩
    rw [ideal_order_pow T.base (U.ι ≫ T.structure_morphism_to_spec) ((T.boundary.get i).comap U.ι) (a i) ⟨x, hx⟩,
      hcomap]
    by_cases hmem : x ∈ (T.boundary.get i).support
    · have h_loc_4613 : x ∈ (↑(T.boundary.get i).support : Set ↥T.scheme) := hmem
      rw [h_arg_190.boundary_order_eq_one T hT.valid (T.boundary.get i) h_mem_2354 x hmem,
        Set.indicator_of_mem h_loc_4613]
    · have h_loc_4613 : x ∉ (↑(T.boundary.get i).support : Set ↥T.scheme) := hmem
      rw [(ideal_order_zero_iff_not_mem_support (T.boundary.get i) x).2 hmem,
        Set.indicator_apply, if_neg h_loc_4613]
  calc ideal_order_at T.ideal x = ideal_order_at (T.ideal.comap U.ι) ⟨x, hx⟩ := h1.symm
    _ = ∑ i : Fin T.boundary.length,
          ideal_order_at ((T.boundary.get i).comap U.ι ^ a i) ⟨x, hx⟩ := h2
    _ = ∑ j : Fin T.boundary.length,
          (a j : ℕ∞) *
            (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x :=
        Finset.sum_congr rfl fun i _ => h3 i

private theorem indicator_one_of_not_mem {α : Type u} (s : Set α) (x : α) (h : x ∉ s) :
    s.indicator (fun _ => (1 : ℕ∞)) x = 0 := by
  simp [Set.indicator, h]

private theorem indicator_one_of_mem {α : Type u} (s : Set α) (x : α) (h : x ∈ s) :
    s.indicator (fun _ => (1 : ℕ∞)) x = 1 := by
  simp [Set.indicator, h]

theorem boundary_component_local_property (h_arg_190 : BoundaryIntersectionBounds.{u}) {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T) {J : Finset (Fin T.boundary.length)}
    {C : Set ↥T.scheme} (hC : C ∈ exists_independent_linear_projections T.boundary J) {x : ↥T.scheme} (hxC : x ∈ C)
    (U : T.scheme.Opens) (hxU : x ∈ U) (a : Fin T.boundary.length → ℕ)
    (h_monic_17 : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤) :
    ideal_sheaf_order_on T.ideal C = ((∑ j ∈ J, a j : ℕ) : ℕ∞) := by
  have hgen : closure ({(is_irreducible_of_mem_stratum_components hC).genericPoint} : Set ↥T.scheme) = C :=
    stratum_generic_point hC
  have h_mem_1193 : (is_irreducible_of_mem_stratum_components hC).genericPoint ∈ U := by
    by_contra hnot
    have h2 : C ⊆ (↑U : Set ↥T.scheme)ᶜ := by
      rw [← hgen]
      exact closure_minimal (Set.singleton_subset_iff.2 hnot)
        (TopologicalSpace.Opens.isOpen U).isClosed_compl
    exact h2 hxC hxU
  obtain ⟨ξ, h_loc_11950, h_mem_729, h_loc_24765⟩ :
      ∃ ξ : ↥T.scheme, ideal_sheaf_order_on T.ideal C = ideal_order_at T.ideal ξ ∧ ξ ∈ U ∧
        ∀ j : Fin T.boundary.length, (ξ ∈ (T.boundary.get j).support ↔ j ∈ J) :=
    ⟨(is_irreducible_of_mem_stratum_components hC).genericPoint,
      order_eq_order_at_generic_point T.ideal hC, h_mem_1193,
      fun j => generic_point_mem_boundary h_arg_190 hT hC j⟩
  rw [h_loc_11950, local_monomial_boundary_order h_arg_190 hT U a h_monic_17 ξ h_mem_729]
  have house_zero_2 : ∀ j ∈ (Finset.univ : Finset (Fin T.boundary.length)), j ∉ J →
      (a j : ℕ∞) *
        (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) ξ = 0 := by
    intro j _ hj
    have h1 : ξ ∉ (↑(T.boundary.get j).support : Set ↥T.scheme) := fun hm => hj ((h_loc_24765 j).1 hm)
    rw [indicator_one_of_not_mem _ ξ h1, mul_zero]
  have bounded_field_representation_one : ∀ j ∈ J,
      (a j : ℕ∞) *
        (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) ξ
        = (a j : ℕ∞) := by
    intro j hj
    have h1 : ξ ∈ (↑(T.boundary.get j).support : Set ↥T.scheme) := (h_loc_24765 j).2 hj
    rw [indicator_one_of_mem _ ξ h1, mul_one]
  rw [← Finset.sum_subset (Finset.subset_univ J) house_zero_2, Finset.sum_congr rfl bounded_field_representation_one]
  exact (Nat.cast_sum J a).symm

theorem local_monomial_stratum (h_arg_190 : BoundaryIntersectionBounds.{u}) {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T) (x : ↥T.scheme) (U : T.scheme.Opens)
    (hxU : x ∈ U) (a : Fin T.boundary.length → ℕ)
    (h_monic_17 : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤) :
    ideal_order_at T.ideal x = ((∑ j ∈ active_ideal_indices T.boundary x, a j : ℕ) : ℕ∞) := by
  classical
  have h2 : ∀ j ∈ (Finset.univ : Finset (Fin T.boundary.length)),
      j ∉ active_ideal_indices T.boundary x →
      (a j : ℕ∞) *
          (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x = 0 := by
    intro j _ hj
    have hx : x ∉ (↑(T.boundary.get j).support : Set ↥T.scheme) := by
      intro hmem
      exact hj ((mem_boundary_indices T.boundary x j).2 hmem)
    rw [Set.indicator_apply, if_neg hx, mul_zero]
  have h1 : ∀ j ∈ active_ideal_indices T.boundary x,
      (a j : ℕ∞) *
          (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x
        = (a j : ℕ∞) := by
    intro j hj
    have hx : x ∈ (↑(T.boundary.get j).support : Set ↥T.scheme) :=
      (mem_boundary_indices T.boundary x j).1 hj
    rw [Set.indicator_apply, if_pos hx]
    exact mul_one _
  rw [local_monomial_boundary_order h_arg_190 hT U a h_monic_17 x hxU, Nat.cast_sum,
    ← Finset.sum_subset (Finset.subset_univ (active_ideal_indices T.boundary x)) h2]
  exact Finset.sum_congr rfl h1

private theorem stratum_mem_of_condition {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (m : ℕ) (L : List Y.IdealSheafData) (r : ℕ) (J : Finset (Fin L.length)) (C : Set ↥Y)
    (h : ideal_stratum_condition I m L r J C) : C ∈ exists_independent_linear_projections L J := by
  unfold ideal_stratum_condition at h
  simp only [independent_projections_iff_support] at h ⊢
  tauto

theorem finite_ideal_strata (h_arg_190 : BoundaryIntersectionBounds.{u}) {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T) :
    {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      ∃ r : ℕ, ideal_stratum_condition T.ideal T.mult T.boundary r p.1 p.2}.Finite := by
  classical
  have hfin : (⋃ J : Finset (Fin T.boundary.length),
      (fun C : Set ↥T.scheme => ((J, C) : Finset (Fin T.boundary.length) × Set ↥T.scheme)) ''
        exists_independent_linear_projections T.boundary J).Finite :=
    Set.finite_iUnion fun J =>
      Set.Finite.image
        (fun C : Set ↥T.scheme => ((J, C) : Finset (Fin T.boundary.length) × Set ↥T.scheme))
        (h_arg_190.finite_boundary_strata T hT.valid J)
  refine hfin.subset ?_
  rintro ⟨J, C⟩ ⟨r, h_loc_7⟩
  have hmem : C ∈ exists_independent_linear_projections T.boundary J :=
    stratum_mem_of_condition T.ideal T.mult T.boundary r J C h_loc_7
  exact Set.mem_iUnion.2 ⟨J, Set.mem_image_of_mem _ hmem⟩

private theorem lt_top_of_le_nat_cast {a : ℕ∞} {B : ℕ} (h : a ≤ (B : ℕ∞)) : a < ⊤ :=
  h.trans_lt (ENat.natCast_lt_top B)

theorem boundary_order_lt_top (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}} (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T) {r : ℕ}
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (h_loc_7 : ideal_stratum_condition T.ideal T.mult T.boundary r J C) :
    ideal_sheaf_order_on T.ideal C < ⊤ := by
  have hC : C ∈ exists_independent_linear_projections T.boundary J := by
    unfold ideal_stratum_condition at h_loc_7
    tauto
  obtain ⟨B, hB⟩ :=
    h_arg_190.normalized_gap_pullback T hT.valid T.ideal hT.valid.sheaf_membership_identity
  rw [order_eq_order_at_generic_point T.ideal hC]
  exact lt_top_of_le_nat_cast (hB _)

private theorem exists_maximal_stratum {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    boundary_order_index I m L =
      sInf {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        ideal_stratum_condition I m L r J C} := rfl

theorem boundary_index_positive_of_stratum {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData)
    (hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      ideal_stratum_condition I m L r J C) :
    1 ≤ boundary_order_index I m L ∧
      (∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        ideal_stratum_condition I m L (boundary_order_index I m L) J C) ∧
      (∀ r : ℕ, 1 ≤ r → ∀ (J : Finset (Fin L.length)) (C : Set ↥Y),
        ideal_stratum_condition I m L r J C → boundary_order_index I m L ≤ r) := by
  classical
  have eva_108 : {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      ideal_stratum_condition I m L r J C}.Nonempty := hex
  have hmem : boundary_order_index I m L ∈ {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      ideal_stratum_condition I m L r J C} := by
    rw [exists_maximal_stratum I m L]
    exact Nat.sInf_mem eva_108
  obtain ⟨h1, h2⟩ := hmem
  refine ⟨h1, h2, ?_⟩
  intro r hr J C h_loc_7
  rw [exists_maximal_stratum I m L]
  exact Nat.sInf_le ⟨hr, J, C, h_loc_7⟩

theorem maximal_stratum_condition {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    boundary_order_index I m L = 0 ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        ideal_stratum_condition I m L r J C := by
  rw [exists_maximal_stratum I m L, Nat.sInf_eq_zero]
  constructor
  · rintro (h0 | hempty) hex
    · obtain ⟨h1, -⟩ := h0
      omega
    · obtain ⟨r, hr⟩ := hex
      have h2 : r ∈ (∅ : Set ℕ) := by
        rw [← hempty]
        exact hr
      exact (Set.mem_empty_iff_false r).mp h2
  · intro eva_108
    refine Or.inr ?_
    ext r
    constructor
    · intro hr
      exact (eva_108 ⟨r, hr⟩).elim
    · intro hr
      exact ((Set.mem_empty_iff_false r).mp hr).elim

theorem boundary_order_pos {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (h : boundary_order_index I m L ≠ 0) : 1 ≤ boundary_order_index I m L :=
  Nat.pos_of_ne_zero h

theorem exists_stratum_of_index_ne_zero {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (h : boundary_order_index I m L ≠ 0) :
    ∃ (J : Finset (Fin L.length)) (C : Set ↥Y), ideal_stratum_condition I m L (boundary_order_index I m L) J C := by
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      ideal_stratum_condition I m L r J C := by
    by_contra hc
    exact h ((maximal_stratum_condition I m L).2 hc)
  exact (boundary_index_positive_of_stratum I m L hex).2.1

private theorem boundary_order_index_finite {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    marked_ideal_order I m L =
      ⨆ J : Finset (Fin L.length), ⨆ C : Set ↥Y,
        ⨆ _ : ideal_stratum_condition I m L (boundary_order_index I m L) J C, ideal_sheaf_order_on I C :=
  rfl

theorem boundary_stratum_condition_1 (h_arg_190 : BoundaryIntersectionBounds.{u}) {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0) :
    (∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        ideal_stratum_condition T.ideal T.mult T.boundary (boundary_order_index T.ideal T.mult T.boundary) J C ∧
          ideal_sheaf_order_on T.ideal C = marked_ideal_order T.ideal T.mult T.boundary) ∧
      (∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        ideal_stratum_condition T.ideal T.mult T.boundary (boundary_order_index T.ideal T.mult T.boundary) J C →
          ideal_sheaf_order_on T.ideal C ≤ marked_ideal_order T.ideal T.mult T.boundary) ∧
      ((T.mult : ℕ∞) ≤ marked_ideal_order T.ideal T.mult T.boundary) ∧
      marked_ideal_order T.ideal T.mult T.boundary < ⊤ := by
  classical
  obtain ⟨J₁, C₁, h_loc_14556⟩ := exists_stratum_of_index_ne_zero T.ideal T.mult T.boundary h
  have hsub : {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
        ideal_stratum_condition T.ideal T.mult T.boundary (boundary_order_index T.ideal T.mult T.boundary) p.1 p.2} ⊆
      {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
        ∃ r : ℕ, ideal_stratum_condition T.ideal T.mult T.boundary r p.1 p.2} := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    exact ⟨boundary_order_index T.ideal T.mult T.boundary, hp⟩
  have hfin : {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      ideal_stratum_condition T.ideal T.mult T.boundary (boundary_order_index T.ideal T.mult T.boundary)
        p.1 p.2}.Finite :=
    (finite_ideal_strata h_arg_190 hT).subset hsub
  have eva_108 : {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      ideal_stratum_condition T.ideal T.mult T.boundary (boundary_order_index T.ideal T.mult T.boundary)
        p.1 p.2}.Nonempty := ⟨(J₁, C₁), h_loc_14556⟩
  obtain ⟨p₀, h_loc_12384, h_loc_23869⟩ :=
    Set.exists_max_image _
      (fun q : Finset (Fin T.boundary.length) × Set ↥T.scheme => ideal_sheaf_order_on T.ideal q.2) hfin eva_108
  have h_loc_22976 : ideal_stratum_condition T.ideal T.mult T.boundary (boundary_order_index T.ideal T.mult T.boundary)
      p₀.1 p₀.2 := h_loc_12384
  have hlo_102 : marked_ideal_order T.ideal T.mult T.boundary = ideal_sheaf_order_on T.ideal p₀.2 := by
    rw [boundary_order_index_finite]
    refine le_antisymm ?_ ?_
    · apply iSup_le
      intro J
      apply iSup_le
      intro C
      apply iSup_le
      intro hc
      exact h_loc_23869 (J, C) hc
    · exact le_iSup_of_le p₀.1 (le_iSup_of_le p₀.2 (le_iSup_of_le h_loc_22976 le_rfl))
  refine ⟨⟨p₀.1, p₀.2, h_loc_22976, hlo_102.symm⟩, ?_, ?_, ?_⟩
  · intro J C hc
    rw [hlo_102]
    exact h_loc_23869 (J, C) hc
  · rw [hlo_102]
    have hcomp := h_loc_22976
    unfold ideal_stratum_condition at hcomp
    exact hcomp.2.2
  · rw [hlo_102]
    exact boundary_order_lt_top h_arg_190 hT h_loc_22976

theorem exists_local_reconstruction (h_arg_190 : BoundaryIntersectionBounds.{u}) {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0) :
    ∃ J : Finset (Fin T.boundary.length), local_reconstruction_condition T.ideal T.mult T.boundary J := by
  obtain ⟨J, C, h_loc_7, h_loc_11950⟩ := (boundary_stratum_condition_1 h_arg_190 hT h).1
  refine ⟨J, ?_⟩
  unfold local_reconstruction_condition
  exact ⟨C, h_loc_7, h_loc_11950⟩

private theorem chart_indices_eq_set {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    boundary_complexity I m L =
      sSup {c : ℕ | ∃ J : Finset (Fin L.length), local_reconstruction_condition I m L J ∧ chart_index J = c} := rfl

private theorem card_eq_boundary_order_index {Y : Scheme.{u}} {I : Y.IdealSheafData}
    {m : ℕ} {L : List Y.IdealSheafData} {J : Finset (Fin L.length)} (blo_104 : local_reconstruction_condition I m L J) :
    J.card = boundary_order_index I m L := by
  unfold local_reconstruction_condition at blo_104
  obtain ⟨C, h_loc_7, -⟩ := blo_104
  unfold ideal_stratum_condition at h_loc_7
  exact h_loc_7.1

theorem selected_ideal_indices_spec (h_arg_190 : BoundaryIntersectionBounds.{u}) {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0) :
    local_reconstruction_condition T.ideal T.mult T.boundary (selected_ideal_indices T.ideal T.mult T.boundary) ∧
      ∀ J : Finset (Fin T.boundary.length), local_reconstruction_condition T.ideal T.mult T.boundary J →
        ¬ List.Lex (· < ·) (BlowupSequence.finset_indices J)
            (BlowupSequence.finset_indices (selected_ideal_indices T.ideal T.mult T.boundary)) := by
  classical
  obtain ⟨complex_block_matrix, h_loc_16021⟩ := exists_local_reconstruction h_arg_190 hT h
  have hbdd : BddAbove {c : ℕ | ∃ J : Finset (Fin T.boundary.length),
      local_reconstruction_condition T.ideal T.mult T.boundary J ∧ chart_index J = c} := by
    refine Set.Finite.bddAbove (Set.Finite.subset
      (Set.finite_range (fun J : Finset (Fin T.boundary.length) => chart_index J)) ?_)
    rintro c ⟨J, -, rfl⟩
    exact Set.mem_range_self J
  have eva_108 : {c : ℕ | ∃ J : Finset (Fin T.boundary.length),
      local_reconstruction_condition T.ideal T.mult T.boundary J ∧ chart_index J = c}.Nonempty :=
    ⟨chart_index complex_block_matrix, ⟨complex_block_matrix, h_loc_16021, rfl⟩⟩
  have hex : ∃ J : Finset (Fin T.boundary.length),
      local_reconstruction_condition T.ideal T.mult T.boundary J ∧
        chart_index J = boundary_complexity T.ideal T.mult T.boundary := by
    have hmem : boundary_complexity T.ideal T.mult T.boundary ∈
        {c : ℕ | ∃ J : Finset (Fin T.boundary.length),
          local_reconstruction_condition T.ideal T.mult T.boundary J ∧ chart_index J = c} := by
      rw [chart_indices_eq_set]
      exact Nat.sSup_mem eva_108 hbdd
    exact hmem
  have h_loc_14003 : local_reconstruction_condition T.ideal T.mult T.boundary (selected_ideal_indices T.ideal T.mult T.boundary) ∧
      chart_index (selected_ideal_indices T.ideal T.mult T.boundary)
        = boundary_complexity T.ideal T.mult T.boundary := by
    unfold selected_ideal_indices
    rw [dif_pos hex]
    exact hex.choose_spec
  refine ⟨h_loc_14003.1, ?_⟩
  intro J blo_104 h_loc_9437
  have hcard : J.card = (selected_ideal_indices T.ideal T.mult T.boundary).card := by
    rw [card_eq_boundary_order_index blo_104, card_eq_boundary_order_index h_loc_14003.1]
  have hlt : chart_index (selected_ideal_indices T.ideal T.mult T.boundary) < chart_index J :=
    (BlowupSequence.lex_iff_indices_lex J (selected_ideal_indices T.ideal T.mult T.boundary) hcard).2
      h_loc_9437
  have hle : chart_index J ≤ chart_index (selected_ideal_indices T.ideal T.mult T.boundary) := by
    rw [h_loc_14003.2, chart_indices_eq_set]
    exact le_csSup hbdd ⟨J, blo_104, rfl⟩
  exact absurd hlt (not_lt.2 hle)

theorem selected_indices_card_eq_boundary_index (h_arg_190 : BoundaryIntersectionBounds.{u}) {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0) :
    (selected_ideal_indices T.ideal T.mult T.boundary).card = boundary_order_index T.ideal T.mult T.boundary := by
  have h_loc_2824 := (selected_ideal_indices_spec h_arg_190 hT h).1
  unfold local_reconstruction_condition at h_loc_2824
  obtain ⟨C, h_loc_7⟩ := h_loc_2824
  unfold ideal_stratum_condition at h_loc_7
  tauto

theorem combined_ideal_top_of_index_zero {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (h : boundary_order_index I m L = 0) : combine_ideal_sheaves_1 I m L = ⊤ := by
  unfold combine_ideal_sheaves_1
  simp [h]

def ideal_strata {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : Set (Set ↥Y) :=
  {C : Set ↥Y |
    ideal_stratum_condition I m L (boundary_order_index I m L) (selected_ideal_indices I m L) C ∧
      ideal_sheaf_order_on I C = marked_ideal_order I m L}

theorem selected_stratum_order_eq {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (C : Set ↥Y) :
    C ∈ ideal_strata I m L ↔
      ideal_stratum_condition I m L (boundary_order_index I m L) (selected_ideal_indices I m L) C ∧
        ideal_sheaf_order_on I C = marked_ideal_order I m L :=
  Iff.rfl

theorem locus_subset_selected_projections {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    ideal_strata I m L ⊆ exists_independent_linear_projections L (selected_ideal_indices I m L) := by
  intro C hC
  exact stratum_mem_of_condition I m L (boundary_order_index I m L) (selected_ideal_indices I m L) C
    ((selected_stratum_order_eq I m L C).1 hC).1

theorem selected_subscheme_support_preimage (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}} (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T) :
    IsOpen (⇑(indexed_ideal_product T.boundary (selected_ideal_indices T.ideal T.mult T.boundary)).subschemeι ⁻¹'
      ⋃₀ ideal_strata T.ideal T.mult T.boundary) :=
  h_arg_190.gap_basis_conclusion T hT.valid _ _
    (locus_subset_selected_projections T.ideal T.mult T.boundary)

theorem ideal_locus_eq_sunion {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    boundary_center_locus I m L = ⋃₀ ideal_strata I m L := by
  ext x
  simp [boundary_center_locus, ideal_strata, Set.mem_sUnion]

theorem is_open_boundary_preimage (h_arg_190 : BoundaryIntersectionBounds.{u}) {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T) :
    IsOpen (⇑(indexed_ideal_product T.boundary (selected_ideal_indices T.ideal T.mult T.boundary)).subschemeι ⁻¹'
      boundary_center_locus T.ideal T.mult T.boundary) := by
  rw [ideal_locus_eq_sunion]
  exact selected_subscheme_support_preimage h_arg_190 hT

private theorem boundary_union_preimage_open {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (𝒞 : Set (Set ↥Y))
    (S : Set ↥(indexed_ideal_product L J).subscheme)
    (h_loc_5482 : S = ⇑(indexed_ideal_product L J).subschemeι ⁻¹' ⋃₀ 𝒞)
    (hS : IsOpen S) (pri_108 : IsOpen (⇑(indexed_ideal_product L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    ideal_of_open_image (indexed_ideal_product L J).subschemeι S hS = boundary_open_ideal L J 𝒞 pri_108 := by
  subst h_loc_5482
  rfl

theorem combined_ideal_eq_selected_boundary (h_arg_190 : BoundaryIntersectionBounds.{u}) {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0) :
    combine_ideal_sheaves_1 T.ideal T.mult T.boundary =
      boundary_open_ideal T.boundary (selected_ideal_indices T.ideal T.mult T.boundary)
        (ideal_strata T.ideal T.mult T.boundary)
        (selected_subscheme_support_preimage h_arg_190 hT) := by
  have hc : boundary_order_index T.ideal T.mult T.boundary ≠ 0 ∧
      IsOpen (⇑(indexed_ideal_product T.boundary (selected_ideal_indices T.ideal T.mult T.boundary)).subschemeι ⁻¹'
        boundary_center_locus T.ideal T.mult T.boundary) :=
    ⟨h, is_open_boundary_preimage h_arg_190 hT⟩
  unfold combine_ideal_sheaves_1
  rw [dif_pos hc]
  exact boundary_union_preimage_open T.boundary (selected_ideal_indices T.ideal T.mult T.boundary)
    (ideal_strata T.ideal T.mult T.boundary) _
    (by rw [ideal_locus_eq_sunion]) _ _

theorem support_eq_boundary_locus (h_arg_190 : BoundaryIntersectionBounds.{u}) {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0) :
    (↑(combine_ideal_sheaves_1 T.ideal T.mult T.boundary).support : Set ↥T.scheme) =
      boundary_center_locus T.ideal T.mult T.boundary := by
  rw [ideal_locus_eq_sunion T.ideal T.mult T.boundary,
    combined_ideal_eq_selected_boundary h_arg_190 hT h]
  exact h_arg_190.gap_basis_hypothesis T hT.valid _ _
    (locus_subset_selected_projections T.ideal T.mult T.boundary) _

theorem locus_nonempty_of_invariant_ne_zero (h_arg_190 : BoundaryIntersectionBounds.{u}) {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0) :
    (boundary_center_locus T.ideal T.mult T.boundary).Nonempty := by
  have h_loc_2824 := (selected_ideal_indices_spec h_arg_190 hT h).1
  unfold local_reconstruction_condition at h_loc_2824
  obtain ⟨C, h_loc_7, h_loc_11950⟩ := h_loc_2824
  have hmem : C ∈ ideal_strata T.ideal T.mult T.boundary :=
    (selected_stratum_order_eq T.ideal T.mult T.boundary C).2 ⟨h_loc_7, h_loc_11950⟩
  have hC : C ∈ exists_independent_linear_projections T.boundary (selected_ideal_indices T.ideal T.mult T.boundary) :=
    stratum_mem_of_condition T.ideal T.mult T.boundary
      (boundary_order_index T.ideal T.mult T.boundary) (selected_ideal_indices T.ideal T.mult T.boundary) C h_loc_7
  obtain ⟨x, hx⟩ := (is_irreducible_of_mem_stratum_components hC).1
  refine ⟨x, ?_⟩
  rw [ideal_locus_eq_sunion T.ideal T.mult T.boundary]
  exact Set.mem_sUnion.2 ⟨C, hmem, hx⟩

theorem combined_ideal_ne_top (h_arg_190 : BoundaryIntersectionBounds.{u}) {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0) :
    combine_ideal_sheaves_1 T.ideal T.mult T.boundary ≠ ⊤ := by
  intro htop
  obtain ⟨x, hx⟩ := locus_nonempty_of_invariant_ne_zero h_arg_190 hT h
  have hsupp := support_eq_boundary_locus h_arg_190 hT h
  have h_loc_23743 : x ∈ (↑(combine_ideal_sheaves_1 T.ideal T.mult T.boundary).support : Set ↥T.scheme) := by
    rw [hsupp]
    exact hx
  have hx2 : x ∈ (combine_ideal_sheaves_1 T.ideal T.mult T.boundary).support := h_loc_23743
  rw [mem_support_iff_stalk_ne_top, htop, ideal_sheaf_stalk_top] at hx2
  exact hx2 rfl

theorem boundary_intersection_subscheme (h_arg_190 : BoundaryIntersectionBounds.{u}) {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0) :
    AlgebraicGeometry.Smooth
      ((combine_ideal_sheaves_1 T.ideal T.mult T.boundary).subschemeι ≫ T.structure_morphism_to_spec) := by
  rw [combined_ideal_eq_selected_boundary h_arg_190 hT h]
  exact h_arg_190.smooth_boundary_strata T hT.valid _ _
    (locus_subset_selected_projections T.ideal T.mult T.boundary) _

theorem combined_ideal_resolution (h_arg_190 : BoundaryIntersectionBounds.{u}) {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0) :
    boundary_resolution_condition T.structure_morphism_to_spec (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary := by
  rw [combined_ideal_eq_selected_boundary h_arg_190 hT h]
  exact h_arg_190.boundary_open_subscheme_property T hT.valid _ _
    (locus_subset_selected_projections T.ideal T.mult T.boundary) _

theorem combined_support_subset_order_locus (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}} (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0) :
    (↑(combine_ideal_sheaves_1 T.ideal T.mult T.boundary).support : Set ↥T.scheme) ⊆
      order_at_least_locus T.ideal T.mult := by
  rw [support_eq_boundary_locus h_arg_190 hT h,
    ideal_locus_eq_sunion T.ideal T.mult T.boundary]
  rintro x ⟨C, hC, hxC⟩
  have h_loc_7 : ideal_stratum_condition T.ideal T.mult T.boundary (boundary_order_index T.ideal T.mult T.boundary)
      (selected_ideal_indices T.ideal T.mult T.boundary) C :=
    ((selected_stratum_order_eq T.ideal T.mult T.boundary C).1 hC).1
  have hmem : C ∈ exists_independent_linear_projections T.boundary (selected_ideal_indices T.ideal T.mult T.boundary) :=
    stratum_mem_of_condition T.ideal T.mult T.boundary
      (boundary_order_index T.ideal T.mult T.boundary) (selected_ideal_indices T.ideal T.mult T.boundary) C h_loc_7
  have h_loc_11950 : (T.mult : ℕ∞) ≤ ideal_sheaf_order_on T.ideal C := by
    have hcomp := h_loc_7
    unfold ideal_stratum_condition at hcomp
    exact hcomp.2.2
  exact subset_order_locus_of_le_order hT.valid hmem T.mult h_loc_11950 hxC

theorem center_support_subset_boundary (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}} (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0) :
    (↑(combine_ideal_sheaves_1 T.ideal T.mult T.boundary).support : Set ↥T.scheme) ⊆
      ⋃ D ∈ T.boundary, (↑D.support : Set ↥T.scheme) := by
  rw [support_eq_boundary_locus h_arg_190 hT h,
    ideal_locus_eq_sunion T.ideal T.mult T.boundary]
  intro x hx
  obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.1 hx
  have h_loc_24457 : C ∈ exists_independent_linear_projections T.boundary (selected_ideal_indices T.ideal T.mult T.boundary) :=
    locus_subset_selected_projections T.ideal T.mult T.boundary hC
  have hcard : (selected_ideal_indices T.ideal T.mult T.boundary).card =
      boundary_order_index T.ideal T.mult T.boundary := selected_indices_card_eq_boundary_index h_arg_190 hT h
  have eva_108 : (selected_ideal_indices T.ideal T.mult T.boundary).Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Nat.pos_of_ne_zero h
  obtain ⟨j, hj⟩ := eva_108
  have hsub : C ⊆ (↑(T.boundary.get j).support : Set ↥T.scheme) :=
    (stratum_subset_boundary_support h_arg_190 hT h_loc_24457 j).2 hj
  have h_mem_2354 : T.boundary.get j ∈ T.boundary := by simp
  exact Set.mem_iUnion₂.2 ⟨T.boundary.get j, h_mem_2354, hsub hxC⟩

theorem combined_ideal_comap_property (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}} (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0) :
    ∃ J : (exists_extended_bound_model (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)).IdealSheafData,
      ((combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap
            (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))) ^ T.mult * J =
        T.ideal.comap (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)) := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := hT.valid.smooth
  have : AlgebraicGeometry.IsNoetherian T.scheme := hT.valid.is_noetherian_of_ideal_morphism
  have : AlgebraicGeometry.IsNoetherian (exists_extended_bound_model (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)) :=
    noetherian_of_ideal_morphism (exists_extended_bound_model.projection_ideal_compatible (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))
  have hle : T.ideal ≤ combine_ideal_sheaves_1 T.ideal T.mult T.boundary ^ T.mult :=
    ideal_boundary_of_smooth_center T.structure_morphism_to_spec (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.ideal T.boundary
      (combined_ideal_resolution h_arg_190 hT h) T.mult (combined_support_subset_order_locus h_arg_190 hT h)
  obtain ⟨J, blo_104, -⟩ :=
    exists_unique_ideal_transform
      (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))
      (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.ideal T.mult
      (exists_extended_bound_model.projection_ideal_compatible (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)) hle
  exact ⟨J, blo_104⟩

theorem center_properties_of_index_ne_zero (h_arg_190 : BoundaryIntersectionBounds.{u}) {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0) :
    combine_ideal_sheaves_1 T.ideal T.mult T.boundary ≠ ⊤ ∧
      AlgebraicGeometry.Smooth
        ((combine_ideal_sheaves_1 T.ideal T.mult T.boundary).subschemeι ≫ T.structure_morphism_to_spec) ∧
      boundary_resolution_condition T.structure_morphism_to_spec (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary ∧
      (↑(combine_ideal_sheaves_1 T.ideal T.mult T.boundary).support : Set ↥T.scheme) ⊆
        order_at_least_locus T.ideal T.mult ∧
      (∃ J : (exists_extended_bound_model (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)).IdealSheafData,
        ((combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap
              (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))) ^ T.mult * J =
          T.ideal.comap (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))) :=
  ⟨combined_ideal_ne_top h_arg_190 hT h, boundary_intersection_subscheme h_arg_190 hT h, combined_ideal_resolution h_arg_190 hT h,
    combined_support_subset_order_locus h_arg_190 hT h,
    combined_ideal_comap_property h_arg_190 hT h⟩

theorem exists_component_containing_point {Y : Scheme.{u}} (S : Set ↥Y) (x : ↥Y) (hx : x ∈ S) :
    ∃ C : Set ↥Y, x ∈ C ∧ scheme_subset_condition C S := by
  have h_loc_13305 : IsPreirreducible ({(⟨x, hx⟩ : ↥S)} : Set ↥S) := by
    intro u v _ _ hu wed_100
    obtain ⟨p, hp, hpu⟩ := hu
    obtain ⟨q, hq, hqv⟩ := wed_100
    rw [Set.mem_singleton_iff] at hp hq
    subst hp
    subst hq
    exact ⟨(⟨x, hx⟩ : ↥S), rfl, hpu, hqv⟩
  obtain ⟨t, ht, polynomial_criterion_of_level_bounds, hmax⟩ := exists_preirreducible ({(⟨x, hx⟩ : ↥S)} : Set ↥S) h_loc_13305
  have hxt : (⟨x, hx⟩ : ↥S) ∈ t := polynomial_criterion_of_level_bounds (Set.mem_singleton_iff.2 rfl)
  have hxim : x ∈ Subtype.val '' t := ⟨(⟨x, hx⟩ : ↥S), hxt, rfl⟩
  have h_subset_117 : Subtype.val '' t ⊆ S := by
    rintro y ⟨p, -, rfl⟩
    exact p.2
  have hpre : IsPreirreducible (Subtype.val '' t) := by
    intro u v hu wed_100 hu' hv'
    obtain ⟨p, h_arg_12947, hpu⟩ := hu'
    obtain ⟨q, h_arg_13296, hqv⟩ := hv'
    obtain ⟨p', h_arg_3419, h_arg_7312⟩ := h_arg_12947
    obtain ⟨q', h_arg_3463, h_loc_23818⟩ := h_arg_13296
    have h_mem_313 : p' ∈ Subtype.val ⁻¹' u := by
      rw [Set.mem_preimage, h_arg_7312]
      exact hpu
    have h_loc_13250 : q' ∈ Subtype.val ⁻¹' v := by
      rw [Set.mem_preimage, h_loc_23818]
      exact hqv
    obtain ⟨r, exists_log_height_bound_of_monic, h_loc_16199, hrv⟩ :=
      ht (Subtype.val ⁻¹' u) (Subtype.val ⁻¹' v) (hu.preimage continuous_subtype_val)
        (wed_100.preimage continuous_subtype_val) ⟨p', h_arg_3419, h_mem_313⟩ ⟨q', h_arg_3463, h_loc_13250⟩
    exact ⟨(r : ↥Y), ⟨r, exists_log_height_bound_of_monic, rfl⟩, h_loc_16199, hrv⟩
  have hirr : IsIrreducible (Subtype.val '' t) := ⟨⟨x, hxim⟩, hpre⟩
  have h_loc_24941 : ∀ C' : Set ↥Y, IsIrreducible C' → Subtype.val '' t ⊆ C' → C' ⊆ S →
      C' = Subtype.val '' t := by
    intro C' hC' hle h_arg_6628
    have h_loc_17372 : IsPreirreducible (Subtype.val ⁻¹' C' : Set ↥S) := by
      intro u v hu wed_100 hu' hv'
      obtain ⟨u₀, h_mem_1062, h_arg_1574⟩ : ∃ u₀ : Set ↥Y, IsOpen u₀ ∧ Subtype.val ⁻¹' u₀ = u :=
        isOpen_induced_iff.1 hu
      obtain ⟨v₀, hv₀, h_arg_8275⟩ : ∃ v₀ : Set ↥Y, IsOpen v₀ ∧ Subtype.val ⁻¹' v₀ = v :=
        isOpen_induced_iff.1 wed_100
      subst h_arg_1574
      subst h_arg_8275
      obtain ⟨p, hp, hpu⟩ := hu'
      obtain ⟨q, hq, hqv⟩ := hv'
      obtain ⟨y, h_arg_13353, h_loc_99, hyv⟩ :=
        hC'.2 u₀ v₀ h_mem_1062 hv₀ ⟨(p : ↥Y), hp, hpu⟩ ⟨(q : ↥Y), hq, hqv⟩
      exact ⟨(⟨y, h_arg_6628 h_arg_13353⟩ : ↥S), h_arg_13353, h_loc_99, hyv⟩
    have h_subset_109 : t ⊆ Subtype.val ⁻¹' C' := fun p hp => hle ⟨p, hp, rfl⟩
    have hlo_102 : Subtype.val ⁻¹' C' = t := hmax _ h_loc_17372 h_subset_109
    refine Set.Subset.antisymm ?_ hle
    intro y hy
    refine ⟨(⟨y, h_arg_6628 hy⟩ : ↥S), ?_, rfl⟩
    rw [← hlo_102]
    exact hy
  refine ⟨Subtype.val '' t, hxim, ?_⟩
  show IsIrreducible (Subtype.val '' t) ∧ Subtype.val '' t ⊆ S ∧
    ∀ C' : Set ↥Y, IsIrreducible C' → Subtype.val '' t ⊆ C' → C' ⊆ S → C' = Subtype.val '' t
  exact ⟨hirr, h_subset_117, h_loc_24941⟩

theorem exists_boundary_component {Y : Scheme.{u}}
    (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) (x : ↥Y)
    (hx : x ∈ (↑(indexed_ideal_product L J).support : Set ↥Y)) :
    ∃ C : Set ↥Y, x ∈ C ∧ C ∈ exists_independent_linear_projections L J := by
  obtain ⟨C, hxC, hcomp⟩ :=
    exists_component_containing_point (↑(indexed_ideal_product L J).support : Set ↥Y) x hx
  exact ⟨C, hxC, (independent_projections_iff_support L J C).2 hcomp⟩

theorem order_locus_empty_of_invariant_zero (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}} (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary = 0) :
    order_at_least_locus T.ideal T.mult = (∅ : Set ↥T.scheme) := by
  classical
  by_contra eva_108
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 eva_108
  obtain ⟨U, hxU, a, h_monic_17⟩ := hT.boundary_condition_of_order x hx
  have h_loc_2456 : 1 ≤ T.mult := hT.valid.one_le_mult
  have h_le_4818 : (T.mult : ℕ∞) ≤ ideal_order_at T.ideal x := (mem_order_at_least_locus _ _ _).1 hx
  have h_loc_11950 : ideal_order_at T.ideal x
      = ((∑ j ∈ active_ideal_indices T.boundary x, a j : ℕ) : ℕ∞) :=
    local_monomial_stratum h_arg_190 hT x U hxU a h_monic_17
  have h_loc_4412 : (active_ideal_indices T.boundary x).Nonempty := by
    rcases Finset.eq_empty_or_nonempty (active_ideal_indices T.boundary x) with he | hne'
    · exfalso
      rw [he, Finset.sum_empty] at h_loc_11950
      rw [h_loc_11950] at h_le_4818
      have hm0 : T.mult ≤ 0 := by exact_mod_cast h_le_4818
      omega
    · exact hne'
  have h_mem_1123 : x ∈ (↑(indexed_ideal_product T.boundary (active_ideal_indices T.boundary x)).support :
      Set ↥T.scheme) :=
    mem_support_indexed_product T.boundary (active_ideal_indices T.boundary x) x
      fun j hj => (mem_boundary_indices T.boundary x j).1 hj
  obtain ⟨C, hxC, hcomp⟩ :=
    exists_component_containing_point
      (↑(indexed_ideal_product T.boundary (active_ideal_indices T.boundary x)).support : Set ↥T.scheme) x h_mem_1123
  have h_mem_1238 : C ∈ exists_independent_linear_projections T.boundary (active_ideal_indices T.boundary x) :=
    (independent_projections_iff_support T.boundary (active_ideal_indices T.boundary x) C).2 hcomp
  have h_loc_12316 : ideal_sheaf_order_on T.ideal C
      = ((∑ j ∈ active_ideal_indices T.boundary x, a j : ℕ) : ℕ∞) :=
    boundary_component_local_property h_arg_190 hT h_mem_1238 hxC U hxU a h_monic_17
  have h_loc_5671 : (T.mult : ℕ∞) ≤ ideal_sheaf_order_on T.ideal C := by
    rw [h_loc_12316, ← h_loc_11950]
    exact h_le_4818
  have h_loc_7 : ideal_stratum_condition T.ideal T.mult T.boundary
      (active_ideal_indices T.boundary x).card (active_ideal_indices T.boundary x) C := by
    unfold ideal_stratum_condition
    refine ⟨?_, ?_, ?_⟩
    · rfl
    · assumption
    · assumption
  have h_mem_438 : ¬ ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      ideal_stratum_condition T.ideal T.mult T.boundary r J C := (maximal_stratum_condition _ _ _).1 h
  have hcard : 1 ≤ (active_ideal_indices T.boundary x).card := by
    have hpos := Finset.card_pos.2 h_loc_4412
    omega
  exact h_mem_438 ⟨(active_ideal_indices T.boundary x).card, hcard,
    active_ideal_indices T.boundary x, C, h_loc_7⟩

theorem boundary_index_zero_of_empty_locus {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (h : order_at_least_locus T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    boundary_order_index T.ideal T.mult T.boundary = 0 := by
  rw [maximal_stratum_condition]
  rintro ⟨r, hr, J, C, h_loc_7⟩
  have hC : C ∈ exists_independent_linear_projections T.boundary J := by
    unfold ideal_stratum_condition at h_loc_7
    tauto
  have h_loc_11950 : (T.mult : ℕ∞) ≤ ideal_sheaf_order_on T.ideal C := by
    unfold ideal_stratum_condition at h_loc_7
    exact h_loc_7.2.2
  have hsub : C ⊆ order_at_least_locus T.ideal T.mult :=
    subset_order_locus_of_le_order hT hC T.mult h_loc_11950
  obtain ⟨x, hx⟩ := (is_irreducible_of_mem_stratum_components hC).1
  rw [h] at hsub
  exact (Set.mem_empty_iff_false x).mp (hsub hx)

def boundary_order_strata {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : Set (Finset (Fin L.length) × Set ↥Y) :=
  {p : Finset (Fin L.length) × Set ↥Y |
    ideal_stratum_condition I m L (boundary_order_index I m L) p.1 p.2 ∧ ideal_sheaf_order_on I p.2 = marked_ideal_order I m L}

theorem exists_stratum_attaining_marked_order {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (p : Finset (Fin L.length) × Set ↥Y) :
    p ∈ boundary_order_strata I m L ↔
      ideal_stratum_condition I m L (boundary_order_index I m L) p.1 p.2 ∧ ideal_sheaf_order_on I p.2 = marked_ideal_order I m L :=
  Iff.rfl

theorem finite_boundary_strata_1 (h_arg_190 : BoundaryIntersectionBounds.{u}) {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T) :
    (boundary_order_strata T.ideal T.mult T.boundary).Finite := by
  refine (finite_ideal_strata h_arg_190 hT).subset ?_
  rintro ⟨J, C⟩ ⟨h_loc_7, -⟩
  exact ⟨boundary_order_index T.ideal T.mult T.boundary, h_loc_7⟩

theorem finite_gap_basis_locus (h_arg_190 : BoundaryIntersectionBounds.{u}) {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T) :
    (ideal_strata T.ideal T.mult T.boundary).Finite :=
  (h_arg_190.finite_boundary_strata T hT.valid (selected_ideal_indices T.ideal T.mult T.boundary)).subset
    (locus_subset_selected_projections T.ideal T.mult T.boundary)

end SchemeGeometry_7

end
