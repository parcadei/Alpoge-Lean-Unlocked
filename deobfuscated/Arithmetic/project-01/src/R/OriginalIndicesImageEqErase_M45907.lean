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
import R.IsIrreducibleOfMemStratumComponents_M24460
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

def replace_scheme_and_ideal (T : SchemeOverField.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) : SchemeOverField.{u} where
  base := T.base
  instField := inferInstance
  scheme := X'
  structure_morphism_to_spec := q
  ideal := I'
  mult := T.mult
  boundary := transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary

theorem transform_base_2 (T : SchemeOverField.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (replace_scheme_and_ideal T π q I').base = T.base := rfl

@[simp] theorem transform_scheme_1 (T : SchemeOverField.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (replace_scheme_and_ideal T π q I').scheme = X' := rfl

theorem transform_structure_morphism (T : SchemeOverField.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (replace_scheme_and_ideal T π q I').structure_morphism_to_spec = q := rfl

@[simp] theorem transform_ideal (T : SchemeOverField.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (replace_scheme_and_ideal T π q I').ideal = I' := rfl

@[simp] theorem transform_mult (T : SchemeOverField.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (replace_scheme_and_ideal T π q I').mult = T.mult := rfl

@[simp] theorem boundary_transform_formula (T : SchemeOverField.{u}) {X' : Scheme.{u}}
    (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (replace_scheme_and_ideal T π q I').boundary =
      transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary := rfl

theorem boundary_transform_intersection (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}} (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (hπ : ideal_morphism_condition π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (x' : ↥X')
    (hx' : x' ∉ (pullback_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)).support) :
    ideal_order_at I' x' = ideal_order_at T.ideal (π x') := by
  have hE : pullback_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
      = (combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap π := by
    rw [ideal_sheaf_pullback_eq_comap]
  have hx2 : x' ∉ ((combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap π).support := by
    rw [← hE]
    exact hx'
  have htop : ideal_sheaf_stalk ((combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap π) x' = ⊤ := by
    by_contra eva_108
    exact hx2 ((mem_support_iff_stalk_ne_top _ _).2 eva_108)
  have hst : ideal_sheaf_stalk (T.ideal.comap π) x' = ideal_sheaf_stalk I' x' := by
    rw [← hI', ideal_sheaf_stalk_mul, ideal_stalk_pow, htop, ← Ideal.one_eq_top, one_pow, one_mul]
  exact (order_eq_of_stalk_eq hst).symm.trans
    (h_arg_190.local_construction_eq T hT.valid X' π
      (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) hπ x' hx' T.ideal)

theorem boundary_pullback_intersection (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}} (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (_h : boundary_order_index T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (hπ : ideal_morphism_condition π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    {J : Finset (Fin T.boundary.length)} {C' : Set ↥X'}
    (hC' : C' ∈ exists_independent_linear_projections
      (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)
      (J.image (transformed_boundary_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)))
    (hoff : (is_irreducible_of_mem_stratum_components hC').genericPoint ∉
      (pullback_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)).support) :
    ideal_sheaf_order_on I' C' = ideal_sheaf_order_on T.ideal (⇑π '' C') := by
  have hgen : IsGenericPoint (is_irreducible_of_mem_stratum_components hC').genericPoint C' :=
    stratum_generic_point hC'
  have h_irred_38 : IsIrreducible (⇑π '' C') :=
    (is_irreducible_of_mem_stratum_components hC').image _ π.continuous.continuousOn
  have h_loc_21197 : closure (⇑π '' C')
      = closure ({π (is_irreducible_of_mem_stratum_components hC').genericPoint} : Set ↥T.scheme) :=
    generic_point_closure_condition (f := ⇑π) π.continuous hgen
  have h2 : ideal_sheaf_order_on T.ideal (⇑π '' C')
      = ideal_order_at T.ideal (π (is_irreducible_of_mem_stratum_components hC').genericPoint) := by
    rw [order_on_eq_generic_order T.ideal h_irred_38]
    have h3 : closure ({h_irred_38.genericPoint} : Set ↥T.scheme)
        = closure ({π (is_irreducible_of_mem_stratum_components hC').genericPoint} : Set ↥T.scheme) := by
      rw [← h_loc_21197]
      simp
    rw [(inseparable_iff_closure_eq.mpr h3).eq]
  rw [order_eq_order_at_generic_point I' hC', h2]
  exact boundary_transform_intersection h_arg_190 hT π hπ I' hI' _ hoff

private theorem get_transformed_boundary {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (j : Fin L.length) :
    (transform_ideal_list_1 π Z L).get (transformed_boundary_index π Z L j) = transform_ideal_sheaf π Z (L.get j) := by
  have hlt : ((transformed_boundary_index π Z L j : Fin (transform_ideal_list_1 π Z L).length) : ℕ)
      < (L.map (transform_ideal_sheaf π Z)).length := by
    rw [transformed_boundary_index_val]
    simp
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_left hlt]
  exact List.getElem_map _

private theorem get_exceptional_ideal {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) :
    (transform_ideal_list_1 π Z L).get (transformed_list_index π Z L) = pullback_ideal_sheaf π Z := by
  have has_independent_restrictions : (L.map (transform_ideal_sheaf π Z)).length
      ≤ ((transformed_list_index π Z L : Fin (transform_ideal_list_1 π Z L).length) : ℕ) := by
    rw [exceptional_index_val]
    simp
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_right has_independent_restrictions]
  simp [exceptional_index_val]

private theorem transformed_boundary_index_injective {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : Function.Injective (transformed_boundary_index π Z L) := by
  intro i j hij
  have wed_100 : ((transformed_boundary_index π Z L i : Fin (transform_ideal_list_1 π Z L).length) : ℕ)
      = ((transformed_boundary_index π Z L j : Fin (transform_ideal_list_1 π Z L).length) : ℕ) := by rw [hij]
  rw [transformed_boundary_index_val, transformed_boundary_index_val] at wed_100
  exact Fin.val_injective wed_100

private theorem transformed_boundary_index_cases {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (i : Fin (transform_ideal_list_1 π Z L).length) :
    i = transformed_list_index π Z L ∨ ∃ j : Fin L.length, transformed_boundary_index π Z L j = i := by
  have hlen := transform_ideal_list_length π Z L
  have hi : (i : ℕ) < (transform_ideal_list_1 π Z L).length := i.isLt
  have hlt : (i : ℕ) < L.length + 1 := by omega
  rcases Nat.lt_or_ge (i : ℕ) L.length with hj | hj
  · exact Or.inr ⟨⟨(i : ℕ), hj⟩, Fin.val_injective (by rw [transformed_boundary_index_val])⟩
  · refine Or.inl (Fin.val_injective ?_)
    rw [exceptional_index_val]
    omega

private theorem original_indices_image_eq_erase {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (transform_ideal_list_1 π Z L).length))
    (hnew : transformed_list_index π Z L ∉ J') :
    (original_ideal_indices π Z L J').image (transformed_boundary_index π Z L) = J' := by
  classical
  ext i
  simp only [Finset.mem_image, mem_original_indices_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro hi
    rcases transformed_boundary_index_cases π Z L i with rfl | ⟨j, rfl⟩
    · exact absurd hi hnew
    · exact ⟨j, hi, rfl⟩

private theorem card_original_indices_of_not_mem {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (transform_ideal_list_1 π Z L).length)) (hnew : transformed_list_index π Z L ∉ J') :
    (original_ideal_indices π Z L J').card = J'.card := by
  classical
  have h1 := Finset.card_image_of_injective (original_ideal_indices π Z L J') (transformed_boundary_index_injective π Z L)
  rw [original_indices_image_eq_erase π Z L J' hnew] at h1
  exact h1.symm

private theorem card_original_indices_of_mem {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (transform_ideal_list_1 π Z L).length)) (hnew : transformed_list_index π Z L ∈ J') :
    (original_ideal_indices π Z L J').card + 1 = J'.card := by
  classical
  have h_loc_2541 : (original_ideal_indices π Z L J').image (transformed_boundary_index π Z L) = J'.erase (transformed_list_index π Z L) := by
    ext i
    simp only [Finset.mem_image, mem_original_indices_iff, Finset.mem_erase]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, hj⟩
      intro hc
      have com_102 : ((transformed_boundary_index π Z L j : Fin (transform_ideal_list_1 π Z L).length) : ℕ)
          = ((transformed_list_index π Z L : Fin (transform_ideal_list_1 π Z L).length) : ℕ) := by rw [hc]
      rw [transformed_boundary_index_val, exceptional_index_val] at com_102
      exact absurd com_102 (Nat.ne_of_lt j.isLt)
    · rintro ⟨eva_108, hi⟩
      rcases transformed_boundary_index_cases π Z L i with rfl | ⟨j, rfl⟩
      · exact absurd rfl eva_108
      · exact ⟨j, hi, rfl⟩
  have h1 := Finset.card_image_of_injective (original_ideal_indices π Z L J') (transformed_boundary_index_injective π Z L)
  rw [h_loc_2541, Finset.card_erase_of_mem hnew] at h1
  have h2 : 1 ≤ J'.card := Finset.card_pos.2 ⟨_, hnew⟩
  omega

private theorem smooth_pullback_scheme_data (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}} (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hq : AlgebraicGeometry.Smooth q)
    (hπ : ideal_morphism_condition π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))
    (i : Fin T.boundary.length) (x' : ↥X') :
    ∃ ε : ℕ, (ε = 0 ∨ ε = 1) ∧
      (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
        ((↑(combine_ideal_sheaves_1 T.ideal T.mult T.boundary).support : Set ↥T.scheme) ∩
            (V : Set ↥T.scheme)) ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme)) ∧
      ideal_order_at ((T.boundary.get i).comap π) x'
        = ideal_order_at (transform_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
            (T.boundary.get i)) x'
          + (ε : ℕ∞) *
            ideal_order_at (pullback_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)) x' := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hq
  have h_mem_2201 : T.boundary.get i ∈ T.boundary := by simp
  obtain ⟨U', ε, h_arg_8006, h_arg_10480, h_arg_5756, h_le_5527⟩ :=
    h_arg_190.normalized_gap_basis_condition T hT.valid (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
      (boundary_intersection_subscheme h_arg_190 hT h) (combined_ideal_resolution h_arg_190 hT h) X' π hπ
      (T.boundary.get i) h_mem_2201 x'
  refine ⟨ε, h_arg_10480, h_arg_5756, ?_⟩
  have : AlgebraicGeometry.Smooth U'.ι := inferInstance
  have : AlgebraicGeometry.Smooth (U'.ι ≫ q) := inferInstance
  have e1 : ideal_order_at (((T.boundary.get i).comap π).comap U'.ι) ⟨x', h_arg_8006⟩
      = ideal_order_at ((T.boundary.get i).comap π) x' :=
    ideal_order_at_smooth_comap T.base q U'.ι ((T.boundary.get i).comap π) ⟨x', h_arg_8006⟩
  have e2 : ideal_order_at ((transform_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
        (T.boundary.get i)).comap U'.ι) ⟨x', h_arg_8006⟩
      = ideal_order_at (transform_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
          (T.boundary.get i)) x' :=
    ideal_order_at_smooth_comap T.base q U'.ι
      (transform_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) (T.boundary.get i))
      ⟨x', h_arg_8006⟩
  have spe_100 : ideal_order_at ((pullback_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)).comap U'.ι)
        ⟨x', h_arg_8006⟩
      = ideal_order_at (pullback_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)) x' :=
    ideal_order_at_smooth_comap T.base q U'.ι
      (pullback_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)) ⟨x', h_arg_8006⟩
  have hmul := ideal_order_mul T.base (U'.ι ≫ q)
      ((transform_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
        (T.boundary.get i)).comap U'.ι)
      (((pullback_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)).comap U'.ι) ^ ε)
      ⟨x', h_arg_8006⟩
  have ten_101 := ideal_order_pow T.base (U'.ι ≫ q)
      ((pullback_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)).comap U'.ι) ε
      ⟨x', h_arg_8006⟩
  have h4 : ideal_order_at (((pullback_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)).comap U'.ι)
        ^ ε) ⟨x', h_arg_8006⟩
      = (ε : ℕ∞) *
        ideal_order_at (pullback_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)) x' :=
    ten_101.trans (congrArg (fun z : ℕ∞ => (ε : ℕ∞) * z) spe_100)
  calc ideal_order_at ((T.boundary.get i).comap π) x'
      = ideal_order_at (((T.boundary.get i).comap π).comap U'.ι) ⟨x', h_arg_8006⟩ := e1.symm
    _ = ideal_order_at ((transform_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
            (T.boundary.get i)).comap U'.ι *
          ((pullback_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)).comap U'.ι) ^ ε)
          ⟨x', h_arg_8006⟩ := by rw [h_le_5527]
    _ = ideal_order_at ((transform_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
            (T.boundary.get i)).comap U'.ι) ⟨x', h_arg_8006⟩
        + ideal_order_at (((pullback_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)).comap U'.ι)
            ^ ε) ⟨x', h_arg_8006⟩ := hmul
    _ = ideal_order_at (transform_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
            (T.boundary.get i)) x'
        + (ε : ℕ∞) *
          ideal_order_at (pullback_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)) x' := by
        rw [e2, h4]

private theorem comap_foldr_mul_top {X Y : Scheme.{u}} (f : Y ⟶ X) (l : List X.IdealSheafData) :
    (l.foldr (· * ·) ⊤).comap f = (l.map (fun A => A.comap f)).foldr (· * ·) ⊤ := by
  induction l with
  | nil => simp
  | cons A l ih =>
    simp only [List.foldr_cons, List.map_cons,
      AlgebraicGeometry.Scheme.IdealSheafData.ideal_sheaf_comap_mul, ih]

theorem combined_ideal_transform_condition (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}} (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : ideal_morphism_condition π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (hT' : BlowupSequence.IsBoundaryCompatibleGapBasis (replace_scheme_and_ideal T π q I'))
    {J' : Finset (Fin (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
      T.boundary).length)}
    (hJ' : transformed_list_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary ∈ J')
    {C' : Set ↥X'}
    (hC' : C' ∈ exists_independent_linear_projections
      (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary) J')
    (U : T.scheme.Opens)
    (hU : π (is_irreducible_of_mem_stratum_components hC').genericPoint ∈ U)
    (a : Fin T.boundary.length → ℕ)
    (h_monic_17 : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤)
    {C₀ : Set ↥T.scheme}
    (hC₀ : C₀ ∈ ideal_strata T.ideal T.mult T.boundary)
    (h_loc_12384 : π (is_irreducible_of_mem_stratum_components hC').genericPoint ∈ C₀) :
    ideal_sheaf_order_on I' C' + (T.mult : ℕ∞) =
      ((∑ i ∈ original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J', a i : ℕ) : ℕ∞)
        + ideal_sheaf_order_on T.ideal C₀ := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hT'.valid.smooth
  have hC'' : C' ∈ exists_independent_linear_projections (replace_scheme_and_ideal T π q I').boundary J' := hC'
  have h_loc_3839 : ∀ i : Fin (transform_ideal_list_1 π
      (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary).length,
      ((is_irreducible_of_mem_stratum_components hC').genericPoint ∈
        ((transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
          T.boundary).get i).support) ↔ i ∈ J' :=
    fun i => generic_point_mem_boundary h_arg_190 hT' hC'' i
  have h_mem_1426 : (is_irreducible_of_mem_stratum_components hC').genericPoint ∈
      (pullback_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)).support := by
    have hx := (h_loc_3839 (transformed_list_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)).2 hJ'
    rwa [get_exceptional_ideal] at hx
  have h_loc_12308 : pullback_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
      ∈ (replace_scheme_and_ideal T π q I').boundary := by
    simp only [boundary_transform_formula]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have h_loc_17007 : ideal_order_at (pullback_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))
      (is_irreducible_of_mem_stratum_components hC').genericPoint = 1 :=
    h_arg_190.boundary_order_eq_one (replace_scheme_and_ideal T π q I') hT'.valid
      (pullback_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)) h_loc_12308
      (is_irreducible_of_mem_stratum_components hC').genericPoint h_mem_1426
  have h_loc_12916 : ideal_order_at ((combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap π)
      (is_irreducible_of_mem_stratum_components hC').genericPoint = 1 := by
    rw [← ideal_sheaf_pullback_eq_comap]
    exact h_loc_17007
  have h3 : ideal_order_at (T.ideal.comap π) (is_irreducible_of_mem_stratum_components hC').genericPoint
      = (T.mult : ℕ∞) + ideal_order_at I' (is_irreducible_of_mem_stratum_components hC').genericPoint := by
    rw [← hI', ideal_order_mul T.base q, ideal_order_pow T.base q, h_loc_12916, mul_one]
  have h_loc_1763 : ∀ i ∈ selected_ideal_indices T.ideal T.mult T.boundary,
      (↑(combine_ideal_sheaves_1 T.ideal T.mult T.boundary).support : Set ↥T.scheme)
        ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) := by
    intro i hi
    rw [support_eq_boundary_locus h_arg_190 hT h, ideal_locus_eq_sunion]
    rintro y ⟨C, h_mem_1238, h_loc_14410⟩
    exact (stratum_subset_boundary_support h_arg_190 hT
      (locus_subset_selected_projections T.ideal T.mult T.boundary h_mem_1238) i).2 hi h_loc_14410
  have h_loc_1178 : ∀ (i : Fin T.boundary.length) (V : T.scheme.Opens),
      π (is_irreducible_of_mem_stratum_components hC').genericPoint ∈ V →
      ((↑(combine_ideal_sheaves_1 T.ideal T.mult T.boundary).support : Set ↥T.scheme)
          ∩ (V : Set ↥T.scheme)) ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) →
      i ∈ selected_ideal_indices T.ideal T.mult T.boundary := by
    intro i V h_loc_14041 h_loc_1727
    have h_mem_634 : C₀ ∈ exists_independent_linear_projections T.boundary (selected_ideal_indices T.ideal T.mult T.boundary) :=
      locus_subset_selected_projections T.ideal T.mult T.boundary hC₀
    have h_irred_15 : IsIrreducible C₀ := is_irreducible_of_mem_stratum_components h_mem_634
    have h_subset_21 : C₀ ⊆ (↑(combine_ideal_sheaves_1 T.ideal T.mult T.boundary).support : Set ↥T.scheme) := by
      rw [support_eq_boundary_locus h_arg_190 hT h, ideal_locus_eq_sunion]
      intro y hy
      exact ⟨C₀, hC₀, hy⟩
    have hclosed : IsClosed (↑(T.boundary.get i).support : Set ↥T.scheme) :=
      (T.boundary.get i).support.2
    have nonvanishing_on_closed_ball_of_frequently : closure (C₀ ∩ (V : Set ↥T.scheme))
        ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) :=
      closure_minimal (fun z hz => h_loc_1727 ⟨h_subset_21 hz.1, hz.2⟩) hclosed
    have h_loc_20309 : C₀ ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) := by
      intro y hy
      refine nonvanishing_on_closed_ball_of_frequently ?_
      rw [mem_closure_iff]
      intro W hW h_loc_1835
      obtain ⟨z, hzC, h_mem_2367, hzV⟩ :=
        h_irred_15.2 W (V : Set ↥T.scheme) hW V.isOpen ⟨y, hy, h_loc_1835⟩
          ⟨π (is_irreducible_of_mem_stratum_components hC').genericPoint, h_loc_12384, h_loc_14041⟩
      exact ⟨z, h_mem_2367, hzC, hzV⟩
    exact (stratum_subset_boundary_support h_arg_190 hT h_mem_634 i).1 h_loc_20309
  have h_mem_729 : (is_irreducible_of_mem_stratum_components hC').genericPoint ∈ π ⁻¹ᵁ U := hU
  have h_loc_3043 : ∀ A : T.scheme.IdealSheafData,
      (A.comap U.ι).comap (π ∣_ U) = (A.comap π).comap (π ⁻¹ᵁ U).ι := by
    intro A
    have h1 : A.comap ((π ∣_ U) ≫ U.ι) = A.comap ((π ⁻¹ᵁ U).ι ≫ π) := by
      rw [morphismRestrict_ι]
    simpa only [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp] using h1
  have h_loc_17476 : (T.ideal.comap π).comap (π ⁻¹ᵁ U).ι
      = (List.ofFn fun i : Fin T.boundary.length =>
          ((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι ^ a i).foldr (· * ·) ⊤ := by
    rw [← h_loc_3043 T.ideal, h_monic_17, comap_foldr_mul_top]
    congr 1
    rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_apply]
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, h_loc_3043]
  have : AlgebraicGeometry.Smooth (π ⁻¹ᵁ U).ι := inferInstance
  have : AlgebraicGeometry.Smooth ((π ⁻¹ᵁ U).ι ≫ q) := inferInstance
  have e0 : ideal_order_at ((T.ideal.comap π).comap (π ⁻¹ᵁ U).ι)
      ⟨(is_irreducible_of_mem_stratum_components hC').genericPoint, h_mem_729⟩
      = ideal_order_at (T.ideal.comap π) (is_irreducible_of_mem_stratum_components hC').genericPoint :=
    ideal_order_at_smooth_comap T.base q (π ⁻¹ᵁ U).ι (T.ideal.comap π)
      ⟨(is_irreducible_of_mem_stratum_components hC').genericPoint, h_mem_729⟩
  have h_loc_9752 : ∀ i : Fin T.boundary.length,
      ideal_order_at (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι)
          ⟨(is_irreducible_of_mem_stratum_components hC').genericPoint, h_mem_729⟩
        = ideal_order_at ((T.boundary.get i).comap π)
            (is_irreducible_of_mem_stratum_components hC').genericPoint :=
    fun i => ideal_order_at_smooth_comap T.base q (π ⁻¹ᵁ U).ι ((T.boundary.get i).comap π)
      ⟨(is_irreducible_of_mem_stratum_components hC').genericPoint, h_mem_729⟩
  have e2 : ideal_order_at ((T.ideal.comap π).comap (π ⁻¹ᵁ U).ι)
      ⟨(is_irreducible_of_mem_stratum_components hC').genericPoint, h_mem_729⟩
      = ∑ i : Fin T.boundary.length,
          ideal_order_at (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι ^ a i)
            ⟨(is_irreducible_of_mem_stratum_components hC').genericPoint, h_mem_729⟩ := by
    rw [h_loc_17476, order_foldr_mul T.base ((π ⁻¹ᵁ U).ι ≫ q)
      ⟨(is_irreducible_of_mem_stratum_components hC').genericPoint, h_mem_729⟩]
    simp [List.map_ofFn, List.sum_ofFn]
  have spe_100 : ∀ i : Fin T.boundary.length,
      ideal_order_at (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι ^ a i)
          ⟨(is_irreducible_of_mem_stratum_components hC').genericPoint, h_mem_729⟩
        = (a i : ℕ∞) * ideal_order_at ((T.boundary.get i).comap π)
            (is_irreducible_of_mem_stratum_components hC').genericPoint := by
    intro i
    have hp := ideal_order_pow T.base ((π ⁻¹ᵁ U).ι ≫ q)
      (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι) (a i)
      ⟨(is_irreducible_of_mem_stratum_components hC').genericPoint, h_mem_729⟩
    exact hp.trans (congrArg (fun z : ℕ∞ => (a i : ℕ∞) * z) (h_loc_9752 i))
  have h1 : ideal_order_at (T.ideal.comap π) (is_irreducible_of_mem_stratum_components hC').genericPoint
      = ∑ i : Fin T.boundary.length, (a i : ℕ∞) *
          ideal_order_at ((T.boundary.get i).comap π)
            (is_irreducible_of_mem_stratum_components hC').genericPoint := by
    rw [← e0, e2]
    exact Finset.sum_congr rfl fun i _ => spe_100 i
  have h_loc_16264 : ∀ i : Fin T.boundary.length,
      ideal_order_at ((T.boundary.get i).comap π)
          (is_irreducible_of_mem_stratum_components hC').genericPoint
        = (((if transformed_boundary_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0)
            + (if i ∈ selected_ideal_indices T.ideal T.mult T.boundary then 1 else 0) : ℕ) : ℕ∞) := by
    intro i
    obtain ⟨ε, h_arg_10480, h_arg_5756, h_le_5527⟩ :=
      smooth_pullback_scheme_data h_arg_190 hT h π q hT'.valid.smooth hπ i
        (is_irreducible_of_mem_stratum_components hC').genericPoint
    have h_loc_5421 : transform_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
        (T.boundary.get i) ∈ (replace_scheme_and_ideal T π q I').boundary := by
      simp only [boundary_transform_formula]
      exact List.mem_append_left _
        (List.mem_map_of_mem
          (f := transform_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)) (by simp))
    have hstrict : ideal_order_at (transform_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
          (T.boundary.get i)) (is_irreducible_of_mem_stratum_components hC').genericPoint
        = ((if transformed_boundary_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary i ∈ J'
            then 1 else 0 : ℕ) : ℕ∞) := by
      by_cases hi : transformed_boundary_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary i ∈ J'
      · have hmem := (h_loc_3839
          (transformed_boundary_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary i)).2 hi
        rw [get_transformed_boundary] at hmem
        have bounded_field_representation_one : ideal_order_at (transform_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
            (T.boundary.get i)) (is_irreducible_of_mem_stratum_components hC').genericPoint = 1 :=
          h_arg_190.boundary_order_eq_one (replace_scheme_and_ideal T π q I') hT'.valid _ h_loc_5421 _ hmem
        rw [bounded_field_representation_one]
        simp [hi]
      · have hnot : (is_irreducible_of_mem_stratum_components hC').genericPoint ∉
            (transform_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
              (T.boundary.get i)).support := by
          intro hc
          refine hi ((h_loc_3839
            (transformed_boundary_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary i)).1 ?_)
          rw [get_transformed_boundary]
          exact hc
        rw [(ideal_order_zero_iff_not_mem_support _ _).2 hnot]
        simp [hi]
    have h_loc_1617 : ε = (if i ∈ selected_ideal_indices T.ideal T.mult T.boundary then 1 else 0) := by
      by_cases hi : i ∈ selected_ideal_indices T.ideal T.mult T.boundary
      · rw [if_pos hi]
        exact h_arg_5756.2 ⟨⊤, trivial, fun y hy => h_loc_1763 i hi hy.1⟩
      · rw [if_neg hi]
        rcases h_arg_10480 with h0 | h1
        · exact h0
        · exfalso
          obtain ⟨V, h_loc_14041, h_loc_1727⟩ := h_arg_5756.1 h1
          exact hi (h_loc_1178 i V h_loc_14041 h_loc_1727)
    rw [h_le_5527, hstrict, h_loc_17007, mul_one, h_loc_1617, Nat.cast_add]
  have hA : ∑ i : Fin T.boundary.length,
      a i * ((if transformed_boundary_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary i ∈ J'
        then 1 else 0 : ℕ))
      = ∑ i ∈ original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J', a i := by
    simp [original_ideal_indices, mul_ite, mul_one, mul_zero, Finset.sum_filter]
  have hB : ∑ i : Fin T.boundary.length,
      a i * ((if i ∈ selected_ideal_indices T.ideal T.mult T.boundary then 1 else 0 : ℕ))
      = ∑ j ∈ selected_ideal_indices T.ideal T.mult T.boundary, a j := by
    simp [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem]
  have log_height_nat_cast_le_finrank_mul : ∑ i : Fin T.boundary.length,
      a i * ((if transformed_boundary_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary i ∈ J'
          then 1 else 0)
        + (if i ∈ selected_ideal_indices T.ideal T.mult T.boundary then 1 else 0))
      = (∑ i ∈ original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J', a i)
        + ∑ j ∈ selected_ideal_indices T.ideal T.mult T.boundary, a j := by
    calc ∑ i : Fin T.boundary.length,
        a i * ((if transformed_boundary_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary i ∈ J'
            then 1 else 0)
          + (if i ∈ selected_ideal_indices T.ideal T.mult T.boundary then 1 else 0))
        = ∑ i : Fin T.boundary.length,
            (a i * (if transformed_boundary_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0)
              + a i * (if i ∈ selected_ideal_indices T.ideal T.mult T.boundary then 1 else 0)) :=
          Finset.sum_congr rfl fun i _ => mul_add _ _ _
      _ = (∑ i : Fin T.boundary.length,
            a i * (if transformed_boundary_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0))
          + ∑ i : Fin T.boundary.length,
            a i * (if i ∈ selected_ideal_indices T.ideal T.mult T.boundary then 1 else 0) :=
          Finset.sum_add_distrib
      _ = (∑ i ∈ original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J', a i)
          + ∑ j ∈ selected_ideal_indices T.ideal T.mult T.boundary, a j := by rw [hA, hB]
  have h_loc_600 : ideal_sheaf_order_on T.ideal C₀
      = ((∑ j ∈ selected_ideal_indices T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) :=
    boundary_component_local_property h_arg_190 hT
      (locus_subset_selected_projections T.ideal T.mult T.boundary hC₀) h_loc_12384 U hU a h_monic_17
  have h_loc_19194 : ∑ i : Fin T.boundary.length, (a i : ℕ∞) *
        ideal_order_at ((T.boundary.get i).comap π)
          (is_irreducible_of_mem_stratum_components hC').genericPoint
      = ((∑ i : Fin T.boundary.length,
          a i * ((if transformed_boundary_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0)
            + (if i ∈ selected_ideal_indices T.ideal T.mult T.boundary then 1 else 0)) : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h_loc_16264 i, Nat.cast_mul]
  have key : (T.mult : ℕ∞) + ideal_order_at I' (is_irreducible_of_mem_stratum_components hC').genericPoint
      = ((∑ i ∈ original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J', a i : ℕ) : ℕ∞)
        + ((∑ j ∈ selected_ideal_indices T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) := by
    rw [← h3, h1, h_loc_19194, log_height_nat_cast_le_finrank_mul, Nat.cast_add]
  rw [order_eq_order_at_generic_point I' hC', h_loc_600,
    add_comm (ideal_order_at I' (is_irreducible_of_mem_stratum_components hC').genericPoint) ((T.mult : ℕ∞))]
  exact key

private theorem boundary_intersection_bound (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}} (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : ideal_morphism_condition π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (hT' : BlowupSequence.IsBoundaryCompatibleGapBasis (replace_scheme_and_ideal T π q I'))
    (hr : boundary_order_index I' T.mult
        (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)
      = boundary_order_index T.ideal T.mult T.boundary)
    (wed_100 : marked_ideal_order I' T.mult
             (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)
      = marked_ideal_order T.ideal T.mult T.boundary)
    {J' : Finset (Fin (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
      T.boundary).length)}
    {C' : Set ↥X'}
    (h_loc_7 : ideal_stratum_condition I' T.mult
      (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)
      (boundary_order_index I' T.mult
        (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)) J' C')
    (h_arg_13943 : ideal_sheaf_order_on I' C'
      = marked_ideal_order I' T.mult
        (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)) :
    transformed_list_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary ∉ J' := by
  classical
  intro hnew
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hT'.valid.smooth
  have h_mem_2525 : C' ∈ exists_independent_linear_projections
      (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary) J' := by
    have hc := h_loc_7
    unfold ideal_stratum_condition at hc
    tauto
  have hC'' : C' ∈ exists_independent_linear_projections (replace_scheme_and_ideal T π q I').boundary J' := h_mem_2525
  have h_loc_3839 : ∀ i : Fin (transform_ideal_list_1 π
      (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary).length,
      ((is_irreducible_of_mem_stratum_components h_mem_2525).genericPoint ∈
        ((transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
          T.boundary).get i).support) ↔ i ∈ J' :=
    fun i => generic_point_mem_boundary h_arg_190 hT' hC'' i
  have h_mem_1426 : (is_irreducible_of_mem_stratum_components h_mem_2525).genericPoint ∈
      (pullback_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)).support := by
    have hx := (h_loc_3839 (transformed_list_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)).2 hnew
    rwa [get_exceptional_ideal] at hx
  have h_mem_616 : (is_irreducible_of_mem_stratum_components h_mem_2525).genericPoint ∈
      ((combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap π).support := by
    rw [← ideal_sheaf_pullback_eq_comap]
    exact h_mem_1426
  have h_mem_1164 : π (is_irreducible_of_mem_stratum_components h_mem_2525).genericPoint ∈
      (combine_ideal_sheaves_1 T.ideal T.mult T.boundary).support :=
    (AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_of_mem_support ..).mp h_mem_616
  have h_mem_1731 : π (is_irreducible_of_mem_stratum_components h_mem_2525).genericPoint ∈
      (↑(combine_ideal_sheaves_1 T.ideal T.mult T.boundary).support : Set ↥T.scheme) := h_mem_1164
  have hcos : π (is_irreducible_of_mem_stratum_components h_mem_2525).genericPoint ∈
      order_at_least_locus T.ideal T.mult := combined_support_subset_order_locus h_arg_190 hT h h_mem_1731
  obtain ⟨U, hU, a, h_monic_17⟩ := hT.boundary_condition_of_order _ hcos
  have h_mem_1456 : π (is_irreducible_of_mem_stratum_components h_mem_2525).genericPoint ∈
      boundary_center_locus T.ideal T.mult T.boundary := by
    rw [← support_eq_boundary_locus h_arg_190 hT h]
    exact h_mem_1731
  rw [ideal_locus_eq_sunion] at h_mem_1456
  obtain ⟨C₀, hC₀, h_loc_12384⟩ := Set.mem_sUnion.1 h_mem_1456
  have h_loc_11043 := combined_ideal_transform_condition h_arg_190 hT h π q hπ I' hI' hT'
    hnew h_mem_2525 U hU a h_monic_17 hC₀ h_loc_12384
  have height_cons_one_le_sum : ideal_sheaf_order_on T.ideal C₀ = marked_ideal_order T.ideal T.mult T.boundary :=
    ((selected_stratum_order_eq T.ideal T.mult T.boundary C₀).1 hC₀).2
  have hvU : ideal_sheaf_order_on I' C' = marked_ideal_order T.ideal T.mult T.boundary := by rw [h_arg_13943, wed_100]
  rw [hvU, height_cons_one_le_sum] at h_loc_11043
  have h_loc_23293 : marked_ideal_order T.ideal T.mult T.boundary < ⊤ := (boundary_stratum_condition_1 h_arg_190 hT h).2.2.2
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt h_loc_23293)
  rw [← hN] at h_loc_11043
  have h_loc_18356 : N + T.mult
      = (∑ i ∈ original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J', a i) + N := by
    exact_mod_cast h_loc_11043
  have h_mem_1279 : (∑ i ∈ original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J', a i)
      = T.mult := by omega
  have h_lt_203 : 1 ≤ T.mult := hT.valid.one_le_mult
  have h_le_6895 :
      1 ≤ (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J').card := by
    rcases Finset.eq_empty_or_nonempty
        (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J') with he | eva_108
    · exfalso
      rw [he, Finset.sum_empty] at h_mem_1279
      omega
    · exact Finset.card_pos.2 eva_108
  have height_ratio_le : ∀ j ∈ original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J',
      π (is_irreducible_of_mem_stratum_components h_mem_2525).genericPoint ∈ (T.boundary.get j).support := by
    intro j hj
    have hj' : transformed_boundary_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary j ∈ J' :=
      (mem_original_indices_iff π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J' j).1 hj
    have hmem := (h_loc_3839
      (transformed_boundary_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary j)).2 hj'
    rw [get_transformed_boundary] at hmem
    obtain ⟨ε, h_arg_10480, h_arg_5756, h_le_5527⟩ :=
      smooth_pullback_scheme_data h_arg_190 hT h π q hT'.valid.smooth hπ j
        (is_irreducible_of_mem_stratum_components h_mem_2525).genericPoint
    have h1 : (1 : ℕ∞) ≤ ideal_order_at (transform_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
        (T.boundary.get j)) (is_irreducible_of_mem_stratum_components h_mem_2525).genericPoint :=
      (one_le_ideal_order_iff_mem_support _ _).2 hmem
    have h2 : (1 : ℕ∞) ≤ ideal_order_at ((T.boundary.get j).comap π)
        (is_irreducible_of_mem_stratum_components h_mem_2525).genericPoint := by
      rw [h_le_5527]
      exact le_trans h1 le_self_add
    have h3 : (is_irreducible_of_mem_stratum_components h_mem_2525).genericPoint ∈
        ((T.boundary.get j).comap π).support :=
      (one_le_ideal_order_iff_mem_support _ _).1 h2
    exact (AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_of_mem_support ..).mp h3
  have hsupp : π (is_irreducible_of_mem_stratum_components h_mem_2525).genericPoint ∈
      (indexed_ideal_product T.boundary
        (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J')).support :=
    mem_support_indexed_product T.boundary
      (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J') _ height_ratio_le
  obtain ⟨C₁, h_arg_1409, h_arg_5666⟩ := exists_component_containing_point
    (↑(indexed_ideal_product T.boundary
      (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J')).support :
        Set ↥T.scheme) _ hsupp
  have hC₁ : C₁ ∈ exists_independent_linear_projections T.boundary
      (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J') :=
    (independent_projections_iff_support _ _ _).2 h_arg_5666
  have h_loc_1124 : ideal_sheaf_order_on T.ideal C₁
      = ((∑ i ∈ original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J',
          a i : ℕ) : ℕ∞) :=
    boundary_component_local_property h_arg_190 hT hC₁ h_arg_1409 U hU a h_monic_17
  have h_loc_14556 : ideal_stratum_condition T.ideal T.mult T.boundary
      (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J').card
      (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J') C₁ := by
    unfold ideal_stratum_condition
    refine ⟨rfl, hC₁, ?_⟩
    rw [h_loc_1124, h_mem_1279]
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      ideal_stratum_condition T.ideal T.mult T.boundary r J C :=
    ⟨_, h_le_6895, _, _, h_loc_14556⟩
  have hle := (boundary_index_positive_of_stratum T.ideal T.mult T.boundary hex).2.2 _ h_le_6895 _ _ h_loc_14556
  have h_loc_14098 : J'.card = boundary_order_index I' T.mult
      (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary) := by
    have hc := h_loc_7
    unfold ideal_stratum_condition at hc
    exact hc.1
  have h_le_1152 : (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J').card + 1
      = J'.card :=
    card_original_indices_of_mem π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J' hnew
  rw [hr] at h_loc_14098
  omega

theorem combined_center_blowup (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}} (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : ideal_morphism_condition π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (hT' : BlowupSequence.IsBoundaryCompatibleGapBasis (replace_scheme_and_ideal T π q I'))
    (_h' : boundary_order_index I' T.mult
      (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary) ≠ 0)
    (hr : boundary_order_index I' T.mult
        (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)
      = boundary_order_index T.ideal T.mult T.boundary)
    (wed_100 : marked_ideal_order I' T.mult
             (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)
      = marked_ideal_order T.ideal T.mult T.boundary) :
    (boundary_order_strata I' T.mult
        (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)).ncard
      < (boundary_order_strata T.ideal T.mult T.boundary).ncard := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hT'.valid.smooth
  have h_loc_1280 : (boundary_order_strata T.ideal T.mult T.boundary).Finite :=
    finite_boundary_strata_1 h_arg_190 hT
  have h_loc_2824 := (selected_ideal_indices_spec h_arg_190 hT h).1
  unfold local_reconstruction_condition at h_loc_2824
  obtain ⟨C₀, h_loc_22976, h_loc_10613⟩ := h_loc_2824
  have h_mem_326 : C₀ ∈ ideal_strata T.ideal T.mult T.boundary :=
    (selected_stratum_order_eq T.ideal T.mult T.boundary C₀).2 ⟨h_loc_22976, h_loc_10613⟩
  have hp₀ : (selected_ideal_indices T.ideal T.mult T.boundary, C₀)
      ∈ boundary_order_strata T.ideal T.mult T.boundary :=
    (exists_stratum_attaining_marked_order T.ideal T.mult T.boundary _).2 ⟨h_loc_22976, h_loc_10613⟩
  have hπ' : ideal_morphism_condition π (boundary_open_ideal T.boundary (selected_ideal_indices T.ideal T.mult T.boundary)
      (ideal_strata T.ideal T.mult T.boundary)
      (selected_subscheme_support_preimage h_arg_190 hT)) := by
    rw [← combined_ideal_eq_selected_boundary h_arg_190 hT h]
    exact hπ
  have htc := h_arg_190.normalized_gap_basis_criterion T hT.valid
    (selected_ideal_indices T.ideal T.mult T.boundary)
    (ideal_strata T.ideal T.mult T.boundary)
    (locus_subset_selected_projections T.ideal T.mult T.boundary)
    (selected_subscheme_support_preimage h_arg_190 hT) X' π hπ'
  rw [← combined_ideal_eq_selected_boundary h_arg_190 hT h] at htc
  have hlo_102 : ∀ p ∈ boundary_order_strata I' T.mult
      (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary),
      ((original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2)) ∈ boundary_order_strata T.ideal T.mult T.boundary) ∧
        closure (⇑π '' p.2) ∉ ideal_strata T.ideal T.mult T.boundary ∧
        transformed_list_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary ∉ p.1 ∧
        p.2 = closure ((⇑π ⁻¹' closure (⇑π '' p.2)) \
          (↑(pullback_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)).support :
            Set ↥X')) := by
    intro p hp
    obtain ⟨h_loc_7, h_arg_13943⟩ := (exists_stratum_attaining_marked_order I' T.mult
      (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary) p).1 hp
    have hnew := boundary_intersection_bound h_arg_190 hT h π q hπ I' hI' hT' hr wed_100
      h_loc_7 h_arg_13943
    have h_mem_2525 : p.2 ∈ exists_independent_linear_projections
        (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary) p.1 := by
      have hc := h_loc_7
      unfold ideal_stratum_condition at hc
      tauto
    have h_mem_257 : p.2 ∈ exists_independent_linear_projections
        (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)
        ((original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary p.1).image
          (transformed_boundary_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)) := by
      rw [original_indices_image_eq_erase π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary p.1
        hnew]
      exact h_mem_2525
    have hgen : IsGenericPoint (is_irreducible_of_mem_stratum_components h_mem_257).genericPoint p.2 :=
      stratum_generic_point h_mem_257
    obtain ⟨hoff, C, hC, h_loc_7499, h_arg_10489, hlast⟩ :=
      htc (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary p.1) p.2 h_mem_257 _ hgen
    have h_loc_18062 : IsIrreducible C := is_irreducible_of_mem_stratum_components hC
    have h_subset_110 : IsClosed C := is_closed_boundary_component hC
    have h_loc_20967 : IsGenericPoint h_loc_18062.genericPoint C :=
      stratum_generic_point hC
    have h_loc_23954 : π (is_irreducible_of_mem_stratum_components h_mem_257).genericPoint = h_loc_18062.genericPoint :=
      hlast _ h_loc_20967
    have h_loc_21197 : closure (⇑π '' p.2) = C := by
      rw [generic_point_closure_condition (f := ⇑π) π.continuous hgen, h_loc_23954, h_loc_20967]
    have h_irred_38 : IsIrreducible (⇑π '' p.2) :=
      (is_irreducible_of_mem_stratum_components h_mem_257).image _ π.continuous.continuousOn
    have h_loc_3732 : closure (⇑π '' p.2) = closure C := by
      rw [h_loc_21197, h_subset_110.closure_eq]
    have h_loc_757 : ideal_sheaf_order_on I' p.2 = ideal_sheaf_order_on T.ideal C := by
      have h1 := boundary_pullback_intersection h_arg_190 hT h π hπ I' hI' h_mem_257 hoff
      rw [h1]
      exact ideal_order_eq_of_closure_eq T.ideal h_irred_38 h_loc_18062 h_loc_3732
    have h_loc_12316 : ideal_sheaf_order_on T.ideal C = marked_ideal_order T.ideal T.mult T.boundary := by
      rw [← h_loc_757, h_arg_13943, wed_100]
    refine ⟨?_, ?_, hnew, ?_⟩
    · refine (exists_stratum_attaining_marked_order T.ideal T.mult T.boundary _).2 ⟨?_, ?_⟩
      · unfold ideal_stratum_condition
        refine ⟨?_, ?_, ?_⟩
        · rw [card_original_indices_of_not_mem π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
            T.boundary p.1 hnew]
          have hc := h_loc_7
          unfold ideal_stratum_condition at hc
          rw [hc.1]
          exact hr
        · rw [h_loc_21197]
          exact hC
        · rw [h_loc_21197, h_loc_12316]
          exact (boundary_stratum_condition_1 h_arg_190 hT h).2.2.1
      · rw [h_loc_21197, h_loc_12316]
    · rw [h_loc_21197]
      exact h_loc_7499
    · rw [h_loc_21197]
      exact h_arg_10489
  have hinj : Set.InjOn
      (fun p : Finset (Fin (transform_ideal_list_1 π
          (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
        (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2)))
      (boundary_order_strata I' T.mult
        (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)) := by
    intro p hp p' hp' heq
    obtain ⟨-, -, hnew1, h_exists_40⟩ := hlo_102 p hp
    obtain ⟨-, -, hnew2, h_loc_15120⟩ := hlo_102 p' hp'
    have blo_104 : original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary p.1
        = original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary p'.1 :=
      congrArg Prod.fst heq
    have hC : closure (⇑π '' p.2) = closure (⇑π '' p'.2) := congrArg Prod.snd heq
    have hfst : p.1 = p'.1 := by
      rw [← original_indices_image_eq_erase π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary p.1
          hnew1,
        ← original_indices_image_eq_erase π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary p'.1
          hnew2,
        blo_104]
    have hsnd : p.2 = p'.2 := by
      rw [h_exists_40, hC]
      exact h_loc_15120.symm
    exact Prod.ext hfst hsnd
  have h_loc_2541 : (fun p : Finset (Fin (transform_ideal_list_1 π
        (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
      (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary p.1,
        closure (⇑π '' p.2))) ''
      (boundary_order_strata I' T.mult
        (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary))
      ⊆ boundary_order_strata T.ideal T.mult T.boundary := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hlo_102 p hp).1
  have h_loc_25197 : (selected_ideal_indices T.ideal T.mult T.boundary, C₀) ∉
      (fun p : Finset (Fin (transform_ideal_list_1 π
          (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
        (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2))) ''
      (boundary_order_strata I' T.mult
        (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)) := by
    rintro ⟨p, hp, heq⟩
    have hsnd : closure (⇑π '' p.2) = C₀ := congrArg Prod.snd heq
    refine (hlo_102 p hp).2.1 ?_
    rw [hsnd]
    exact h_mem_326
  have hss : (fun p : Finset (Fin (transform_ideal_list_1 π
        (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
      (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary p.1,
        closure (⇑π '' p.2))) ''
      (boundary_order_strata I' T.mult
        (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary))
      ⊂ boundary_order_strata T.ideal T.mult T.boundary := by
    refine Set.ssubset_iff_subset_ne.2 ⟨h_loc_2541, ?_⟩
    intro h_loc_5482
    apply h_loc_25197
    rw [h_loc_5482]
    exact hp₀
  have hlt := Set.ncard_lt_ncard hss h_loc_1280
  rwa [Set.InjOn.ncard_image hinj] at hlt

end SchemeGeometry_7

end
