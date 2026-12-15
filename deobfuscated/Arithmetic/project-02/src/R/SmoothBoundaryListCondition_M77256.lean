import Mathlib
import R.SchemeResolutionProperty_M25534
import R.LaurentCoefficientBound_M09965
import R.EtaleCoordinateChart_M97060
import R.IsSupportComponent_M42499
import R.NotMemSupportOfRestrictTop_M90830
import R.MemOrderAtLeastLocus_M29553
import R.DifferentialBasisOfUnitDet_M20108
import R.IdealOrderAtSmoothComap_M55916
import R.ExistsAffineOpenMem_M62299
import R.ResidueTensorDifferentialMul_M66133
import R.IdealPropertyOfMemBoundary_M94147
import R.MonomialIdealFactorization_M04777
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

variable {X : Scheme.{u}}

theorem ideal_order_eq_nat [IsLocallyNoetherian X]
    (M : X.IdealSheafData) (η : X) (a : ℕ)
    (hM : ideal_sheaf_stalk M η = IsLocalRing.maximalIdeal ↥(X.presheaf.stalk η) ^ a)
    (hfin : ideal_order_at M η ≠ ⊤) :
    ideal_order_at M η = (a : ℕ∞) := by
  have h_loc_12189 : IsNoetherianRing (X.presheaf.stalk η) := inferInstance
  have hbot : ideal_sheaf_stalk M η ≠ ⊥ := fun h => hfin ((order_eq_top_iff_stalk_bot M η).mpr h)
  have hle : (a : ℕ∞) ≤ ideal_order_at M η := (stalk_le_maximal_ideal_pow M η a).mpr (le_of_eq hM)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  have h_loc_21636 : ideal_order_at M η = (n : ℕ∞) := hn.symm
  have han : a ≤ n := by
    rw [h_loc_21636] at hle
    exact_mod_cast hle
  have hna : n ≤ a := by
    by_contra hc
    push Not at hc
    have hc' : a + 1 ≤ n := by omega
    have h1 : ((a + 1 : ℕ) : ℕ∞) ≤ ideal_order_at M η := by
      rw [h_loc_21636]
      exact_mod_cast hc'
    have h2 : ideal_sheaf_stalk M η ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ (a + 1) :=
      (stalk_le_maximal_ideal_pow M η (a + 1)).mp h1
    have hps : IsLocalRing.maximalIdeal (X.presheaf.stalk η) •
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a)
        = IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ (a + 1) := by
      rw [Ideal.smul_eq_mul, pow_succ, mul_comm]
    have eval2_smul_of_is_homogeneous : (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a) ≤
        IsLocalRing.maximalIdeal (X.presheaf.stalk η) •
          (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a) := by
      rw [hps, ← hM]
      exact h2
    have hz : (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η))
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a)
        (IsNoetherian.noetherian _) eval2_smul_of_is_homogeneous
        (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    exact hbot (by rw [hM, hz])
  rw [h_loc_21636]
  exact_mod_cast le_antisymm hna han

def local_boundary_exponents (E : List X.IdealSheafData) (M : X.IdealSheafData) (U : X.Opens)
    (a : Fin E.length → ℕ) : Prop :=
  restrict_ideal_sheaf M U =
    ((List.finRange E.length).map (fun j => restrict_ideal_sheaf (E.get j) U ^ a j)).prod

theorem exists_restriction_eq_boundary_product (E : List X.IdealSheafData) (M : X.IdealSheafData) (U : X.Opens)
    (a : Fin E.length → ℕ) :
    local_boundary_exponents E M U a ↔
      restrict_ideal_sheaf M U =
        ((List.finRange E.length).map (fun j => restrict_ideal_sheaf (E.get j) U ^ a j)).prod :=
  Iff.rfl

private theorem map_list_prod_1 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (L : List (Ideal R)) :
    Ideal.map f L.prod = (L.map (fun I => Ideal.map f I)).prod :=
  map_list_prod (Ideal.mapHom f) L

private theorem ideal_eq_of_map_eq_1 {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (g : S →+* R) (hgf : ∀ z, g (f z) = z) {A B : Ideal R}
    (hAB : Ideal.map f A = Ideal.map f B) : A = B := by
  have hcomp : g.comp f = RingHom.id R := RingHom.ext hgf
  have hA : Ideal.map g (Ideal.map f A) = A := by rw [Ideal.map_map, hcomp, Ideal.map_id]
  have hB : Ideal.map g (Ideal.map f B) = B := by rw [Ideal.map_map, hcomp, Ideal.map_id]
  rw [← hA, ← hB, hAB]

private theorem comp_hom_apply {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (k : A ⟶ C) (hk : f ≫ g = k) (z : A) : g.hom (f.hom z) = k.hom z := by
  rw [← hk, CommRingCat.hom_comp]
  rfl

private theorem inv_hom_apply_1 {A B : CommRingCat.{u}} (f : A ⟶ B) [IsIso f]
    (z : A) : (inv f).hom (f.hom z) = z := by
  rw [comp_hom_apply f (inv f) (𝟙 A) (IsIso.hom_inv_id f) z, CommRingCat.hom_id]
  rfl

theorem stalk_boundary_power_product (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (U : X.Opens) (a : Fin E.length → ℕ) (h : local_boundary_exponents E M U a) (x : X) (hx : x ∈ U) :
    ideal_sheaf_stalk M x =
      ((List.finRange E.length).map (fun j => ideal_sheaf_stalk (E.get j) x ^ a j)).prod := by
  have h' : restrict_ideal_sheaf M U
      = ((List.finRange E.length).map (fun j => restrict_ideal_sheaf (E.get j) U ^ a j)).prod := h
  have hxr : x ∈ Set.range (⇑U.ι.base) := by
    rw [Scheme.Opens.range_ι]
    exact hx
  obtain ⟨y, hy⟩ := hxr
  subst hy
  have hgf : ∀ z, (inv (U.ι.stalkMap y)).hom ((U.ι.stalkMap y).hom z) = z :=
    fun z => inv_hom_apply_1 (U.ι.stalkMap y) z
  refine ideal_eq_of_map_eq_1 (U.ι.stalkMap y).hom (inv (U.ι.stalkMap y)).hom hgf ?_
  have hL : ((List.finRange E.length).map
        (fun j => ideal_sheaf_stalk (E.get j) (U.ι.base y) ^ a j)).map
        (fun I => Ideal.map (U.ι.stalkMap y).hom I)
      = ((List.finRange E.length).map (fun j => restrict_ideal_sheaf (E.get j) U ^ a j)).map
        (fun I => ideal_sheaf_stalk I y) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left ?_
    intro j _
    show Ideal.map (U.ι.stalkMap y).hom (ideal_sheaf_stalk (E.get j) (U.ι.base y) ^ a j)
        = ideal_sheaf_stalk (restrict_ideal_sheaf (E.get j) U ^ a j) y
    rw [ideal_stalk_pow, restrict_ideal_sheaf_eq_comap_1, stalk_comap_eq_map, Ideal.map_pow]
  rw [map_list_prod_1, hL, ← stalk_list_prod, ← h', restrict_ideal_sheaf_eq_comap_1,
    stalk_comap_eq_map]

theorem boundary_product_condition {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (h_arg_11938 : ideal_sheaves_over_field p E) {I M N : X.IdealSheafData}
    (_hI : is_admissible_center I) (hsplit : MonomialIdealFactorization E I M N)
    {D : X.IdealSheafData} (hD : D ∈ E) {C : Set X} (hC : IsSupportComponent D C) :
    ideal_order_at M hC.isIrreducible.genericPoint = ideal_order_at I hC.isIrreducible.genericPoint := by
  have h_loc_2442 : ∀ C' : Set X, IsIrreducible C' → C' ⊆ (D.support : Set X) → C ⊆ C' → C' ⊆ C := by
    intro C' h1 h2 h3
    have he := hC.maximal C' h1 h3 h2
    intro y hy
    rw [he] at hy
    exact hy
  have h_loc_10562 : ¬ C ⊆ (N.support : Set X) :=
    hsplit.polynomial_reduction_4 D hD C hC.isIrreducible hC.subset_support h_loc_2442
  have h_irred_9 : hC.isIrreducible.genericPoint ∉ N.support := by
    intro h
    refine h_loc_10562 ?_
    rw [← hC.closure_generic_point_eq_component]
    exact (N.support.2).closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h)
  have h0 : ideal_order_at N hC.isIrreducible.genericPoint = 0 :=
    (ideal_order_zero_iff_not_mem_support N hC.isIrreducible.genericPoint).mpr h_irred_9
  rw [hsplit.eq_mul, ideal_order_mul k p M N hC.isIrreducible.genericPoint, h0, add_zero]

theorem boundary_factor_condition {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (h_arg_11938 : ideal_sheaves_over_field p E) {I M N : X.IdealSheafData}
    (hI : is_admissible_center I) (hsplit : MonomialIdealFactorization E I M N)
    (U : X.Opens) (a : Fin E.length → ℕ) (ha : local_boundary_exponents E M U a)
    (l : Fin E.length) {C' : Set X} (hC' : IsSupportComponent (E.get l) C')
    (x : X) (hxU : x ∈ U) (hxC : x ∈ C') :
    a l ≤ order_along I hC'.isIrreducible := by
  have h_mem_1407 : x ∈ closure ({hC'.isIrreducible.genericPoint} : Set X) := by
    rw [hC'.closure_generic_point_eq_component]
    exact hxC
  have h_mem_656 : hC'.isIrreducible.genericPoint ∈ U := by
    obtain ⟨z, h_loc_11508, hz⟩ := mem_closure_iff.mp h_mem_1407 (U : Set X) U.isOpen hxU
    rw [Set.mem_singleton_iff] at hz
    rw [← hz]
    exact h_loc_11508
  have height_bound_prod : ideal_sheaf_stalk M hC'.isIrreducible.genericPoint =
      ((List.finRange E.length).map
        (fun j => ideal_sheaf_stalk (E.get j) hC'.isIrreducible.genericPoint ^ a j)).prod :=
    stalk_boundary_power_product E M U a ha hC'.isIrreducible.genericPoint h_mem_656
  have hlen : (l : ℕ) <
      ((List.finRange E.length).map
        (fun j => ideal_sheaf_stalk (E.get j) hC'.isIrreducible.genericPoint ^ a j)).length := by
    simp
  have h_loc_13102 : ((List.finRange E.length).map
        (fun j => ideal_sheaf_stalk (E.get j) hC'.isIrreducible.genericPoint ^ a j))[(l : ℕ)]'hlen
      = ideal_sheaf_stalk (E.get l) hC'.isIrreducible.genericPoint ^ a l := by
    simp
  have h1 : ideal_sheaf_stalk M hC'.isIrreducible.genericPoint ≤
      ideal_sheaf_stalk (E.get l) hC'.isIrreducible.genericPoint ^ a l := by
    rw [height_bound_prod, ← h_loc_13102]
    exact Ideal.list_prod_le_get _ _ hlen
  have hle : ideal_sheaf_stalk (E.get l) hC'.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC'.isIrreducible.genericPoint) :=
    (mem_support_iff_stalk_le_maximal_ideal (E.get l)
      hC'.isIrreducible.genericPoint).mp hC'.generic_point_mem_support
  have h2 : (a l : ℕ∞) ≤ ideal_order_at M hC'.isIrreducible.genericPoint :=
    (stalk_le_maximal_ideal_pow M hC'.isIrreducible.genericPoint (a l)).mpr
      (h1.trans (Ideal.pow_right_mono hle (a l)))
  have hIM : I ≤ M := by
    rw [hsplit.eq_mul]
    refine (ideal_sheaf_le_iff_stalk_le _ _).mpr (fun y => ?_)
    rw [ideal_sheaf_stalk_mul]
    exact Ideal.mul_le_inf.trans inf_le_left
  have h3 : ideal_order_at M hC'.isIrreducible.genericPoint ≤
      ideal_order_at I hC'.isIrreducible.genericPoint :=
    ideal_order_antitone_2 hIM hC'.isIrreducible.genericPoint
  have h4 : (a l : ℕ∞) ≤ (order_along I hC'.isIrreducible : ℕ∞) := by
    rw [order_along_eq_generic_order hC' hI]
    exact h2.trans h3
  exact_mod_cast h4

private theorem list_prod_le_mul_of_lt {R : Type*} [CommRing R] (L : List (Ideal R)) :
    ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
      L.prod ≤ (L[i]'hi) * (L[j]'hj) := by
  induction L with
  | nil =>
      intro i _ hi _ _
      simp at hi
  | cons A L ih =>
      intro i j hi hj hij
      cases i with
      | zero =>
          cases j with
          | zero => exact absurd hij (lt_irrefl 0)
          | succ j' =>
              have hj' : j' < L.length := by simpa using hj
              simp only [List.prod_cons, List.getElem_cons_zero, List.getElem_cons_succ]
              exact Ideal.mul_mono le_rfl (Ideal.list_prod_le_get L j' hj')
      | succ i' =>
          cases j with
          | zero => exact absurd hij (Nat.not_lt_zero _)
          | succ j' =>
              have hi' : i' < L.length := by simpa using hi
              have hj' : j' < L.length := by simpa using hj
              simp only [List.prod_cons, List.getElem_cons_succ]
              exact le_trans (le_trans Ideal.mul_le_inf inf_le_right)
                (ih i' j' hi' hj' (by omega))

private theorem list_prod_le_mul_get {R : Type*} [CommRing R] (L : List (Ideal R))
    (i j : ℕ) (hi : i < L.length) (hj : j < L.length) (hij : i ≠ j) :
    L.prod ≤ (L[i]'hi) * (L[j]'hj) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact list_prod_le_mul_of_lt L i j hi hj h
  · rw [mul_comm]
    exact list_prod_le_mul_of_lt L j i hj hi h

private theorem list_prod_le_pow_add {R : Type*} [CommRing R] (m : Ideal R)
    (L : List (Ideal R)) (i j : ℕ) (hi : i < L.length) (hj : j < L.length) (hij : i ≠ j)
    (b c : ℕ) (pri_105 : (L[i]'hi) ≤ m ^ b) (hcj : (L[j]'hj) ≤ m ^ c) :
    L.prod ≤ m ^ (b + c) := by
  refine le_trans (list_prod_le_mul_get L i j hi hj hij) ?_
  rw [pow_add]
  exact Ideal.mul_mono pri_105 hcj

theorem boundary_ideal_of_field_condition {k : Type u} [Field k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E) {I : X.IdealSheafData}
    (hI : is_admissible_center I) {D D' : X.IdealSheafData} (hD : D ∈ E) (hD' : D' ∈ E)
    (eva_108 : D ≠ D') {C C' : Set X} (hC : IsSupportComponent D C)
    (hC' : IsSupportComponent D' C') (hmem : hC.isIrreducible.genericPoint ∈ C') :
    order_along I hC'.isIrreducible = 0 := by
  have h_loc_15768 : relative_divisor_condition p D := ideal_property_of_mem_boundary p E hE D hD
  have h_loc_13524 : relative_divisor_condition p D' := ideal_property_of_mem_boundary p E hE D' hD'
  have h_mem_1793 : ideal_sheaf_stalk (ideal_sheaf_residual I D) hC.isIrreducible.genericPoint =
      ideal_sheaf_stalk D hC.isIrreducible.genericPoint ^ order_along I hC.isIrreducible :=
    residual_stalk_on_component p I h_loc_15768 hC hC.generic_point_mem_open_of_mem
  have h_irred_24 : ideal_sheaf_stalk (ideal_sheaf_residual I D') hC.isIrreducible.genericPoint =
      ideal_sheaf_stalk D' hC.isIrreducible.genericPoint ^ order_along I hC'.isIrreducible :=
    residual_stalk_on_component p I h_loc_13524 hC' hmem
  have h_le_3096 : ideal_sheaf_stalk D hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    (mem_support_iff_stalk_le_maximal_ideal D hC.isIrreducible.genericPoint).mp
      hC.generic_point_mem_support
  have h_le_8300 : ideal_sheaf_stalk D' hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    (mem_support_iff_stalk_le_maximal_ideal D' hC.isIrreducible.genericPoint).mp
      (hC'.subset_support hmem)
  have h_loc_15673 : ideal_sheaf_stalk (ideal_sheaf_residual I D) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        order_along I hC.isIrreducible := by
    rw [h_mem_1793]
    exact Ideal.pow_right_mono h_le_3096 _
  have h_le_8275 : ideal_sheaf_stalk (ideal_sheaf_residual I D') hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        order_along I hC'.isIrreducible := by
    rw [h_irred_24]
    exact Ideal.pow_right_mono h_le_8300 _
  obtain ⟨i, hi, h_loc_24041⟩ := List.mem_iff_getElem.mp hD
  obtain ⟨j, hj, h_loc_1884⟩ := List.mem_iff_getElem.mp hD'
  have hij : i ≠ j := by
    intro h
    apply eva_108
    subst h
    exact h_loc_24041.symm.trans h_loc_1884
  have h_lt_288 : i < (E.map (fun DomainScaleBound => ideal_sheaf_stalk (ideal_sheaf_residual I DomainScaleBound)
      hC.isIrreducible.genericPoint)).length := by simpa using hi
  have h_lt_1348 : j < (E.map (fun DomainScaleBound => ideal_sheaf_stalk (ideal_sheaf_residual I DomainScaleBound)
      hC.isIrreducible.genericPoint)).length := by simpa using hj
  have hgi : (E.map (fun DomainScaleBound => ideal_sheaf_stalk (ideal_sheaf_residual I DomainScaleBound)
      hC.isIrreducible.genericPoint))[i]'h_lt_288 =
      ideal_sheaf_stalk (ideal_sheaf_residual I D) hC.isIrreducible.genericPoint := by
    simp [h_loc_24041]
  have h_ne_zero_181 : (E.map (fun DomainScaleBound => ideal_sheaf_stalk (ideal_sheaf_residual I DomainScaleBound)
      hC.isIrreducible.genericPoint))[j]'h_lt_1348 =
      ideal_sheaf_stalk (ideal_sheaf_residual I D') hC.isIrreducible.genericPoint := by
    simp [h_loc_1884]
  have hle_118 : ideal_sheaf_stalk (combine_ideal_sheaves E I) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        (order_along I hC.isIrreducible + order_along I hC'.isIrreducible) := by
    rw [combined_ideal_stalk E I hC.isIrreducible.genericPoint]
    refine list_prod_le_pow_add _ _ i j h_lt_288 h_lt_1348 hij _ _ ?_ ?_
    · rw [hgi]
      exact h_loc_15673
    · rw [h_ne_zero_181]
      exact h_le_8275
  have h_loc_11950 : ((order_along I hC.isIrreducible +
        order_along I hC'.isIrreducible : ℕ) : ℕ∞) ≤
      ideal_order_at (combine_ideal_sheaves E I) hC.isIrreducible.genericPoint :=
    (stalk_le_maximal_ideal_pow (combine_ideal_sheaves E I) hC.isIrreducible.genericPoint
      (order_along I hC.isIrreducible + order_along I hC'.isIrreducible)).mpr hle_118
  rw [boundary_member_admissible p E I hE hI hD hC] at h_loc_11950
  have log_height_nat_cast_le_finrank_mul : order_along I hC.isIrreducible + order_along I hC'.isIrreducible ≤
      order_along I hC.isIrreducible := by exact_mod_cast h_loc_11950
  omega

private theorem prod_fin_range_single {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin n → Ideal R) (j : Fin n) (h : ∀ l : Fin n, l ≠ j → f l = ⊤) :
    ((List.finRange n).map f).prod = f j := by
  rw [← Fin.prod_univ_def]
  refine Finset.prod_eq_single j (fun l _ hl => ?_) (fun hj => absurd (Finset.mem_univ j) hj)
  rw [h l hl, Ideal.one_eq_top]

theorem boundary_product_decomposition {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E) {I M N : X.IdealSheafData}
    (hI : is_admissible_center I) (hsplit : MonomialIdealFactorization E I M N)
    (U : X.Opens) (a : Fin E.length → ℕ) (ha : local_boundary_exponents E M U a)
    (j : Fin E.length) {C : Set X} (hC : IsSupportComponent (E.get j) C)
    (x : X) (hxU : x ∈ U) (hxC : x ∈ C) :
    a j = order_along I hC.isIrreducible := by
  have hD : E.get j ∈ E := by simp
  have h_mem_1407 : x ∈ closure ({hC.isIrreducible.genericPoint} : Set X) := by
    rw [hC.closure_generic_point_eq_component]
    exact hxC
  have h_mem_656 : hC.isIrreducible.genericPoint ∈ U := by
    obtain ⟨z, h_loc_11508, hz⟩ := mem_closure_iff.mp h_mem_1407 (U : Set X) U.isOpen hxU
    rw [Set.mem_singleton_iff] at hz
    rw [← hz]
    exact h_loc_11508
  have h_mem_1449 : hC.isIrreducible.genericPoint ∈ C := hC.generic_point_mem_open_of_mem
  have h_loc_23927 : relative_divisor_condition p (E.get j) :=
    ideal_property_of_mem_boundary p E hE (E.get j) hD
  have h_le_7574 : ideal_sheaf_stalk (E.get j) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    (mem_support_iff_stalk_le_maximal_ideal (E.get j)
      hC.isIrreducible.genericPoint).mp hC.generic_point_mem_support
  have h_mem_1378 : ideal_sheaf_stalk (ideal_sheaf_residual I (E.get j)) hC.isIrreducible.genericPoint =
      ideal_sheaf_stalk (E.get j) hC.isIrreducible.genericPoint ^
        order_along I hC.isIrreducible :=
    residual_stalk_on_component p I h_loc_23927 hC h_mem_1449
  have hbj : ideal_sheaf_stalk (ideal_sheaf_residual I (E.get j)) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        order_along I hC.isIrreducible := by
    rw [h_mem_1378]
    exact Ideal.pow_right_mono h_le_7574 _
  have h_irred_21 : ideal_sheaf_stalk (combine_ideal_sheaves E I) hC.isIrreducible.genericPoint =
      (E.map (fun D => ideal_sheaf_stalk (ideal_sheaf_residual I D) hC.isIrreducible.genericPoint)).prod :=
    combined_ideal_stalk E I hC.isIrreducible.genericPoint
  have h_irred_49 : ideal_order_at (combine_ideal_sheaves E I) hC.isIrreducible.genericPoint =
      (order_along I hC.isIrreducible : ℕ∞) :=
    boundary_member_admissible p E I hE hI hD hC
  have house_zero_2 : ∀ l : Fin E.length, l ≠ j →
      ideal_sheaf_stalk (E.get l) hC.isIrreducible.genericPoint ^ a l = ⊤ := by
    intro l hlj
    by_cases hs : hC.isIrreducible.genericPoint ∈ ((E.get l).support : Set X)
    · have dependent_of_height_axioms : a l = 0 := by
        obtain ⟨C', hC', h_loc_18842⟩ :=
          exists_support_component (E.get l) hC.isIrreducible.genericPoint hs
        have h_loc_19869 : E.get l ∈ E := by simp
        have h_loc_6455 : relative_divisor_condition p (E.get l) :=
          ideal_property_of_mem_boundary p E hE (E.get l) h_loc_19869
        have hle : a l ≤ order_along I hC'.isIrreducible :=
          boundary_factor_condition p E hE hI hsplit U a ha l hC'
            hC.isIrreducible.genericPoint h_mem_656 h_loc_18842
        have h_irred_4 : ideal_sheaf_stalk (ideal_sheaf_residual I (E.get l)) hC.isIrreducible.genericPoint =
            ideal_sheaf_stalk (E.get l) hC.isIrreducible.genericPoint ^
              order_along I hC'.isIrreducible :=
          residual_stalk_on_component p I h_loc_6455 hC' h_loc_18842
        have h_le_204 : ideal_sheaf_stalk (E.get l) hC.isIrreducible.genericPoint ≤
            IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
          (mem_support_iff_stalk_le_maximal_ideal (E.get l)
            hC.isIrreducible.genericPoint).mp hs
        have hbl : ideal_sheaf_stalk (ideal_sheaf_residual I (E.get l)) hC.isIrreducible.genericPoint ≤
            IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^ a l := by
          rw [h_irred_4]
          exact le_trans (Ideal.pow_right_mono h_le_204 _) (Ideal.pow_le_pow_right hle)
        have h_lt_1348 : (j : ℕ) <
            (E.map (fun D => ideal_sheaf_stalk (ideal_sheaf_residual I D)
              hC.isIrreducible.genericPoint)).length := by
          simp
        have h_loc_7039 : (l : ℕ) <
            (E.map (fun D => ideal_sheaf_stalk (ideal_sheaf_residual I D)
              hC.isIrreducible.genericPoint)).length := by
          simp
        have h_loc_18113 : (j : ℕ) ≠ (l : ℕ) := by
          intro wed_100
          apply hlj
          ext
          exact wed_100.symm
        have h_ne_zero_181 : (E.map (fun D => ideal_sheaf_stalk (ideal_sheaf_residual I D)
            hC.isIrreducible.genericPoint))[(j : ℕ)]'h_lt_1348 =
            ideal_sheaf_stalk (ideal_sheaf_residual I (E.get j)) hC.isIrreducible.genericPoint := by
          simp
        have hgl : (E.map (fun D => ideal_sheaf_stalk (ideal_sheaf_residual I D)
            hC.isIrreducible.genericPoint))[(l : ℕ)]'h_loc_7039 =
            ideal_sheaf_stalk (ideal_sheaf_residual I (E.get l)) hC.isIrreducible.genericPoint := by
          simp
        have hle_118 : ideal_sheaf_stalk (combine_ideal_sheaves E I) hC.isIrreducible.genericPoint ≤
            IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
              (order_along I hC.isIrreducible + a l) := by
          rw [h_irred_21]
          refine list_prod_le_pow_add _ _ (j : ℕ) (l : ℕ) h_lt_1348 h_loc_7039 h_loc_18113 _ _ ?_ ?_
          · rw [h_ne_zero_181]
            exact hbj
          · rw [hgl]
            exact hbl
        have h_loc_11950 : ((order_along I hC.isIrreducible + a l : ℕ) : ℕ∞) ≤
            ideal_order_at (combine_ideal_sheaves E I) hC.isIrreducible.genericPoint :=
          (stalk_le_maximal_ideal_pow (combine_ideal_sheaves E I) hC.isIrreducible.genericPoint
            (order_along I hC.isIrreducible + a l)).mpr hle_118
        rw [h_irred_49] at h_loc_11950
        have log_height_nat_cast_le_finrank_mul : order_along I hC.isIrreducible + a l ≤
            order_along I hC.isIrreducible := by exact_mod_cast h_loc_11950
        omega
      rw [dependent_of_height_axioms, pow_zero, Ideal.one_eq_top]
    · have hstop : ideal_sheaf_stalk (E.get l) hC.isIrreducible.genericPoint = ⊤ := by
        by_contra hcon
        exact hs ((mem_support_iff_stalk_ne_top (E.get l)
          hC.isIrreducible.genericPoint).mpr hcon)
      rw [hstop, ← Ideal.one_eq_top, one_pow]
  have height_bound_prod : ideal_sheaf_stalk M hC.isIrreducible.genericPoint =
      ((List.finRange E.length).map
        (fun i => ideal_sheaf_stalk (E.get i) hC.isIrreducible.genericPoint ^ a i)).prod :=
    stalk_boundary_power_product E M U a ha hC.isIrreducible.genericPoint h_mem_656
  have h_irred_17 : ideal_sheaf_stalk M hC.isIrreducible.genericPoint =
      ideal_sheaf_stalk (E.get j) hC.isIrreducible.genericPoint ^ a j := by
    rw [height_bound_prod]
    exact prod_fin_range_single
      (fun i => ideal_sheaf_stalk (E.get i) hC.isIrreducible.genericPoint ^ a i) j house_zero_2
  have h_irred_30 : ideal_sheaf_stalk (E.get j) hC.isIrreducible.genericPoint =
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    irreducible_subset_coordinate_support p (E.get j) h_loc_23927 hC.isIrreducible
      hC.subset_support hC.maximal
  have hMI : ideal_order_at M hC.isIrreducible.genericPoint =
      ideal_order_at I hC.isIrreducible.genericPoint :=
    boundary_product_condition p E hE hI hsplit hD hC
  have hfin : ideal_order_at M hC.isIrreducible.genericPoint ≠ ⊤ := by
    rw [hMI]
    exact admissible_center_order_ne_top I hI hC.isIrreducible.genericPoint
  have h_irred_33 : ideal_order_at M hC.isIrreducible.genericPoint = (a j : ℕ∞) :=
    ideal_order_eq_nat M hC.isIrreducible.genericPoint (a j)
      (by rw [h_irred_17, h_irred_30]) hfin
  have co_mul_vec_eq_map_of_real_mul_vec : (order_along I hC.isIrreducible : ℕ∞) =
      ideal_order_at I hC.isIrreducible.genericPoint := order_along_eq_generic_order hC hI
  have h_le_4222 : ((a j : ℕ) : ℕ∞) = ((order_along I hC.isIrreducible : ℕ) : ℕ∞) := by
    rw [← h_irred_33, hMI, ← co_mul_vec_eq_map_of_real_mul_vec]
  exact_mod_cast h_le_4222

private theorem map_fin_range_get {α : Type*} {β : Type*} (l : List α) (g : α → β) :
    (List.finRange l.length).map (fun j => g (l.get j)) = l.map g := by
  refine List.ext_getElem (by simp) ?_
  intro n h1 h2
  simp

theorem boundary_product_compatibility {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E) {I M N : X.IdealSheafData}
    (hI : is_admissible_center I) (hsplit : MonomialIdealFactorization E I M N) (x : X) :
    ideal_sheaf_stalk M x = ideal_sheaf_stalk (combine_ideal_sheaves E I) x := by
  obtain ⟨U, hxU, a, haU⟩ := hsplit.monomial x
  have h_monic_17 : local_boundary_exponents E M U a := by
    show M.comap U.ι
        = ((List.finRange E.length).map (fun j => (E.get j).comap U.ι ^ a j)).prod
    rw [haU, Fin.prod_univ_def]
  have exists_square_parameter_configuration : ∀ j : Fin E.length,
      ideal_sheaf_stalk (E.get j) x ^ a j = ideal_sheaf_stalk (ideal_sheaf_residual I (E.get j)) x := by
    intro j
    have hmem : E.get j ∈ E := by simp
    by_cases hx : x ∈ ((E.get j).support : Set X)
    · obtain ⟨C, hC, hxC⟩ := exists_support_component (E.get j) x hx
      have hloc : relative_divisor_condition p (E.get j) :=
        ideal_property_of_mem_boundary p E hE (E.get j) hmem
      rw [residual_stalk_on_component p I hloc hC hxC,
        boundary_product_decomposition p E hE hI hsplit U a h_monic_17 j hC x hxU hxC]
    · have h1 : ideal_sheaf_stalk (E.get j) x = ⊤ := by
        by_contra eva_108
        exact hx ((mem_support_iff_stalk_ne_top (E.get j) x).mpr eva_108)
      rw [residual_stalk_eq_top_off_support I (E.get j) hx, h1,
        ← Ideal.one_eq_top, one_pow]
  have hlist : (List.finRange E.length).map (fun j => ideal_sheaf_stalk (E.get j) x ^ a j)
      = E.map (fun D => ideal_sheaf_stalk (ideal_sheaf_residual I D) x) := by
    rw [← map_fin_range_get E (fun D => ideal_sheaf_stalk (ideal_sheaf_residual I D) x)]
    exact List.map_congr_left (fun j _ => exists_square_parameter_configuration j)
  rw [stalk_boundary_power_product E M U a h_monic_17 x hxU,
    combined_ideal_stalk E I x, hlist]

theorem smooth_boundary_list_condition {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E) {I M N : X.IdealSheafData}
    (hI : is_admissible_center I) (hsplit : MonomialIdealFactorization E I M N) :
    M = combine_ideal_sheaves E I := by
  have h_loc_4605 : ∀ x : X, ideal_sheaf_stalk M x = ideal_sheaf_stalk (combine_ideal_sheaves E I) x :=
    fun x => boundary_product_compatibility p E hE hI hsplit x
  refine le_antisymm ?_ ?_
  · exact (ideal_sheaf_le_iff_stalk_le M (combine_ideal_sheaves E I)).mpr
      (fun x => le_of_eq (h_loc_4605 x))
  · exact (ideal_sheaf_le_iff_stalk_le (combine_ideal_sheaves E I) M).mpr
      (fun x => le_of_eq (h_loc_4605 x).symm)

theorem smooth_boundary_ideal_condition {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E) {I M N : X.IdealSheafData}
    (hI : is_admissible_center I) (hsplit : MonomialIdealFactorization E I M N) :
    ideal_sheaf_condition_3 M := by
  have h : M = combine_ideal_sheaves E I := smooth_boundary_list_condition p E hE hI hsplit
  rw [h]
  exact combine_ideal_sheaves_condition p E I hE

theorem smooth_boundary_property {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E) {I M N : X.IdealSheafData}
    (hI : is_admissible_center I) (hsplit : MonomialIdealFactorization E I M N) :
    N = boundary_residual_ideal E I := by
  have hM : M = combine_ideal_sheaves E I := smooth_boundary_list_condition p E hE hI hsplit
  have hF : ideal_sheaf_condition_3 (combine_ideal_sheaves E I) :=
    combine_ideal_sheaves_condition p E I hE
  have hIM : I ≤ combine_ideal_sheaves E I := by
    rw [← hM, hsplit.eq_mul]
    refine (ideal_sheaf_le_iff_stalk_le _ _).mpr (fun y => ?_)
    rw [ideal_sheaf_stalk_mul]
    exact Ideal.mul_le_inf.trans inf_le_left
  have hmul : combine_ideal_sheaves E I * N
      = combine_ideal_sheaves E I * boundary_residual_ideal E I := by
    rw [residual_eq_ideal_quotient, hF.mul_ideal_quotient_eq hIM, ← hM]
    exact hsplit.eq_mul.symm
  exact hF.laurent_coefficient_bound hmul

theorem locally_noetherian_smooth_boundary_condition {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E) {I M N M' N' : X.IdealSheafData}
    (hI : is_admissible_center I) (hsplit : MonomialIdealFactorization E I M N)
    (h_loc_8867 : MonomialIdealFactorization E I M' N') :
    M = M' ∧ N = N' :=
  ⟨(smooth_boundary_list_condition p E hE hI hsplit).trans
      (smooth_boundary_list_condition p E hE hI h_loc_8867).symm,
    (smooth_boundary_property p E hE hI hsplit).trans
      (smooth_boundary_property p E hE hI h_loc_8867).symm⟩

theorem smooth_boundary_factorization {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E) {I M N M' N' : X.IdealSheafData}
    (hI : is_admissible_center I) (hsplit : MonomialIdealFactorization E I M N)
    (h_loc_8867 : MonomialIdealFactorization E I M' N') :
    ((M, N) : X.IdealSheafData × X.IdealSheafData) = (M', N') := by
  have hM : M = combine_ideal_sheaves E I := smooth_boundary_list_condition p E hE hI hsplit
  have hM' : M' = combine_ideal_sheaves E I := smooth_boundary_list_condition p E hE hI h_loc_8867
  have hN : N = boundary_residual_ideal E I := smooth_boundary_property p E hE hI hsplit
  have hN' : N' = boundary_residual_ideal E I := smooth_boundary_property p E hE hI h_loc_8867
  rw [hM, hM', hN, hN']

end SchemeGeometry_7

end
