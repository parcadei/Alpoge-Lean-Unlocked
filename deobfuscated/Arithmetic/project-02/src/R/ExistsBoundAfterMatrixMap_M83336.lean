import Mathlib
import R.CoordinateHyperplaneIdeal_M00076
import R.LaurentCoefficientBound_M09965
import R.IsSupportComponent_M42499
import R.MemSupportComapOfMemSupport_M17658
import R.IdealPropertyOfMemBoundary_M94147
import R.MonomialIdealFactorization_M04777

open AlgebraicGeometry CategoryTheory

universe u

namespace SchemeGeometry_7

variable {X Y : Scheme.{u}}

private theorem comap_finset_prod_1 {ι : Type*} (s : Finset ι) (F : ι → X.IdealSheafData)
    (h : Y ⟶ X) : (∏ i ∈ s, F i).comap h = ∏ i ∈ s, (F i).comap h := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, Scheme.IdealSheafData.ideal_sheaf_comap_mul, ih]

theorem comap_restrict_eq (h : Y ⟶ X) (J : X.IdealSheafData) (U : X.Opens) :
    (J.comap h).comap (h ⁻¹ᵁ U).ι = (J.comap U.ι).comap (h ∣_ U) := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]

theorem support_comap_subset_boundary (h : Y ⟶ X) (E : List X.IdealSheafData)
    (M : X.IdealSheafData) (hM : (M.support : Set X) ⊆ ⋃ D ∈ E, (D.support : Set X)) :
    ((M.comap h).support : Set Y) ⊆
      ⋃ D ∈ E.map (fun D : X.IdealSheafData => D.comap h), (D.support : Set Y) := by
  intro y hy
  have hy' : h.base y ∈ (M.support : Set X) := Scheme.IdealSheafData.mem_support_comap_of_mem_support.mp hy
  obtain ⟨D, hD, h_mem_1263⟩ := Set.mem_iUnion₂.mp (hM hy')
  refine Set.mem_iUnion₂.mpr ⟨D.comap h, List.mem_map.mpr ⟨D, hD, rfl⟩, ?_⟩
  exact Scheme.IdealSheafData.mem_support_comap_of_mem_support.mpr h_mem_1263

theorem boundary_ideal_condition_1.exi_108 {E : List X.IdealSheafData} {M : X.IdealSheafData}
    (hM : boundary_ideal_condition_1 E M) (h : Y ⟶ X) :
    boundary_ideal_condition_1 (E.map (fun D : X.IdealSheafData => D.comap h)) (M.comap h) := by
  intro y
  obtain ⟨U, hU, a, ha⟩ := hM (h.base y)
  have hlen : (E.map (fun D : X.IdealSheafData => D.comap h)).length = E.length := by simp
  refine ⟨h ⁻¹ᵁ U, hU, fun i => a (Fin.cast hlen i), ?_⟩
  have h_loc_13102 : ∀ i : Fin (E.map (fun D : X.IdealSheafData => D.comap h)).length,
      (E.map (fun D : X.IdealSheafData => D.comap h)).get i
        = (E.get (Fin.cast hlen i)).comap h := by
    intro i
    simp [List.get_eq_getElem]
  have h_loc_5629 : ∀ i : Fin E.length,
      (((E.get i).comap U.ι) ^ a i).comap (h ∣_ U)
        = ((E.get i).comap h).comap (h ⁻¹ᵁ U).ι ^ a i := by
    intro i
    rw [Scheme.IdealSheafData.comap_pow, ← comap_restrict_eq h (E.get i) U]
  have height_bound_prod : (∏ i : Fin E.length, (((E.get i).comap U.ι) ^ a i).comap (h ∣_ U))
      = ∏ i : Fin E.length, ((E.get i).comap h).comap (h ⁻¹ᵁ U).ι ^ a i :=
    Finset.prod_congr rfl (fun i _ => h_loc_5629 i)
  rw [comap_restrict_eq h M U, ha, comap_finset_prod_1, height_bound_prod,
    ← Fin.prod_congr'
      (fun j : Fin E.length => ((E.get j).comap h).comap (h ⁻¹ᵁ U).ι ^ a j) hlen]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [h_loc_13102 i]

theorem boundary_component_comap (h : Y ⟶ X) (hg : GeneralizingMap (fun y : Y => h.base y))
    (E : List X.IdealSheafData) (N : X.IdealSheafData)
    (hN : ∀ D ∈ E, ∀ C : Set X, IsIrreducible C → C ⊆ (D.support : Set X) →
      (∀ C' : Set X, IsIrreducible C' → C' ⊆ (D.support : Set X) → C ⊆ C' → C' ⊆ C) →
      ¬ C ⊆ (N.support : Set X)) :
    ∀ D ∈ E.map (fun D : X.IdealSheafData => D.comap h), ∀ C : Set Y, IsIrreducible C →
      C ⊆ (D.support : Set Y) →
      (∀ C' : Set Y, IsIrreducible C' → C' ⊆ (D.support : Set Y) → C ⊆ C' → C' ⊆ C) →
      ¬ C ⊆ ((N.comap h).support : Set Y) := by
  rintro D' hD' C hC h_subset_78 h_le_3171 h_le_1955
  obtain ⟨D, hD, h_loc_1639⟩ := List.mem_map.mp hD'
  have h_loc_17824 : D' = D.comap h := h_loc_1639.symm
  subst h_loc_17824
  have h_loc_16356 : IsClosed C := by
    rw [← closure_subset_iff_isClosed]
    exact h_le_3171 (closure C) hC.closure
      (closure_minimal h_subset_78 (D.comap h).support.isClosed) subset_closure
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC h_loc_16356
  have h_mem_934 : ξ ∈ C := by
    rw [← hξ]
    exact subset_closure (Set.mem_singleton ξ)
  have hxD : h.base ξ ∈ (D.support : Set X) :=
    Scheme.IdealSheafData.mem_support_comap_of_mem_support.mp (h_subset_78 h_mem_934)
  have h_loc_6434 : h.base ξ ∈ (N.support : Set X) :=
    Scheme.IdealSheafData.mem_support_comap_of_mem_support.mp (h_le_1955 h_mem_934)
  refine hN D hD (closure ({h.base ξ} : Set X)) isIrreducible_singleton.closure
    (closure_minimal (Set.singleton_subset_iff.mpr hxD) D.support.isClosed) ?_
    (closure_minimal (Set.singleton_subset_iff.mpr h_loc_6434) N.support.isClosed)
  intro C'' hC'' h_arg_13377 hsub
  obtain ⟨η, hη⟩ := QuasiSober.sober hC''.closure isClosed_closure
  have h_mem_1686 : η ∈ closure C'' := by
    rw [← hη]
    exact subset_closure (Set.mem_singleton η)
  have h_loc_7175 : η ∈ (D.support : Set X) :=
    closure_minimal h_arg_13377 D.support.isClosed h_mem_1686
  have h_loc_21340 : η ⤳ h.base ξ := by
    refine specializes_iff_mem_closure.mpr ?_
    rw [hη]
    exact subset_closure (hsub (subset_closure (Set.mem_singleton _)))
  obtain ⟨coordinate_values, h_loc_4874, h_arg_8520⟩ := hg h_loc_21340
  have h_loc_5974 : h.base coordinate_values = η := h_arg_8520
  have h_mem_2290 : coordinate_values ∈ ((D.comap h).support : Set Y) := by
    refine Scheme.IdealSheafData.mem_support_comap_of_mem_support.mpr ?_
    rw [h_loc_5974]
    exact h_loc_7175
  have h_mem_1736 : closure ({coordinate_values} : Set Y) ⊆ ((D.comap h).support : Set Y) :=
    closure_minimal (Set.singleton_subset_iff.mpr h_mem_2290) (D.comap h).support.isClosed
  have h_subset_47 : C ⊆ closure ({coordinate_values} : Set Y) := by
    rw [← hξ]
    exact closure_minimal
      (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp h_loc_4874)) isClosed_closure
  have h_le_4222 : closure ({coordinate_values} : Set Y) ⊆ C :=
    h_le_3171 (closure ({coordinate_values} : Set Y)) isIrreducible_singleton.closure h_mem_1736 h_subset_47
  have h_mem_476 : coordinate_values ∈ C := h_le_4222 (subset_closure (Set.mem_singleton _))
  have hspec : ξ ⤳ coordinate_values := by
    refine specializes_iff_mem_closure.mpr ?_
    rw [hξ]
    exact h_mem_476
  have h_loc_24545 : h.base ξ ⤳ h.base coordinate_values := hspec.map h.continuous
  have h_mem_2230 : η ∈ closure ({h.base ξ} : Set X) := by
    rw [← h_loc_5974]
    exact specializes_iff_mem_closure.mp h_loc_24545
  intro z hz
  have bounded_integral_weighted_coeff : z ∈ closure C'' := subset_closure hz
  rw [← hη] at bounded_integral_weighted_coeff
  exact closure_minimal (Set.singleton_subset_iff.mpr h_mem_2230) isClosed_closure bounded_integral_weighted_coeff

theorem monomial_factorization_comap_2 (h : Y ⟶ X)
    (hg : GeneralizingMap (fun y : Y => h.base y)) {E : List X.IdealSheafData}
    {I M N : X.IdealSheafData} (hs : MonomialIdealFactorization E I M N) :
    MonomialIdealFactorization (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) where
  eq_mul := by rw [hs.eq_mul, Scheme.IdealSheafData.ideal_sheaf_comap_mul]
  support_subset_union := support_comap_subset_boundary h E M hs.support_subset_union
  monomial := hs.monomial.exi_108 h
  polynomial_reduction_4 := boundary_component_comap h hg E N hs.polynomial_reduction_4

theorem generalizing_map_of_flat (h : Y ⟶ X) [AlgebraicGeometry.Flat h] :
    GeneralizingMap (fun y : Y => h.base y) :=
  AlgebraicGeometry.Flat.generalizingMap h

theorem monomial_factorization_comap_1 (h : Y ⟶ X) [AlgebraicGeometry.Flat h]
    {E : List X.IdealSheafData} {I M N : X.IdealSheafData} (hs : MonomialIdealFactorization E I M N) :
    MonomialIdealFactorization (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) :=
  monomial_factorization_comap_2 h (generalizing_map_of_flat h) hs

theorem monomial_factorization_comap (h : Y ⟶ X) [AlgebraicGeometry.Smooth h]
    {E : List X.IdealSheafData} {I M N : X.IdealSheafData} (hs : MonomialIdealFactorization E I M N) :
    MonomialIdealFactorization (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) := by
  have : AlgebraicGeometry.Flat h := inferInstance
  exact monomial_factorization_comap_1 h hs

namespace MonomialIdealFactorization

theorem monomial_factorization_comap_3 {E : List X.IdealSheafData} {I M N : X.IdealSheafData}
    (hs : MonomialIdealFactorization E I M N) (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] :
    MonomialIdealFactorization (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) :=
  monomial_factorization_comap h hs

end MonomialIdealFactorization

end SchemeGeometry_7
