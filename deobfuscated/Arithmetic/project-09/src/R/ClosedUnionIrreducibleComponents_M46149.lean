import Mathlib
import R.KernelFlatBaseChange_M04974
import R.MapComapClosedImmersion_M18840

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7

variable {α : Type*} [TopologicalSpace α]

private theorem radical_ker_of_reduced_1 {R S : Type*} [CommRing R] [CommRing S] [_root_.IsReduced S]
    (φ : R →+* S) : (RingHom.ker φ).radical = RingHom.ker φ := by
  refine le_antisymm ?_ Ideal.le_radical
  rintro x ⟨n, hn⟩
  rw [RingHom.mem_ker] at hn ⊢
  have hx : φ x ^ n = 0 := by rw [← map_pow]; exact hn
  exact IsNilpotent.eq_zero ⟨n, hx⟩

theorem closed_union_irreducible_components_1 [NoetherianSpace α]
    {S : Set (Set α)} (hS : S ⊆ irreducibleComponents α) :
    IsClosed (⋃₀ S) := by
  have hfin : S.Finite :=
    Set.Finite.subset (by apply NoetherianSpace.finite_irreducibleComponents) hS
  rw [Set.sUnion_eq_biUnion]
  refine hfin.isClosed_biUnion ?_
  intro s hs
  apply isClosed_of_mem_irreducibleComponents
  exact hS hs

theorem is_open_compl_remaining_components [NoetherianSpace α]
    (S : Set (Set α)) :
    IsOpen ((⋃₀ (irreducibleComponents α \ S))ᶜ) :=
  (closed_union_irreducible_components_1 Set.sdiff_subset).isOpen_compl

theorem compl_union_remaining_components_subset (S : Set (Set α)) :
    (⋃₀ (irreducibleComponents α \ S))ᶜ ⊆ ⋃₀ S := by
  intro x hx
  rw [Set.mem_compl_iff] at hx
  have hmem : x ∈ irreducibleComponent x := by apply mem_irreducibleComponent
  have hcomp : irreducibleComponent x ∈ irreducibleComponents α := by
    apply irreducibleComponent_mem_irreducibleComponents
  by_cases hC : irreducibleComponent x ∈ S
  · exact ⟨irreducibleComponent x, hC, hmem⟩
  · exact (hx ⟨irreducibleComponent x, ⟨hcomp, hC⟩, hmem⟩).elim

theorem closure_compl_remaining_components [NoetherianSpace α]
    {S : Set (Set α)} (hS : S ⊆ irreducibleComponents α) :
    closure ((⋃₀ (irreducibleComponents α \ S))ᶜ) = ⋃₀ S := by
  have h_mem_1063 : IsClosed (⋃₀ (irreducibleComponents α \ S)) :=
    closed_union_irreducible_components_1 Set.sdiff_subset
  apply Set.Subset.antisymm
  · exact closure_minimal (compl_union_remaining_components_subset S)
      (closed_union_irreducible_components_1 hS)
  · rintro x ⟨C, hCS, hxC⟩
    have h_loc_24457 : C ∈ irreducibleComponents α := hS hCS
    have h_loc_18062 : IsIrreducible C := h_loc_24457.1
    have hnot : ¬ C ⊆ ⋃₀ (irreducibleComponents α \ S) := by
      intro hsub
      have hfin : (irreducibleComponents α \ S).Finite :=
        Set.Finite.subset (by apply NoetherianSpace.finite_irreducibleComponents)
          Set.sdiff_subset
      obtain ⟨D, hD, hCD⟩ := isIrreducible_iff_sUnion_isClosed.mp h_loc_18062 hfin.toFinset
        (fun z hz => isClosed_of_mem_irreducibleComponents z (hfin.mem_toFinset.mp hz).1)
        (by rwa [hfin.coe_toFinset])
      have hD' : D ∈ irreducibleComponents α \ S := hfin.mem_toFinset.mp hD
      have h_le_1179 : D ⊆ C := h_loc_24457.2 hD'.1.1 hCD
      exact hD'.2 (by rw [Set.Subset.antisymm h_le_1179 hCD]; exact hCS)
    obtain ⟨y, h_loc_14410, h_loc_17408⟩ := Set.not_subset.mp hnot
    rw [mem_closure_iff]
    intro o ho hxo
    obtain ⟨z, hz, h_ne_208, h_loc_568⟩ := h_loc_18062.2 o (⋃₀ (irreducibleComponents α \ S))ᶜ ho
      h_mem_1063.isOpen_compl ⟨x, hxC, hxo⟩ ⟨y, h_loc_14410, h_loc_17408⟩
    exact ⟨z, h_ne_208, h_loc_568⟩

theorem vanishing_ideal_congr {X : Scheme.{u}} {Z₁ Z₂ : Closeds ↥X}
    (h : (Z₁ : Set ↥X) = (Z₂ : Set ↥X)) :
    Scheme.IdealSheafData.vanishingIdeal Z₁ = Scheme.IdealSheafData.vanishingIdeal Z₂ := by
  have int_109 : Z₁ = Z₂ := SetLike.coe_injective h
  rw [int_109]

def component_open (X : Scheme.{u}) [NoetherianSpace ↥X] (S : Set (Set ↥X)) : X.Opens :=
  ⟨(⋃₀ (irreducibleComponents ↥X \ S))ᶜ,
    is_open_compl_remaining_components S⟩

@[simp]
theorem coe_component_open (X : Scheme.{u}) [NoetherianSpace ↥X] (S : Set (Set ↥X)) :
    (component_open X S : Set ↥X) = (⋃₀ (irreducibleComponents ↥X \ S))ᶜ :=
  rfl

private theorem radical_scheme_ker_of_reduced {X Y : Scheme.{u}} (g : X ⟶ Y)
    [AlgebraicGeometry.IsReduced X] :
    (Scheme.Hom.ker g).radical = Scheme.Hom.ker g := by
  refine le_antisymm ?_ (Scheme.IdealSheafData.le_radical _)
  show (Scheme.Hom.ker g).radical ≤
    Scheme.IdealSheafData.ofIdeals fun U => RingHom.ker (CommRingCat.Hom.hom (g.app U.1))
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
  intro U
  have := AlgebraicGeometry.IsReduced.component_reduced (X := X) (g ⁻¹ᵁ U.1)
  have hle : (Scheme.Hom.ker g).ideal U ≤ RingHom.ker (CommRingCat.Hom.hom (g.app U.1)) := by
    unfold AlgebraicGeometry.Scheme.Hom.ker
    exact Scheme.IdealSheafData.ideal_ofIdeals_le _ U
  rw [Scheme.IdealSheafData.radical_ideal]
  calc ((Scheme.Hom.ker g).ideal U).radical
      ≤ (RingHom.ker (CommRingCat.Hom.hom (g.app U.1))).radical := Ideal.radical_mono hle
    _ = RingHom.ker (CommRingCat.Hom.hom (g.app U.1)) := radical_ker_of_reduced_1 _

private theorem ker_eq_vanishing_ideal_of_range {X Y : Scheme.{u}} (g : X ⟶ Y)
    [AlgebraicGeometry.IsReduced X] {Z : Closeds ↥Y}
    (int_109 : ((Scheme.Hom.ker g).support : Set ↥Y) = (Z : Set ↥Y)) :
    Scheme.Hom.ker g = Scheme.IdealSheafData.vanishingIdeal Z := by
  rw [← vanishing_ideal_congr int_109, Scheme.IdealSheafData.vanishingIdeal_support,
    radical_scheme_ker_of_reduced g]

theorem flat_preimage_components {X X' : Scheme.{u}} (f : X' ⟶ X)
    [AlgebraicGeometry.IsReduced X] [AlgebraicGeometry.IsReduced X']
    [NoetherianSpace ↥X] [NoetherianSpace ↥X'] [AlgebraicGeometry.Flat f]
    {S : Set (Set ↥X)} (hS : S ⊆ irreducibleComponents ↥X)
    {Z : Closeds ↥X} (int_109 : (Z : Set ↥X) = ⋃₀ S)
    {Z' : Closeds ↥X'} (hZ' : (Z' : Set ↥X') = f.base ⁻¹' (⋃₀ S)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap f =
      Scheme.IdealSheafData.vanishingIdeal Z' := by
  have tangent_size_one_of_height_axioms : QuasiCompact (component_open X S).ι :=
    ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩
  have rat_norm_inv_two_le_one : QuasiCompact (f ⁻¹ᵁ component_open X S).ι :=
    ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩
  have h_loc_21381 : closure ((component_open X S : X.Opens) : Set ↥X) = (Z : Set ↥X) := by
    rw [coe_component_open, int_109]
    exact closure_compl_remaining_components hS
  have h1 : (component_open X S).ι.ker = Scheme.IdealSheafData.vanishingIdeal Z := by
    apply ker_eq_vanishing_ideal_of_range
    rw [Scheme.Hom.support_ker, ← h_loc_21381]
    congr 1
    exact Scheme.Opens.range_ι _
  have h_loc_14461 :
      closure ((f ⁻¹ᵁ component_open X S : X'.Opens) : Set ↥X') = (Z' : Set ↥X') := by
    have nonvanishing_on_closed_ball_of_frequently : IsClosed (⇑f.base ⁻¹' (⋃₀ S)) := by
      rw [← hZ']; exact Z'.2
    rw [hZ']
    show closure (⇑f.base ⁻¹' ((⋃₀ (irreducibleComponents ↥X \ S))ᶜ))
        = ⇑f.base ⁻¹' (⋃₀ S)
    apply Set.Subset.antisymm
    · exact closure_minimal
        (Set.preimage_mono (compl_union_remaining_components_subset S)) nonvanishing_on_closed_ball_of_frequently
    · intro x' hx'
      have hx'' : f.base x' ∈ ⋃₀ S := hx'
      obtain ⟨C, hCS, hfx⟩ := hx''
      have h_loc_24457 : C ∈ irreducibleComponents ↥X := hS hCS
      obtain ⟨η, hη⟩ :=
        QuasiSober.sober h_loc_24457.1 (isClosed_of_mem_irreducibleComponents C h_loc_24457)
      have h_mem_656 : η ∈ (⋃₀ (irreducibleComponents ↥X \ S))ᶜ := by
        rintro ⟨D, ⟨h_arg_193, h_mem_2232⟩, h_loc_7175⟩
        have hCD : C ⊆ D := by
          rw [← hη]
          exact (isClosed_of_mem_irreducibleComponents D h_arg_193).closure_subset_iff.mpr
            (Set.singleton_subset_iff.mpr h_loc_7175)
        have h_le_1179 : D ⊆ C := h_loc_24457.2 h_arg_193.1 hCD
        exact h_mem_2232 (Set.Subset.antisymm hCD h_le_1179 ▸ hCS)
      have hspec : η ⤳ f.base x' := by
        rw [specializes_iff_mem_closure, hη]
        exact hfx
      obtain ⟨y', h_arg_13560, h_arg_13427⟩ := AlgebraicGeometry.Flat.generalizingMap f hspec
      have h_mem_2101 : f.base y' ∈ ((⋃₀ (irreducibleComponents ↥X \ S))ᶜ) := by
        rw [h_arg_13427]; exact h_mem_656
      have h_mem_1126 : y' ∈ (⇑f.base ⁻¹' ((⋃₀ (irreducibleComponents ↥X \ S))ᶜ)) := h_mem_2101
      exact closure_mono (Set.singleton_subset_iff.mpr h_mem_1126)
        (specializes_iff_mem_closure.mp h_arg_13560)
  have h2 : (f ⁻¹ᵁ component_open X S).ι.ker = Scheme.IdealSheafData.vanishingIdeal Z' := by
    apply ker_eq_vanishing_ideal_of_range
    rw [Scheme.Hom.support_ker, ← h_loc_14461]
    congr 1
    exact Scheme.Opens.range_ι _
  have hpb := isPullback_morphismRestrict f (component_open X S)
  have h4 := kernel_flat_base_change hpb
  rw [← h1, ← h2, h4]

end SchemeGeometry_7
