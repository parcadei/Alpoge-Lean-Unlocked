import Mathlib
import R.MemOrderAtLeastLocus_M29553
import R.MarkedIdealReductionOfTwoLe_M44920

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7

theorem marked_transform_cases {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : MarkedIdealTransform W p I m Mem Z) :
    ((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
      (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
        ((Z.support : Set ↥W) ⊆ order_at_least_locus N μ) ∧ MarkedIdealReduction W p N μ Mem Z) ∨
      (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
        (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
        ∀ (z : ↥W) (hz : z ∈ Z.support),
          MarkedIdealTransform (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
            ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) := by
  cases h with
  | h_arg_5733 h => exact Or.inl h
  | fil_101 hm => exact Or.inr (Or.inl hm)
  | h_arg_4084 M N μ hI hM h_loc_24055 int_109 h_loc_16015 =>
      exact Or.inr (Or.inr (Or.inl ⟨M, N, μ, hI, hM, h_loc_24055, int_109, h_loc_16015⟩))
  | localize U hU h_loc_16015 => exact Or.inr (Or.inr (Or.inr ⟨U, hU, h_loc_16015⟩))

theorem marked_transform_of_cases {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData}
    (h : ((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
      (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
        ((Z.support : Set ↥W) ⊆ order_at_least_locus N μ) ∧ MarkedIdealReduction W p N μ Mem Z) ∨
      (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
        (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
        ∀ (z : ↥W) (hz : z ∈ Z.support),
          MarkedIdealTransform (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
            ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))) :
    MarkedIdealTransform W p I m Mem Z := by
  rcases h with h | h | ⟨M, N, μ, hI, hM, h_loc_24055, int_109, h_loc_16015⟩ | ⟨U, hU, h_loc_16015⟩
  · exact MarkedIdealTransform.h_arg_5733 h
  · exact MarkedIdealTransform.fil_101 h
  · exact MarkedIdealTransform.h_arg_4084 M N μ hI hM h_loc_24055 int_109 h_loc_16015
  · exact MarkedIdealTransform.localize U hU h_loc_16015

theorem marked_ideal_transform_iff {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} :
    MarkedIdealTransform W p I m Mem Z ↔
      (((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
        (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
          ((Z.support : Set ↥W) ⊆ order_at_least_locus N μ) ∧ MarkedIdealReduction W p N μ Mem Z) ∨
        (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
          (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
          ∀ (z : ↥W) (hz : z ∈ Z.support),
            MarkedIdealTransform (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
              ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))) :=
  ⟨marked_transform_cases, marked_transform_of_cases⟩

theorem marked_ideal_transform_of_factorization {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (M N : W.IdealSheafData) (μ : ℕ)
    (hI : I = M * N) (hM : (M.support : Set ↥W) = ∅) (h_loc_24055 : m ≤ μ)
    (int_109 : (Z.support : Set ↥W) ⊆ order_at_least_locus N μ)
    (h_loc_16015 : MarkedIdealReduction W p N μ Mem Z) :
    MarkedIdealTransform W p I m Mem Z := by
  refine MarkedIdealTransform.h_arg_4084 M N μ hI ?_ h_loc_24055 int_109 h_loc_16015
  rw [hM]
  exact Set.empty_subset Mem

private theorem marked_transform_mono {k : Type u} [Field k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : MarkedIdealTransform W p I m Mem Z) :
    ∀ h_arg_2179 : Set ↥W, Mem ⊆ h_arg_2179 → MarkedIdealTransform W p I m h_arg_2179 Z := by
  refine MarkedIdealTransform.rec
    (motive_1 := fun W p I m Mem Z _ =>
      ∀ h_arg_2179 : Set ↥W, Mem ⊆ h_arg_2179 → MarkedIdealTransform W p I m h_arg_2179 Z)
    (motive_2 := fun W p N μ Mem Z _ =>
      ∀ h_arg_2179 : Set ↥W, Mem ⊆ h_arg_2179 → MarkedIdealReduction W p N μ h_arg_2179 Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W p I m Mem Z hmem h_arg_2179 hsub
    exact MarkedIdealTransform.h_arg_5733 (Set.Subset.trans hmem hsub)
  · intro W p I m Mem Z hm h_arg_2179 _
    exact MarkedIdealTransform.fil_101 hm
  · intro W p I m Mem Z M N μ hI hM h_loc_24055 int_109 _ ih h_arg_2179 hsub
    exact MarkedIdealTransform.h_arg_4084 M N μ hI (Set.Subset.trans hM hsub) h_loc_24055 int_109 (ih h_arg_2179 hsub)
  · intro W p I m Mem Z U hU _ ih h_arg_2179 hsub
    refine MarkedIdealTransform.localize U hU ?_
    intro z hz
    exact ih z hz ((U z hz).ι.base ⁻¹' h_arg_2179) (Set.preimage_mono hsub)
  · intro W p N μ Mem Z hmem h_arg_2179 hsub
    exact MarkedIdealReduction.h_arg_5733 (Set.Subset.trans hmem hsub)
  · intro W p N μ Mem Z h_loc_24055 h_arg_2179 _
    exact MarkedIdealReduction.fil_101 h_loc_24055
  · intro W p N μ Mem Z U hU _ ih h_arg_2179 hsub
    refine MarkedIdealReduction.x_loc_6 U hU ?_
    intro z hz
    exact ih z hz ((U z hz).ι.base ⁻¹' h_arg_2179) (Set.preimage_mono hsub)
  · intro W p N μ Mem Z U hU H hH h_loc_1383 h_arg_3038 J h_arg_14573 h_arg_14132 h_mem_581 _ ih h_arg_2179 hsub
    refine MarkedIdealReduction.ten_variable_degree_induction U hU H hH h_loc_1383 h_arg_3038 J h_arg_14573 h_arg_14132 ?_ ?_
    · intro z hz ControlledLocalParameters h_loc_7022 x hx
      exact h_mem_581 z hz ControlledLocalParameters h_loc_7022 x fun hmem => hx (hsub hmem)
    · intro z hz ControlledLocalParameters h_loc_7022
      exact ih z hz ControlledLocalParameters h_loc_7022 (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' h_arg_2179)
        (Set.preimage_mono hsub)

theorem marked_transform_mono_1 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem h_arg_2179 : Set ↥W} {Z : W.IdealSheafData} (hsub : Mem ⊆ h_arg_2179)
    (h : MarkedIdealTransform W p I m Mem Z) :
    MarkedIdealTransform W p I m h_arg_2179 Z := by
  exact marked_transform_mono h h_arg_2179 hsub

private theorem marked_reduction_mono {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : MarkedIdealReduction W p N μ Mem Z) :
    ∀ h_arg_2179 : Set ↥W, Mem ⊆ h_arg_2179 → MarkedIdealReduction W p N μ h_arg_2179 Z := by
  refine @MarkedIdealReduction.rec k ‹Field k›
    (fun W p I m Mem Z _ => ∀ h_arg_2179 : Set ↥W, Mem ⊆ h_arg_2179 → MarkedIdealTransform W p I m h_arg_2179 Z)
    (fun W p N μ Mem Z _ => ∀ h_arg_2179 : Set ↥W, Mem ⊆ h_arg_2179 → MarkedIdealReduction W p N μ h_arg_2179 Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ W p N μ Mem Z h
  · intro W p I m Mem Z hmem h_arg_2179 hs
    exact MarkedIdealTransform.h_arg_5733 (Set.Subset.trans hmem hs)
  · intro W p I m Mem Z hm h_arg_2179 _
    exact MarkedIdealTransform.fil_101 hm
  · intro W p I m Mem Z M N μ hI hM h_loc_24055 int_109 _ ih h_arg_2179 hs
    exact MarkedIdealTransform.h_arg_4084 M N μ hI (Set.Subset.trans hM hs) h_loc_24055 int_109 (ih h_arg_2179 hs)
  · intro W p I m Mem Z U hU _ ih h_arg_2179 hs
    exact MarkedIdealTransform.localize U hU fun z hz =>
      ih z hz ((U z hz).ι.base ⁻¹' h_arg_2179) (Set.preimage_mono hs)
  · intro W p N μ Mem Z hmem h_arg_2179 hs
    exact MarkedIdealReduction.h_arg_5733 (Set.Subset.trans hmem hs)
  · intro W p N μ Mem Z h_loc_24055 h_arg_2179 _
    exact MarkedIdealReduction.fil_101 h_loc_24055
  · intro W p N μ Mem Z U hU _ ih h_arg_2179 hs
    exact MarkedIdealReduction.x_loc_6 U hU fun z hz =>
      ih z hz ((U z hz).ι.base ⁻¹' h_arg_2179) (Set.preimage_mono hs)
  · intro W p N μ Mem Z U hU H hH h_loc_1383 h_arg_3038 J h_arg_14573 h_arg_14132 h_mem_581 _ ih h_arg_2179 hs
    refine MarkedIdealReduction.ten_variable_degree_induction U hU H hH h_loc_1383 h_arg_3038 J h_arg_14573 h_arg_14132 ?_ ?_
    · intro z hz ControlledLocalParameters blo_104 x hx
      exact h_mem_581 z hz ControlledLocalParameters blo_104 x fun hm => hx (hs hm)
    · intro z hz ControlledLocalParameters blo_104
      exact ih z hz ControlledLocalParameters blo_104 (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' h_arg_2179)
        (Set.preimage_mono hs)

theorem marked_reduction_of_subset {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem h_arg_2179 : Set ↥W} {Z : W.IdealSheafData} (hsub : Mem ⊆ h_arg_2179)
    (h : MarkedIdealReduction W p N μ Mem Z) :
    MarkedIdealReduction W p N μ h_arg_2179 Z := by
  exact marked_reduction_mono h h_arg_2179 hsub

end SchemeGeometry_7
