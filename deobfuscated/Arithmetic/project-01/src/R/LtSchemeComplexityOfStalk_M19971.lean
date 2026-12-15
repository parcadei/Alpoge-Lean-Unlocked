import Mathlib
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.GeneratorIndicesEq_M36833
import R.RestrictCoordinateIdeal_M86799
import R.EtaleCoordinateChart_M97060
import R.StalkDimensionLeSchemeDimension_M90391
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.KrullDimensionLtTop_M30102
import R.ExistsIndependentLinearProjections_M37445
import R.BoundaryIntersectionBounds_M42939
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7

namespace SchemeOpen

theorem lt_scheme_complexity_of_stalk (X : Scheme.{u}) (x : ↥X) (n : ℕ)
    (hn : (n : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x))
    (hfin : topologicalKrullDim ↥X ≠ ⊤) : n < scheme_complexity X := by
  have hn' : ((n : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) := hn
  have hle : ((n : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim ↥X :=
    le_trans hn' (stalk_dimension_le_scheme_dimension X x)
  rw [scheme_complexity_eq]
  by_cases hb : topologicalKrullDim ↥X = ⊥
  · rw [hb] at hle
    exact absurd (le_bot_iff.mp hle) WithBot.coe_ne_bot
  · obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hb
    rw [← he] at hle hfin ⊢
    have lie_bracket_eq_zero_of_ne : e ≠ ⊤ := by
      intro hcon
      apply hfin
      rw [hcon]
      simp
    lift e to ℕ using lie_bracket_eq_zero_of_ne with m
    rw [succ_bound_coe]
    have hmm : ((m : ℕ∞)).toNat = m := by simp
    rw [hmm]
    have hnm : n ≤ m := by exact_mod_cast hle
    omega

theorem boundary_card_lt_complexity : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      C ∈ exists_independent_linear_projections T.boundary J → J.card < scheme_complexity T.scheme := by
  classical
  intro T hT J C hC
  have hC' : IsIrreducible C ∧ C ⊆ (↑(indexed_ideal_product T.boundary J).support : Set ↥T.scheme) ∧
      ∀ C' : Set ↥T.scheme, IsIrreducible C' → C ⊆ C' →
        C' ⊆ (↑(indexed_ideal_product T.boundary J).support : Set ↥T.scheme) → C' = C :=
    (independent_projections_iff_support T.boundary J C).mp hC
  obtain ⟨hirr, hsub, -⟩ := hC'
  obtain ⟨x, hxC⟩ := hirr.nonempty
  have h_mem_1123 : x ∈ (indexed_ideal_product T.boundary J).support := hsub hxC
  have hxj : ∀ j ∈ J, x ∈ (T.boundary.get j).support := by
    intro j hj
    rw [mem_support_iff_stalk_ne_top]
    intro htop
    rw [mem_support_iff_stalk_ne_top] at h_mem_1123
    have hle : T.boundary.get j ≤ indexed_ideal_product T.boundary J := by
      rw [indexed_ideal_product_eq_sup]
      exact le_iSup₂ (f := fun (i : Fin T.boundary.length) (_ : i ∈ J) => T.boundary.get i) j hj
    have h1 := ideal_sheaf_stalk_mono hle x
    rw [htop] at h1
    exact h_mem_1123 (top_le_iff.mp h1)
  obtain ⟨-, h_loc_23664⟩ := (boundary_condition_iff T.structure_morphism_to_spec T.boundary).mp hT.scheme_compatibility
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := (h_loc_23664 x).exists_siegel_combination_matrix
  obtain ⟨V, h_loc_5647, hxV, hVU⟩ :=
    Opens.isBasis_iff_nbhd.mp T.scheme.isBasis_affineOpens hxU
  have hV : IsAffineOpen V := h_loc_5647
  have hex : ∀ j : Fin T.boundary.length, j ∈ J → ∃ t : Fin m, a (j : ℕ) = some t := by
    intro j hj
    have eva_108 : a (j : ℕ) ≠ none := by
      intro hj'
      have htop := hnone (j : ℕ) j.isLt hj'
      have hx' := hxj j hj
      rw [List.get_eq_getElem] at hx'
      exact Scheme.IdealSheafData.not_mem_support_of_comap_top _ htop hxU hx'
    exact Option.ne_none_iff_exists'.mp eva_108
  choose F h_loc_16033 using hex
  have h_inj_118 : Function.Injective
      (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2) := by
    intro p q h
    have h1 : a (q.1 : ℕ) = some (F p.1 p.2) := by
      rw [h_loc_16033 q.1 q.2]
      exact congrArg Option.some h.symm
    have h2 := hinj (p.1 : ℕ) p.1.isLt (q.1 : ℕ) q.1.isLt (F p.1 p.2) (h_loc_16033 p.1 p.2) h1
    exact Subtype.ext (Fin.val_injective h2)
  have hcard : (J.attach.image
      (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2)).card = J.card := by
    rw [Finset.card_image_of_injective _ h_inj_118, Finset.card_attach]
  have hmem : ∀ t ∈ J.attach.image
      (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2),
      (c.exists_algebraically_closed_lift hVU).exists_geometric_bound_of_generators t ∈ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := by
    intro t ht
    obtain ⟨p, -, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := Finset.mem_image.mp ht
    have hat : a (p.1 : ℕ) = some t := by
      rw [h_loc_16033 p.1 p.2]
      exact congrArg Option.some exists_ad_nilpotent_eigenvector_of_row_pairings
    have hU' := hsome (p.1 : ℕ) p.1.isLt t hat
    have hV' := restrict_coordinate_ideal hVU c _ {t} hU'
    have hx' := hxj p.1 p.2
    rw [List.get_eq_getElem] at hx'
    exact coordinate_mem_prime hV
      (c.exists_algebraically_closed_lift hVU) t _ hV' x hxV hx'
  have h_loc_10168 := card_le_stalk_krull_dim hV (c.exists_algebraically_closed_lift hVU) x hxV
    (J.attach.image (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2)) hmem
  have hfin : topologicalKrullDim ↥T.scheme ≠ ⊤ := ne_of_lt hT.krull_dimension_lt_top
  have hlt := lt_scheme_complexity_of_stalk T.scheme x _ h_loc_10168 hfin
  rwa [hcard] at hlt

theorem card_lt_complexity_of_nonempty (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    (J : Finset (Fin T.boundary.length)) (blo_104 : (exists_independent_linear_projections T.boundary J).Nonempty) :
    J.card < scheme_complexity T.scheme := by
  obtain ⟨C, hC⟩ := blo_104
  exact boundary_card_lt_complexity T hT J C hC

end SchemeOpen

end SchemeGeometry_7
