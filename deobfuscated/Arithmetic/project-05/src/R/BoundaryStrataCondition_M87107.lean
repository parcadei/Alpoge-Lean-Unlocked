import Mathlib
import R.CompBaseApply_M09175
import R.SchemeResolutionProperty_M25534
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsIndependentLinearProjections_M37445
import R.IsIrreducibleOfMemStratumComponents_M24460
import R.BoundaryIntersectionBounds_M42939
import R.IntegralLieBracketBasis_M20838
import R.FinsetIndicesImageStrictMono_M65158
import R.IsBoundaryCompatibleGapBasis_M63390
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace BlowupSequence

theorem pullback_boundary_length_2 (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary.length = T.boundary.length :=
  SchemeOverField.length_pullback_boundary T Y k' q g

def pullback_boundary_index (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary.length :=
  boundary_index_map T Y k' q g

@[simp]
theorem pullback_boundary_index_val (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((pullback_boundary_index T Y k' q g j : Fin (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary.length) : ℕ) = (j : ℕ) :=
  field_pullback_boundary_index_val T Y k' q g j

def boundary_index_map_1 (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    Fin (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary.length → Fin T.boundary.length :=
  Fin.cast (SchemeOverField.length_pullback_boundary T Y k' q g)

@[simp]
theorem base_change_boundary_index_val (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (j : Fin (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary.length) :
    ((boundary_index_map_1 T Y k' q g j : Fin T.boundary.length) : ℕ) = (j : ℕ) :=
  rfl

@[simp]
theorem boundary_index_left_inverse (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    boundary_index_map_1 T Y k' q g (pullback_boundary_index T Y k' q g j) = j := by
  apply Fin.val_injective
  rw [base_change_boundary_index_val, pullback_boundary_index_val]

@[simp]
theorem pullback_boundary_index_inverse (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (j : Fin (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary.length) :
    pullback_boundary_index T Y k' q g (boundary_index_map_1 T Y k' q g j) = j := by
  apply Fin.val_injective
  rw [pullback_boundary_index_val, base_change_boundary_index_val]

def pullback_boundary_index_1 (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.pullback_scheme_data Y q g).boundary.length :=
  pullback_boundary_index_2 T Y q g

@[simp]
theorem pullback_boundary_index_val_1 (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((pullback_boundary_index_1 T Y q g j : Fin (T.pullback_scheme_data Y q g).boundary.length) : ℕ) = (j : ℕ) :=
  pullback_boundary_index_val_2 T Y q g j

theorem exists_boundary_product_of_compatible_basis (T : SchemeOverField.{u})
    (hT : IsBoundaryCompatibleGapBasis T) (x : ↥T.scheme) (hx : x ∈ order_at_least_locus T.ideal T.mult) :
    ∃ U : T.scheme.Opens, x ∈ U ∧ ∃ a : Fin T.boundary.length → ℕ,
      T.ideal.comap U.ι =
        (List.ofFn fun i : Fin T.boundary.length =>
          (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤ := by
  obtain ⟨U, hxU, a, h_monic_17⟩ := hT.boundary_condition_of_order x hx
  exact ⟨U, hxU, a, h_monic_17⟩

theorem compatible_basis_of_local_boundary_products (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing)
    (h : ∀ x ∈ order_at_least_locus T.ideal T.mult,
      ∃ U : T.scheme.Opens, x ∈ U ∧ ∃ a : Fin T.boundary.length → ℕ,
        T.ideal.comap U.ι =
          (List.ofFn fun i : Fin T.boundary.length =>
            (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤) :
    IsBoundaryCompatibleGapBasis T := by
  refine ⟨hV, ?_⟩
  intro x hx
  obtain ⟨U, hxU, a, h_monic_17⟩ := h x hx
  exact ⟨U, hxU, a, h_monic_17⟩

def boundary_pullback_condition_1 (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) : Prop :=
  ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
    𝒞 ⊆ exists_independent_linear_projections T.boundary J →
    ∀ pri_108 : IsOpen (⇑(indexed_ideal_product T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
      ∃ h_loc_17811 : IsOpen (⇑(indexed_ideal_product (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
          (Finset.image (pullback_boundary_index T Y k' q g) J)).subschemeι ⁻¹'
          ⋃₀ {C' | C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
              (Finset.image (pullback_boundary_index T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
        (boundary_open_ideal T.boundary J 𝒞 pri_108).comap g =
          boundary_open_ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
            (Finset.image (pullback_boundary_index T Y k' q g) J)
            {C' | C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
              (Finset.image (pullback_boundary_index T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} h_loc_17811

structure BoundaryStrataCondition (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) : Prop where
  boundary_family_condition : ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
    𝒞 ⊆ exists_independent_linear_projections T.boundary J →
    ∀ pri_108 : IsOpen (⇑(indexed_ideal_product T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
      ∃ h_loc_17811 : IsOpen (⇑(indexed_ideal_product (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
          (Finset.image (pullback_boundary_index T Y k' q g) J)).subschemeι ⁻¹'
          ⋃₀ {C' | C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
              (Finset.image (pullback_boundary_index T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
        (boundary_open_ideal T.boundary J 𝒞 pri_108).comap g =
          boundary_open_ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
            (Finset.image (pullback_boundary_index T Y k' q g) J)
            {C' | C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
              (Finset.image (pullback_boundary_index T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} h_loc_17811
  boundary_subset_condition : ∀ (J : Finset (Fin T.boundary.length)),
    ∀ C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary (Finset.image (pullback_boundary_index T Y k' q g) J),
      ∃ C ∈ exists_independent_linear_projections T.boundary J, Set.MapsTo (⇑g) C' C ∧
        ∀ (coordinate_values : ↥Y) (ξ : ↥T.scheme), IsGenericPoint coordinate_values C' → IsGenericPoint ξ C → g coordinate_values = ξ
  boundary_stratum_condition : ∀ (J : Finset (Fin T.boundary.length)),
    ∀ C ∈ exists_independent_linear_projections T.boundary J, ∀ y : ↥Y, g y ∈ C →
      ∃ C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary (Finset.image (pullback_boundary_index T Y k' q g) J),
        y ∈ C' ∧
          ∀ (coordinate_values : ↥Y) (ξ : ↥T.scheme), IsGenericPoint coordinate_values C' → IsGenericPoint ξ C → g coordinate_values = ξ
  ideal_order_comap : ∀ (I : T.scheme.IdealSheafData) (y : ↥Y), ideal_order_at (I.comap g) y = ideal_order_at I (g y)

theorem BoundaryStrataCondition.finset_condition_of_boundary_strata {T : SchemeOverField.{u}} {Y : Scheme.{u}}
    {k' : Type u} [Field k'] {q : Y ⟶ Spec (CommRingCat.of k')} {g : Y ⟶ T.scheme}
    (hP : BoundaryStrataCondition T Y k' q g) : boundary_pullback_condition_1 T Y k' q g :=
  hP.boundary_family_condition

theorem derivative_presentation_pullback {Y Y' : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData)
    (I' : Y'.IdealSheafData) (m' : ℕ) (L' : List Y'.IdealSheafData) :
    (addition_formula_derivatives I m L).Le (addition_formula_derivatives I' m' L') ↔
      ((addition_formula_derivatives I m L).IntegralLieBracketBasis (addition_formula_derivatives I' m' L') ∨
        (boundary_order_index I m L = boundary_order_index I' m' L' ∧ marked_ideal_order I m L = marked_ideal_order I' m' L' ∧
          finset_indices (selected_ideal_indices I m L) = finset_indices (selected_ideal_indices I' m' L'))) :=
  Iff.rfl

theorem boundary_strata_of_bounds (h_arg_14088 : BoundaryIntersectionBounds.{u}) (T : SchemeOverField.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (_hT : IsBoundaryCompatibleGapBasis T)
    (h_arg_2124 : IsBoundaryCompatibleGapBasis (T.pullback_scheme_with_ideal_over_field Y k' q g))
    (hP : BoundaryStrataCondition T Y k' q g)
    (h0 : boundary_order_index (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
        (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary ≠ 0) :
    boundary_order_index T.ideal T.mult T.boundary ≠ 0 ∧
      boundary_order_index T.ideal T.mult T.boundary ≤
        boundary_order_index (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
          (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary := by
  obtain ⟨J', C', h_loc_11165, h_loc_11548, h_loc_24133⟩ :=
    exists_stratum_of_index_ne_zero (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal
      (T.pullback_scheme_with_ideal_over_field Y k' q g).mult (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary h0
  have hinj : Function.Injective (boundary_index_map_1 T Y k' q g) := by
    intro a b hab
    apply Fin.val_injective
    have h := congrArg (fun z : Fin T.boundary.length => (z : ℕ)) hab
    simpa using h
  have blo_104 : Finset.image (pullback_boundary_index T Y k' q g)
      (Finset.image (boundary_index_map_1 T Y k' q g) J') = J' := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      rwa [pullback_boundary_index_inverse]
    · intro hx
      exact Finset.mem_image.2 ⟨boundary_index_map_1 T Y k' q g x,
        Finset.mem_image.2 ⟨x, hx, rfl⟩, pullback_boundary_index_inverse T Y k' q g x⟩
  obtain ⟨C, hC, -, hgen⟩ :=
    hP.boundary_subset_condition (Finset.image (boundary_index_map_1 T Y k' q g) J') C'
      (by rw [blo_104]; exact h_loc_11548)
  have h4 : g (is_irreducible_of_mem_stratum_components h_loc_11548).genericPoint
      = (is_irreducible_of_mem_stratum_components hC).genericPoint :=
    hgen _ _ (stratum_generic_point h_loc_11548)
      (stratum_generic_point hC)
  have heq : ideal_sheaf_order_on (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal C' = ideal_sheaf_order_on T.ideal C := by
    have e1 : ideal_sheaf_order_on (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal C'
        = ideal_order_at (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal
            (is_irreducible_of_mem_stratum_components h_loc_11548).genericPoint :=
      order_eq_order_at_generic_point _ h_loc_11548
    have e2 : ideal_order_at (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal
          (is_irreducible_of_mem_stratum_components h_loc_11548).genericPoint
        = ideal_order_at T.ideal (g (is_irreducible_of_mem_stratum_components h_loc_11548).genericPoint) :=
      hP.ideal_order_comap T.ideal _
    have spe_100 : ideal_sheaf_order_on T.ideal C
        = ideal_order_at T.ideal (is_irreducible_of_mem_stratum_components hC).genericPoint :=
      order_eq_order_at_generic_point _ hC
    rw [e1, e2, h4, spe_100]
  have h_loc_9346 : (T.mult : ℕ∞) ≤ ideal_sheaf_order_on T.ideal C := by
    have hx : (T.mult : ℕ∞) ≤ ideal_sheaf_order_on (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal C' := h_loc_24133
    rw [heq] at hx
    exact hx
  have h_le_2946 : (Finset.image (boundary_index_map_1 T Y k' q g) J').card = J'.card :=
    Finset.card_image_of_injective J' hinj
  have h_loc_7 : ideal_stratum_condition T.ideal T.mult T.boundary
      (boundary_order_index (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
        (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary)
      (Finset.image (boundary_index_map_1 T Y k' q g) J') C :=
    ⟨h_le_2946.trans h_loc_11165, hC, h_loc_9346⟩
  have bounded_field_representation_one : 1 ≤ boundary_order_index (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
      (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary := Nat.pos_of_ne_zero h0
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      ideal_stratum_condition T.ideal T.mult T.boundary r J C :=
    ⟨boundary_order_index (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
        (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary, bounded_field_representation_one,
      Finset.image (boundary_index_map_1 T Y k' q g) J', C, h_loc_7⟩
  have hspec := boundary_index_positive_of_stratum T.ideal T.mult T.boundary hex
  refine ⟨?_, hspec.2.2 _ bounded_field_representation_one _ _ h_loc_7⟩
  have h1 := hspec.1
  omega

theorem boundary_strata_pullback (h_arg_190 : BoundaryIntersectionBounds.{u}) (T : SchemeOverField.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : IsBoundaryCompatibleGapBasis T)
    (hT' : IsBoundaryCompatibleGapBasis (T.pullback_scheme_with_ideal_over_field Y k' q g))
    (hP : BoundaryStrataCondition T Y k' q g)
    (stable_subspace_of_commuting_span : boundary_order_index (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
        (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary = boundary_order_index T.ideal T.mult T.boundary)
    (h0 : boundary_order_index T.ideal T.mult T.boundary ≠ 0) :
    marked_ideal_order (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
        (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary ≤ marked_ideal_order T.ideal T.mult T.boundary := by
  have h_loc_23187 : boundary_order_index (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
      (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary ≠ 0 := by
    rw [stable_subspace_of_commuting_span]
    exact h0
  obtain ⟨J', C', h_loc_6082, h_loc_24133⟩ := (boundary_stratum_condition_1 h_arg_190 hT' h_loc_23187).1
  have h_loc_12419 :
      J'.card = boundary_order_index (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
          (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary ∧
        C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary J' ∧
        ((T.pullback_scheme_with_ideal_over_field Y k' q g).mult : ℕ∞) ≤
          ideal_sheaf_order_on (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal C' := h_loc_6082
  obtain ⟨h_loc_11165, h_mem_846, h_loc_7779⟩ := h_loc_12419
  have h_inj_86 : Function.Injective (boundary_index_map_1 T Y k' q g) := by
    intro a b hab
    apply Fin.val_injective
    have h := congrArg Fin.val hab
    rwa [base_change_boundary_index_val, base_change_boundary_index_val] at h
  have h_loc_2541 : Finset.image (pullback_boundary_index T Y k' q g)
      (Finset.image (boundary_index_map_1 T Y k' q g) J') = J' := by
    apply Finset.ext
    intro j
    constructor
    · intro hj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      rw [pullback_boundary_index_inverse]
      exact hb
    · intro hj
      exact Finset.mem_image.2 ⟨boundary_index_map_1 T Y k' q g j,
        Finset.mem_image.2 ⟨j, hj, rfl⟩, pullback_boundary_index_inverse T Y k' q g j⟩
  have hmem : C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
      (Finset.image (pullback_boundary_index T Y k' q g) (Finset.image (boundary_index_map_1 T Y k' q g) J')) := by
    rw [h_loc_2541]
    exact h_mem_846
  obtain ⟨C, hC, h_arg_7470, hgen⟩ :=
    hP.boundary_subset_condition (Finset.image (boundary_index_map_1 T Y k' q g) J') C' hmem
  have hg : g (is_irreducible_of_mem_stratum_components h_mem_846).genericPoint =
      (is_irreducible_of_mem_stratum_components hC).genericPoint :=
    hgen _ _ (stratum_generic_point h_mem_846)
      (stratum_generic_point hC)
  have h_loc_11950 : ideal_sheaf_order_on (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal C' = ideal_sheaf_order_on T.ideal C := by
    rw [order_eq_order_at_generic_point (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal h_mem_846,
      order_eq_order_at_generic_point T.ideal hC, ← hg]
    exact hP.ideal_order_comap T.ideal (is_irreducible_of_mem_stratum_components h_mem_846).genericPoint
  have h_le_2946 : (Finset.image (boundary_index_map_1 T Y k' q g) J').card
      = boundary_order_index T.ideal T.mult T.boundary := by
    rw [Finset.card_image_of_injective _ h_inj_86, h_loc_11165]
    exact stable_subspace_of_commuting_span
  have h_loc_13193 : (T.mult : ℕ∞) ≤ ideal_sheaf_order_on T.ideal C := by
    have hb := h_loc_7779
    rw [h_loc_11950] at hb
    exact hb
  have h_loc_7004 : ideal_stratum_condition T.ideal T.mult T.boundary (boundary_order_index T.ideal T.mult T.boundary)
      (Finset.image (boundary_index_map_1 T Y k' q g) J') C :=
    And.intro h_le_2946 (And.intro hC h_loc_13193)
  have h_le_4222 := (boundary_stratum_condition_1 h_arg_190 hT h0).2.1 _ _ h_loc_7004
  rw [← h_loc_24133, h_loc_11950]
  exact h_le_4222

private theorem invariant_lt_iff_boundary_comparison {Y Y' : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (I' : Y'.IdealSheafData) (m' : ℕ)
    (L' : List Y'.IdealSheafData) :
    (addition_formula_derivatives I m L).IntegralLieBracketBasis (addition_formula_derivatives I' m' L') ↔
      (boundary_order_index I m L < boundary_order_index I' m' L' ∨
        (boundary_order_index I m L = boundary_order_index I' m' L' ∧
          (marked_ideal_order I' m' L' < marked_ideal_order I m L ∨
            (marked_ideal_order I m L = marked_ideal_order I' m' L' ∧
              List.Lex (· < ·) (finset_indices (selected_ideal_indices I m L))
                (finset_indices (selected_ideal_indices I' m' L')))))) :=
  Iff.rfl

private theorem boundary_index_map_injective (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    Function.Injective (boundary_index_map_1 T Y k' q g) := by
  intro a b h
  apply Fin.val_injective
  rw [← base_change_boundary_index_val T Y k' q g a, ← base_change_boundary_index_val T Y k' q g b, h]

private theorem strict_mono_pullback_boundary_index (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    StrictMono (pullback_boundary_index T Y k' q g) := by
  intro a b hab
  have h : (a : ℕ) < (b : ℕ) := Fin.lt_def.mp hab
  rw [Fin.lt_def, pullback_boundary_index_val, pullback_boundary_index_val]
  exact h

private theorem finset_indices_pullback (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) :
    finset_indices (Finset.image (pullback_boundary_index T Y k' q g) J) = finset_indices J := by
  rw [finset_indices_image_strict_mono (pullback_boundary_index T Y k' q g)
    (strict_mono_pullback_boundary_index T Y k' q g) J]
  simp only [pullback_boundary_index_val]
  rfl

private theorem boundary_strata_comparison (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (hP : BoundaryStrataCondition T Y k' q g) (J : Finset (Fin T.boundary.length))
    (C' : Set ↥Y) (C : Set ↥T.scheme)
    (hC' : C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
      (Finset.image (pullback_boundary_index T Y k' q g) J))
    (hC : C ∈ exists_independent_linear_projections T.boundary J)
    (hgen : ∀ (coordinate_values : ↥Y) (ξ : ↥T.scheme), IsGenericPoint coordinate_values C' → IsGenericPoint ξ C → g coordinate_values = ξ) :
    ideal_sheaf_order_on (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal C' = ideal_sheaf_order_on T.ideal C := by
  have h1 := order_eq_order_at_generic_point (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal hC'
  have h2 := order_eq_order_at_generic_point T.ideal hC
  have hg := hgen (is_irreducible_of_mem_stratum_components hC').genericPoint
      (is_irreducible_of_mem_stratum_components hC).genericPoint
      (stratum_generic_point hC')
      (stratum_generic_point hC)
  have h3 := hP.ideal_order_comap T.ideal (is_irreducible_of_mem_stratum_components hC').genericPoint
  exact h1.trans (h3.trans ((congrArg (ideal_order_at T.ideal) hg).trans h2.symm))

theorem boundary_strata_of_intersection_bounds (h_arg_190 : BoundaryIntersectionBounds.{u}) (T : SchemeOverField.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : IsBoundaryCompatibleGapBasis T)
    (hT' : IsBoundaryCompatibleGapBasis (T.pullback_scheme_with_ideal_over_field Y k' q g))
    (hP : BoundaryStrataCondition T Y k' q g) :
    boundary_order_index (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
        (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary = 0 ∨
      (addition_formula_derivatives T.ideal T.mult T.boundary).Le
        (addition_formula_derivatives (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
          (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary) := by
  by_cases h_loc_23187 : boundary_order_index (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
      (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary = 0
  · exact Or.inl h_loc_23187
  refine Or.inr ?_
  obtain ⟨h0, hle⟩ := boundary_strata_of_bounds h_arg_190 T Y k' q g hT hT' hP h_loc_23187
  rw [derivative_presentation_pullback, invariant_lt_iff_boundary_comparison]
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl (Or.inl hlt)
  have h_loc_19570 := boundary_strata_pullback h_arg_190 T Y k' q g hT hT' hP heq.symm h0
  rcases lt_or_eq_of_le h_loc_19570 with h_lt_1267 | h_loc_21093
  · exact Or.inl (Or.inr ⟨heq, Or.inl h_lt_1267⟩)
  have h_loc_21106 := selected_ideal_indices_spec h_arg_190 hT h0
  have h_loc_6863 := selected_ideal_indices_spec h_arg_190 hT' h_loc_23187
  have h_exists_161 : ∃ C : Set ↥Y,
      ideal_stratum_condition (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
        (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
        (boundary_order_index (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
          (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary)
        (selected_ideal_indices (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
          (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary) C ∧
        ideal_sheaf_order_on (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal C =
          marked_ideal_order (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
            (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary := And.left h_loc_6863
  obtain ⟨C', h_loc_6082, h_loc_23951⟩ := h_exists_161
  have h_mem_846 : C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
      (selected_ideal_indices (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
        (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary) := And.left (And.right h_loc_6082)
  have h_loc_1401 : ((T.pullback_scheme_with_ideal_over_field Y k' q g).mult : ℕ∞) ≤
      ideal_sheaf_order_on (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal C' := And.right (And.right h_loc_6082)
  have hex : ∃ B : Finset (Fin T.boundary.length),
      Finset.image (pullback_boundary_index T Y k' q g) B =
          selected_ideal_indices (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
            (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary ∧
        B.card = (selected_ideal_indices (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal
          (T.pullback_scheme_with_ideal_over_field Y k' q g).mult (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary).card := by
    refine ⟨Finset.image (boundary_index_map_1 T Y k' q g)
      (selected_ideal_indices (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
        (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary), ?_, ?_⟩
    · rw [Finset.image_image]
      have hcomp : (pullback_boundary_index T Y k' q g) ∘ (boundary_index_map_1 T Y k' q g) = id :=
        funext (pullback_boundary_index_inverse T Y k' q g)
      rw [hcomp, Finset.image_id]
    · exact Finset.card_image_of_injective _ (boundary_index_map_injective T Y k' q g)
  obtain ⟨B, h_exists_180, h_le_2768⟩ := hex
  have h_loc_15134 : C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
      (Finset.image (pullback_boundary_index T Y k' q g) B) := by
    rw [h_exists_180]
    exact h_mem_846
  obtain ⟨C, hC, -, h_arg_1541⟩ := hP.boundary_subset_condition B C' h_loc_15134
  have h_loc_3510 : ideal_sheaf_order_on (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal C' = ideal_sheaf_order_on T.ideal C :=
    boundary_strata_comparison T Y k' q g hP B C' C h_loc_15134 hC h_arg_1541
  have h_loc_9729 : B.card = boundary_order_index T.ideal T.mult T.boundary := by
    rw [h_le_2768, selected_indices_card_eq_boundary_index h_arg_190 hT' h_loc_23187]
    exact heq.symm
  have h_loc_13193 : (T.mult : ℕ∞) ≤ ideal_sheaf_order_on T.ideal C := by
    rw [← h_loc_3510]
    exact h_loc_1401
  have h_loc_21620 : ideal_sheaf_order_on T.ideal C = marked_ideal_order T.ideal T.mult T.boundary := by
    rw [← h_loc_3510, h_loc_23951]
    exact h_loc_21093
  have h_loc_19120 : local_reconstruction_condition T.ideal T.mult T.boundary B :=
    Exists.intro C (And.intro (And.intro h_loc_9729 (And.intro hC h_loc_13193)) h_loc_21620)
  have h_loc_814 := And.right h_loc_21106 B h_loc_19120
  have commuting_matrix_polynomial_relation : finset_indices (selected_ideal_indices (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal
      (T.pullback_scheme_with_ideal_over_field Y k' q g).mult (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary) =
      finset_indices B := by
    rw [← h_exists_180]
    exact finset_indices_pullback T Y k' q g B
  rcases trichotomous_of (List.Lex (· < ·))
      (finset_indices (selected_ideal_indices T.ideal T.mult T.boundary))
      (finset_indices (selected_ideal_indices (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal
        (T.pullback_scheme_with_ideal_over_field Y k' q g).mult (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary)) with
    h_loc_9437 | h_arg_11948 | h_loc_9437
  · exact Or.inl (Or.inr ⟨heq, Or.inr ⟨h_loc_21093.symm, h_loc_9437⟩⟩)
  · exact Or.inr ⟨heq, h_loc_21093.symm, h_arg_11948⟩
  · rw [commuting_matrix_polynomial_relation] at h_loc_9437
    exact absurd h_loc_9437 h_loc_814

theorem pullback_marked_ideal_condition (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (h : finset_indices (selected_ideal_indices T.ideal T.mult T.boundary) =
      finset_indices (selected_ideal_indices (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal
        (T.pullback_scheme_with_ideal_over_field Y k' q g).mult (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary)) :
    selected_ideal_indices (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
        (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary =
      Finset.image (pullback_boundary_index T Y k' q g) (selected_ideal_indices T.ideal T.mult T.boundary) := by
  apply Finset.ext
  intro j'
  constructor
  · intro hj'
    have hmem : ((j' : ℕ)) ∈ finset_indices (selected_ideal_indices (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal
        (T.pullback_scheme_with_ideal_over_field Y k' q g).mult (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary) :=
      (mem_finset_indices_iff _ _).2 ⟨j', hj', rfl⟩
    rw [← h] at hmem
    obtain ⟨j, hj, com_102⟩ := (mem_finset_indices_iff _ _).1 hmem
    refine Finset.mem_image.2 ⟨j, hj, ?_⟩
    apply Fin.val_injective
    rw [pullback_boundary_index_val]
    exact com_102
  · intro hj'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hj'
    have hmem : ((j : ℕ)) ∈ finset_indices (selected_ideal_indices T.ideal T.mult T.boundary) :=
      (mem_finset_indices_iff _ _).2 ⟨j, hj, rfl⟩
    rw [h] at hmem
    obtain ⟨deriv_eq_sub_base_value, hj2, com_102⟩ := (mem_finset_indices_iff _ _).1 hmem
    have h_loc_23617 : deriv_eq_sub_base_value = pullback_boundary_index T Y k' q g j := by
      apply Fin.val_injective
      rw [pullback_boundary_index_val]
      exact com_102
    rwa [h_loc_23617] at hj2

private theorem indexed_stratum_open_congr {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J J' : Finset (Fin L.length)) (𝒞 𝒞' : Set (Set ↥Y)) (blo_104 : J = J') (h𝒞 : 𝒞 = 𝒞')
    (pri_108 : IsOpen (⇑(indexed_ideal_product L J).subschemeι ⁻¹' ⋃₀ 𝒞))
    (h_loc_17811 : IsOpen (⇑(indexed_ideal_product L J').subschemeι ⁻¹' ⋃₀ 𝒞')) :
    boundary_open_ideal L J 𝒞 pri_108 = boundary_open_ideal L J' 𝒞' h_loc_17811 := by
  subst blo_104
  subst h𝒞
  rfl

theorem boundary_strata_pullback_1 (h_arg_190 : BoundaryIntersectionBounds.{u}) (T : SchemeOverField.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : IsBoundaryCompatibleGapBasis T)
    (hT' : IsBoundaryCompatibleGapBasis (T.pullback_scheme_with_ideal_over_field Y k' q g))
    (hP : BoundaryStrataCondition T Y k' q g)
    (stable_subspace_of_commuting_span : boundary_order_index (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
        (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary = boundary_order_index T.ideal T.mult T.boundary)
    (hmax : marked_ideal_order (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
        (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary = marked_ideal_order T.ideal T.mult T.boundary)
    (hch : selected_ideal_indices (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
        (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary =
      Finset.image (pullback_boundary_index T Y k' q g) (selected_ideal_indices T.ideal T.mult T.boundary)) :
    combine_ideal_sheaves_1 (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
        (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary =
      (combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap g := by
  by_cases h0 : boundary_order_index T.ideal T.mult T.boundary = 0
  · have h_loc_23187 : boundary_order_index (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
        (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary = 0 := by rw [stable_subspace_of_commuting_span]; exact h0
    rw [combined_ideal_top_of_index_zero _ _ _ h_loc_23187]
    rw [combined_ideal_top_of_index_zero _ _ _ h0]
    exact (Scheme.IdealSheafData.comap_top g).symm
  · have h_loc_23187 : boundary_order_index (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
        (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary ≠ 0 := by rw [stable_subspace_of_commuting_span]; exact h0
    obtain ⟨h_loc_17811, heq⟩ := hP.boundary_family_condition (selected_ideal_indices T.ideal T.mult T.boundary)
      (ideal_strata T.ideal T.mult T.boundary)
      (locus_subset_selected_projections T.ideal T.mult T.boundary)
      (selected_subscheme_support_preimage h_arg_190 hT)
    have h_loc_24702 : ideal_strata (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal
          (T.pullback_scheme_with_ideal_over_field Y k' q g).mult (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary =
        {C' | C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
            (Finset.image (pullback_boundary_index T Y k' q g) (selected_ideal_indices T.ideal T.mult T.boundary)) ∧
          ∃ C ∈ ideal_strata T.ideal T.mult T.boundary, Set.MapsTo (⇑g) C' C} := by
      ext C'
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hmem
        obtain ⟨h_loc_7, h_loc_23951⟩ := (selected_stratum_order_eq _ _ _ C').1 hmem
        obtain ⟨h_loc_14098, h_mem_846, h_loc_1401⟩ := h_loc_7
        rw [hch] at h_mem_846
        refine ⟨h_mem_846, ?_⟩
        obtain ⟨C, hC, hmaps, hgen⟩ :=
          hP.boundary_subset_condition (selected_ideal_indices T.ideal T.mult T.boundary) C' h_mem_846
        have h_loc_11950 : ideal_sheaf_order_on (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal C' = ideal_sheaf_order_on T.ideal C :=
          boundary_strata_comparison T Y k' q g hP
            (selected_ideal_indices T.ideal T.mult T.boundary) C' C h_mem_846 hC hgen
        refine ⟨C, (selected_stratum_order_eq _ _ _ C).2
          ⟨⟨selected_indices_card_eq_boundary_index h_arg_190 hT h0, hC, ?_⟩, ?_⟩, hmaps⟩
        · rw [← h_loc_11950]
          exact h_loc_1401
        · rw [← h_loc_11950, h_loc_23951]
          exact hmax
      · rintro ⟨h_mem_846, C, h_arg_7223, hmaps⟩
        obtain ⟨h_arg_14172, h_loc_12316⟩ := (selected_stratum_order_eq _ _ _ C).1 h_arg_7223
        obtain ⟨h_le_2946, h_mem_1238, h_loc_13193⟩ := h_arg_14172
        obtain ⟨C₀, hC₀, h_arg_14741, hgen⟩ :=
          hP.boundary_subset_condition (selected_ideal_indices T.ideal T.mult T.boundary) C' h_mem_846
        obtain ⟨x, hx⟩ := (is_irreducible_of_mem_stratum_components h_mem_846).nonempty
        have h_loc_7712 : C₀ = C := by
          by_contra eva_108
          exact Set.disjoint_left.1
            (h_arg_190.disjoint_boundary_components T hT.valid _ C₀ hC₀ C h_mem_1238 eva_108) (h_arg_14741 hx) (hmaps hx)
        have h_loc_11950 : ideal_sheaf_order_on (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal C' = ideal_sheaf_order_on T.ideal C₀ :=
          boundary_strata_comparison T Y k' q g hP
            (selected_ideal_indices T.ideal T.mult T.boundary) C' C₀ h_mem_846 hC₀ hgen
        refine (selected_stratum_order_eq _ _ _ C').2
          ⟨⟨selected_indices_card_eq_boundary_index h_arg_190 hT' h_loc_23187, ?_, ?_⟩, ?_⟩
        · rw [hch]
          exact h_mem_846
        · rw [h_loc_11950, h_loc_7712]
          exact h_loc_13193
        · rw [h_loc_11950, h_loc_7712, h_loc_12316]
          exact hmax.symm
    rw [combined_ideal_eq_selected_boundary h_arg_190 hT' h_loc_23187,
      combined_ideal_eq_selected_boundary h_arg_190 hT h0, heq]
    exact indexed_stratum_open_congr _ _ _ _ _ hch h_loc_24702 _ _

theorem pullback_basis_of_boundary_strata (h_arg_190 : BoundaryIntersectionBounds.{u}) (T : SchemeOverField.{u})
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
    (hT : IsBoundaryCompatibleGapBasis T)
    (hT' : IsBoundaryCompatibleGapBasis (T.pullback_scheme_data Y q g))
    (hP : BoundaryStrataCondition T Y T.base q g)
    (stable_subspace_of_commuting_span : boundary_order_index (T.pullback_scheme_data Y q g).ideal (T.pullback_scheme_data Y q g).mult
        (T.pullback_scheme_data Y q g).boundary = boundary_order_index T.ideal T.mult T.boundary)
    (hmax : marked_ideal_order (T.pullback_scheme_data Y q g).ideal (T.pullback_scheme_data Y q g).mult
        (T.pullback_scheme_data Y q g).boundary = marked_ideal_order T.ideal T.mult T.boundary)
    (hch : selected_ideal_indices (T.pullback_scheme_data Y q g).ideal (T.pullback_scheme_data Y q g).mult
        (T.pullback_scheme_data Y q g).boundary =
      Finset.image (pullback_boundary_index_1 T Y q g) (selected_ideal_indices T.ideal T.mult T.boundary)) :
    combine_ideal_sheaves_1 (T.pullback_scheme_data Y q g).ideal (T.pullback_scheme_data Y q g).mult
        (T.pullback_scheme_data Y q g).boundary =
      (combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap g := by
  have polynomial_relation_iff : IsBoundaryCompatibleGapBasis (T.pullback_scheme_with_ideal_over_field Y T.base q g) := by
    rw [SchemeOverField.pullback_same_base T Y q g]
    exact hT'
  exact boundary_strata_pullback_1 h_arg_190 T Y T.base q g hT polynomial_relation_iff hP stable_subspace_of_commuting_span hmax hch

theorem boundary_order_of_strata (h_arg_190 : BoundaryIntersectionBounds.{u}) (T : SchemeOverField.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : IsBoundaryCompatibleGapBasis T)
    (hT' : IsBoundaryCompatibleGapBasis (T.pullback_scheme_with_ideal_over_field Y k' q g))
    (hP : BoundaryStrataCondition T Y k' q g)
    (h0 : boundary_order_index T.ideal T.mult T.boundary ≠ 0)
    (hlo_102 : boundary_order_index (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
             (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary = 0 ∨
        (addition_formula_derivatives T.ideal T.mult T.boundary).IntegralLieBracketBasis
          (addition_formula_derivatives (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
            (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary)) :
    (combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap g = ⊤ := by
  refine comap_eq_top_of_avoids_support_1 g (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) ?_
  intro y hy
  have hmem : g y ∈ boundary_center_locus T.ideal T.mult T.boundary := by
    rw [← support_eq_boundary_locus h_arg_190 hT h0]
    exact hy
  rw [ideal_locus_eq_sunion, Set.mem_sUnion] at hmem
  obtain ⟨C, h_arg_7223, h_arg_9511⟩ := hmem
  obtain ⟨h_arg_14172, h_loc_12316⟩ :=
    (selected_stratum_order_eq T.ideal T.mult T.boundary C).1 h_arg_7223
  obtain ⟨-, h_loc_10218, h_loc_13193⟩ := h_arg_14172
  obtain ⟨C', h_arg_2470, -, hgen⟩ :=
    hP.boundary_stratum_condition (selected_ideal_indices T.ideal T.mult T.boundary) C h_loc_10218 y h_arg_9511
  have h_loc_3510 : ideal_sheaf_order_on (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal C' = ideal_sheaf_order_on T.ideal C :=
    boundary_strata_comparison T Y k' q g hP
      (selected_ideal_indices T.ideal T.mult T.boundary) C' C h_arg_2470 h_loc_10218 hgen
  have hinj : Function.Injective (pullback_boundary_index T Y k' q g) :=
    (strict_mono_pullback_boundary_index T Y k' q g).injective
  have h_loc_11165 : (Finset.image (pullback_boundary_index T Y k' q g)
      (selected_ideal_indices T.ideal T.mult T.boundary)).card
      = boundary_order_index T.ideal T.mult T.boundary := by
    rw [Finset.card_image_of_injective _ hinj]
    exact selected_indices_card_eq_boundary_index h_arg_190 hT h0
  have h_loc_1401 : ((T.pullback_scheme_with_ideal_over_field Y k' q g).mult : ℕ∞)
      ≤ ideal_sheaf_order_on (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal C' := by
    rw [h_loc_3510]
    exact h_loc_13193
  have h_loc_6082 : ideal_stratum_condition (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
      (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary (boundary_order_index T.ideal T.mult T.boundary)
      (Finset.image (pullback_boundary_index T Y k' q g) (selected_ideal_indices T.ideal T.mult T.boundary)) C' :=
    ⟨h_loc_11165, h_arg_2470, h_loc_1401⟩
  have bounded_field_representation_one : 1 ≤ boundary_order_index T.ideal T.mult T.boundary := Nat.pos_of_ne_zero h0
  have hspec := boundary_index_positive_of_stratum (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
      (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
      ⟨boundary_order_index T.ideal T.mult T.boundary, bounded_field_representation_one,
        Finset.image (pullback_boundary_index T Y k' q g) (selected_ideal_indices T.ideal T.mult T.boundary), C',
        h_loc_6082⟩
  have hle : boundary_order_index (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
      (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary ≤ boundary_order_index T.ideal T.mult T.boundary :=
    hspec.2.2 _ bounded_field_representation_one _ _ h_loc_6082
  have h_loc_2972 := hspec.1
  rcases hlo_102 with house_zero_2 | hlt
  · omega
  rw [invariant_lt_iff_boundary_comparison] at hlt
  have h_loc_23187 : boundary_order_index (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
      (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary ≠ 0 := by omega
  rcases hlt with hml | ⟨h_loc_21093, h_mem_588⟩
  · omega
  have h_loc_2863 : ideal_stratum_condition (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
      (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
      (boundary_order_index (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
        (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary)
      (Finset.image (pullback_boundary_index T Y k' q g) (selected_ideal_indices T.ideal T.mult T.boundary)) C' := by
    rw [← h_loc_21093]
    exact h_loc_6082
  have h_loc_23951 : ideal_sheaf_order_on (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal C'
      = marked_ideal_order T.ideal T.mult T.boundary := by
    rw [h_loc_3510]
    exact h_loc_12316
  rcases h_mem_588 with hmax | ⟨h_loc_21513, h_loc_9437⟩
  · have hb := (boundary_stratum_condition_1 h_arg_190 hT' h_loc_23187).2.1 _ _ h_loc_2863
    rw [h_loc_23951] at hb
    exact absurd hmax (not_lt.mpr hb)
  have h_loc_2824 : local_reconstruction_condition (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
      (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
      (Finset.image (pullback_boundary_index T Y k' q g) (selected_ideal_indices T.ideal T.mult T.boundary)) :=
    ⟨C', h_loc_2863, h_loc_23951.trans h_loc_21513⟩
  have hnot := (selected_ideal_indices_spec h_arg_190 hT' h_loc_23187).2 _ h_loc_2824
  rw [finset_indices_pullback T Y k' q g (selected_ideal_indices T.ideal T.mult T.boundary)] at hnot
  exact hnot h_loc_9437

theorem gap_basis_boundary_pullback (h_arg_190 : BoundaryIntersectionBounds.{u})
    (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) (hT : IsBoundaryCompatibleGapBasis T)
    (hT' : IsBoundaryCompatibleGapBasis (T.pullback_scheme_with_ideal_over_field Y k' q g))
    (hP : BoundaryStrataCondition T Y k' q g)
    (htop : (combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap g = ⊤) :
    (addition_formula_derivatives T.ideal T.mult T.boundary).IntegralLieBracketBasis
        (addition_formula_derivatives (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
          (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary) ∨
      boundary_order_index (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
        (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary = 0 := by
  by_cases h_loc_23187 : boundary_order_index (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
      (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary = 0
  · exact Or.inr h_loc_23187
  refine Or.inl ?_
  rcases boundary_strata_of_intersection_bounds h_arg_190 T Y k' q g hT hT' hP with h | hle
  · exact absurd h h_loc_23187
  rcases (derivative_presentation_pullback T.ideal T.mult T.boundary (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal
      (T.pullback_scheme_with_ideal_over_field Y k' q g).mult (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary).mp hle with
    hlt | ⟨stable_subspace_of_commuting_span, hmax, commuting_matrix_polynomial_relation⟩
  · exact hlt
  exfalso
  have hch := pullback_marked_ideal_condition T Y k' q g commuting_matrix_polynomial_relation
  have hc := boundary_strata_pullback_1 h_arg_190 T Y k' q g hT hT' hP stable_subspace_of_commuting_span.symm hmax.symm hch
  rw [htop] at hc
  exact combined_ideal_ne_top h_arg_190 hT' h_loc_23187 hc

theorem boundary_gap_basis_smooth_pullback (h_arg_190 : BoundaryIntersectionBounds.{u})
    (H : ∀ (T : SchemeOverField.{u}), IsBoundaryCompatibleGapBasis T →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.structure_morphism_to_spec = q →
        IsBoundaryCompatibleGapBasis (T.pullback_scheme_data Y q h) →
        BoundaryStrataCondition T Y T.base q h) :
    boundary_order_pullback_condition.{u} := by
  intro T hT Y q h eval2_smul_of_is_homogeneous hq hT'
  have : AlgebraicGeometry.Smooth h := eval2_smul_of_is_homogeneous
  have polynomial_relation_iff : IsBoundaryCompatibleGapBasis (T.pullback_scheme_with_ideal_over_field Y T.base q h) := by
    rw [SchemeOverField.pullback_same_base T Y q h]
    exact hT'
  have hP : BoundaryStrataCondition T Y T.base q h := H T hT Y q h hq hT'
  refine ⟨boundary_strata_of_intersection_bounds h_arg_190 T Y T.base q h hT polynomial_relation_iff hP, ?_, ?_⟩
  · rintro ⟨hrank, h_loc_302, h_arg_8650⟩
    have stable_subspace_of_commuting_span : boundary_order_index (T.pullback_scheme_with_ideal_over_field Y T.base q h).ideal (T.pullback_scheme_with_ideal_over_field Y T.base q h).mult
        (T.pullback_scheme_with_ideal_over_field Y T.base q h).boundary = boundary_order_index T.ideal T.mult T.boundary := hrank.symm
    have hmax : marked_ideal_order (T.pullback_scheme_with_ideal_over_field Y T.base q h).ideal (T.pullback_scheme_with_ideal_over_field Y T.base q h).mult
        (T.pullback_scheme_with_ideal_over_field Y T.base q h).boundary = marked_ideal_order T.ideal T.mult T.boundary := h_loc_302.symm
    have hch : selected_ideal_indices (T.pullback_scheme_with_ideal_over_field Y T.base q h).ideal
        (T.pullback_scheme_with_ideal_over_field Y T.base q h).mult (T.pullback_scheme_with_ideal_over_field Y T.base q h).boundary =
        Finset.image (pullback_boundary_index T Y T.base q h) (selected_ideal_indices T.ideal T.mult T.boundary) :=
      pullback_marked_ideal_condition T Y T.base q h h_arg_8650
    exact boundary_strata_pullback_1 h_arg_190 T Y T.base q h hT polynomial_relation_iff hP stable_subspace_of_commuting_span hmax hch
  · intro htop
    exact gap_basis_boundary_pullback h_arg_190 T Y T.base q h hT polynomial_relation_iff hP htop

end BlowupSequence

end SchemeGeometry_7

end
