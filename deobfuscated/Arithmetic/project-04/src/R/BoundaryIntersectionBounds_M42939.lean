import Mathlib
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsIndependentLinearProjections_M37445
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeOverField

def pullback_scheme_with_ideal_over_field (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) : SchemeOverField.{u} where
  base := k'
  instField := inferInstance
  scheme := Y
  structure_morphism_to_spec := q
  ideal := T.ideal.comap h
  mult := T.mult
  boundary := T.boundary.map fun D => D.comap h

theorem pullback_model_base (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullback_scheme_with_ideal_over_field Y k' q h).base = k' := rfl

@[simp] theorem pullback_model_scheme (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullback_scheme_with_ideal_over_field Y k' q h).scheme = Y := rfl

theorem pullback_model_structure (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullback_scheme_with_ideal_over_field Y k' q h).structure_morphism_to_spec = q := rfl

@[simp] theorem pullback_model_ideal (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullback_scheme_with_ideal_over_field Y k' q h).ideal = T.ideal.comap h := rfl

@[simp] theorem pullback_model_mult (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullback_scheme_with_ideal_over_field Y k' q h).mult = T.mult := rfl

@[simp] theorem pullback_model_boundary (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullback_scheme_with_ideal_over_field Y k' q h).boundary = T.boundary.map fun D => D.comap h := rfl

theorem pullback_same_base (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    T.pullback_scheme_with_ideal_over_field Y T.base q h = T.pullback_scheme_data Y q h :=
  rfl

theorem length_pullback_boundary (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullback_scheme_with_ideal_over_field Y k' q h).boundary.length = T.boundary.length :=
  List.length_map _

theorem pullback_boundary_length (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullback_scheme_data Y q h).boundary.length = T.boundary.length :=
  (congrArg List.length (SchemeOverField.pullback_boundary_eq_map T Y q h)).trans (List.length_map _)

end SchemeOverField

def boundary_index_map (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.pullback_scheme_with_ideal_over_field Y k' q h).boundary.length :=
  Fin.cast (SchemeOverField.length_pullback_boundary T Y k' q h).symm

theorem field_pullback_boundary_index_val (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((boundary_index_map T Y k' q h j : Fin (T.pullback_scheme_with_ideal_over_field Y k' q h).boundary.length) : ℕ)
      = (j : ℕ) := rfl

def pullback_boundary_index_2 (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.pullback_scheme_data Y q h).boundary.length :=
  Fin.cast (SchemeOverField.pullback_boundary_length T Y q h).symm

theorem pullback_boundary_index_val_2 (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((pullback_boundary_index_2 T Y q h j : Fin (T.pullback_scheme_data Y q h).boundary.length) : ℕ)
      = (j : ℕ) := rfl

def scheme_subset_condition {Y : Scheme.{u}} (C S : Set ↥Y) : Prop :=
  IsIrreducible C ∧ C ⊆ S ∧ ∀ C' : Set ↥Y, IsIrreducible C' → C ⊆ C' → C' ⊆ S → C' = C

theorem independent_projections_iff_support {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (C : Set ↥Y) :
    C ∈ exists_independent_linear_projections L J ↔ scheme_subset_condition C ↑(indexed_ideal_product L J).support :=
  Iff.rfl

abbrev transform_ideal_list_1 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : List X'.IdealSheafData :=
  L.map (transform_ideal_sheaf π Z) ++ [pullback_ideal_sheaf π Z]

theorem transform_ideal_list_length {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) :
    (transform_ideal_list_1 π Z L).length = L.length + 1 := by
  simp [transform_ideal_list_1]

def transformed_boundary_index {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (j : Fin L.length) :
    Fin (transform_ideal_list_1 π Z L).length :=
  Fin.cast (transform_ideal_list_length π Z L).symm j.castSucc

theorem transformed_boundary_index_val {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (j : Fin L.length) :
    ((transformed_boundary_index π Z L j : Fin (transform_ideal_list_1 π Z L).length) : ℕ) = (j : ℕ) := rfl

def transformed_list_index {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : Fin (transform_ideal_list_1 π Z L).length :=
  Fin.cast (transform_ideal_list_length π Z L).symm (Fin.last L.length)

theorem exceptional_index_val {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) :
    ((transformed_list_index π Z L : Fin (transform_ideal_list_1 π Z L).length) : ℕ) = L.length := rfl

def original_ideal_indices {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (J' : Finset (Fin (transform_ideal_list_1 π Z L).length)) : Finset (Fin L.length) :=
  Finset.univ.filter fun j => transformed_boundary_index π Z L j ∈ J'

theorem mem_original_indices_iff {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (J' : Finset (Fin (transform_ideal_list_1 π Z L).length)) (j : Fin L.length) :
    j ∈ original_ideal_indices π Z L J' ↔ transformed_boundary_index π Z L j ∈ J' := by
  simp [original_ideal_indices]

def product_subscheme_open {Y : Scheme.{u}} (L : List Y.IdealSheafData) (J : Finset (Fin L.length))
    (𝒞 : Set (Set ↥Y)) (pri_108 : IsOpen (⇑(indexed_ideal_product L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    (indexed_ideal_product L J).subscheme.Opens :=
  ⟨⇑(indexed_ideal_product L J).subschemeι ⁻¹' ⋃₀ 𝒞, pri_108⟩

def boundary_open_ideal {Y : Scheme.{u}} (L : List Y.IdealSheafData) (J : Finset (Fin L.length))
    (𝒞 : Set (Set ↥Y)) (pri_108 : IsOpen (⇑(indexed_ideal_product L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    Y.IdealSheafData :=
  Scheme.Hom.ker ((product_subscheme_open L J 𝒞 pri_108).ι ≫ (indexed_ideal_product L J).subschemeι)

theorem ideal_eq_ker_open_comp {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (𝒞 : Set (Set ↥Y))
    (pri_108 : IsOpen (⇑(indexed_ideal_product L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    boundary_open_ideal L J 𝒞 pri_108 =
      Scheme.Hom.ker ((product_subscheme_open L J 𝒞 pri_108).ι ≫ (indexed_ideal_product L J).subschemeι) := rfl

structure BoundaryIntersectionBounds : Prop where
  boundary_index_lt : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ J : Finset (Fin T.boundary.length),
      (exists_independent_linear_projections T.boundary J).Nonempty → J.card < scheme_complexity T.scheme
  is_open_component_union_pullback : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
      (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g],
      (T.pullback_scheme_with_ideal_over_field Y k' q g).theta_value_entry_nonvanishing →
      ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
        𝒞 ⊆ exists_independent_linear_projections T.boundary J →
        ∀ pri_108 : IsOpen (⇑(indexed_ideal_product T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
          ∃ h_loc_17811 : IsOpen (⇑(indexed_ideal_product (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
                  (J.image (boundary_index_map T Y k' q g))).subschemeι ⁻¹'
                ⋃₀ {C' : Set ↥Y | C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
                    (J.image (boundary_index_map T Y k' q g)) ∧
                  ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
            (boundary_open_ideal T.boundary J 𝒞 pri_108).comap g =
              boundary_open_ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
                (J.image (boundary_index_map T Y k' q g))
                {C' : Set ↥Y | C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
                    (J.image (boundary_index_map T Y k' q g)) ∧
                  ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} h_loc_17811
  smooth_boundary_strata : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ exists_independent_linear_projections T.boundary J →
      ∀ pri_108 : IsOpen (⇑(indexed_ideal_product T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
        AlgebraicGeometry.Smooth ((boundary_open_ideal T.boundary J 𝒞 pri_108).subschemeι ≫ T.structure_morphism_to_spec)
  boundary_open_subscheme_property : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ exists_independent_linear_projections T.boundary J →
      ∀ pri_108 : IsOpen (⇑(indexed_ideal_product T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
        boundary_resolution_condition T.structure_morphism_to_spec (boundary_open_ideal T.boundary J 𝒞 pri_108) T.boundary
  gap_basis_hypothesis : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ exists_independent_linear_projections T.boundary J →
      ∀ pri_108 : IsOpen (⇑(indexed_ideal_product T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
        (↑(boundary_open_ideal T.boundary J 𝒞 pri_108).support : Set ↥T.scheme) = ⋃₀ 𝒞
  normalized_gap_basis_condition : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structure_morphism_to_spec) →
      boundary_resolution_condition T.structure_morphism_to_spec Z T.boundary →
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), ideal_morphism_condition π Z →
      ∀ D ∈ T.boundary, ∀ x' : ↥X',
        ∃ (U' : X'.Opens) (ε : ℕ), x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
          (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
            ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆ (↑D.support : Set ↥T.scheme)) ∧
          (D.comap π).comap U'.ι =
            (transform_ideal_sheaf π Z D).comap U'.ι * ((pullback_ideal_sheaf π Z).comap U'.ι) ^ ε
  flat_pullback_gap_basis_relation : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
      (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g],
      (T.pullback_scheme_with_ideal_over_field Y k' q g).theta_value_entry_nonvanishing →
      ∀ (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y),
        C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
            (J.image (boundary_index_map T Y k' q g)) →
        ∃ C ∈ exists_independent_linear_projections T.boundary J,
          Set.MapsTo (⇑g) C' C ∧
            ∀ (coordinate_values : ↥Y) (ξ : ↥T.scheme), IsGenericPoint coordinate_values C' → IsGenericPoint ξ C → g coordinate_values = ξ
  flat_pullback_gap_basis_comparison : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
      (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g],
      (T.pullback_scheme_with_ideal_over_field Y k' q g).theta_value_entry_nonvanishing →
      ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        C ∈ exists_independent_linear_projections T.boundary J →
        ∀ y : ↥Y, g y ∈ C →
          ∃ C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
              (J.image (boundary_index_map T Y k' q g)),
            y ∈ C' ∧
              ∀ (coordinate_values : ↥Y) (ξ : ↥T.scheme), IsGenericPoint coordinate_values C' → IsGenericPoint ξ C → g coordinate_values = ξ
  gap_basis_condition_1 : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h],
      h ≫ T.structure_morphism_to_spec = q →
      (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing →
      ∀ (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y),
        C' ∈ exists_independent_linear_projections (T.pullback_scheme_data Y q h).boundary
            (J.image (pullback_boundary_index_2 T Y q h)) →
        ∃ C ∈ exists_independent_linear_projections T.boundary J,
          Set.MapsTo (⇑h) C' C ∧
            ∀ (coordinate_values : ↥Y) (ξ : ↥T.scheme), IsGenericPoint coordinate_values C' → IsGenericPoint ξ C → h coordinate_values = ξ
  gap_basis_condition : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h],
      h ≫ T.structure_morphism_to_spec = q →
      (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing →
      ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        C ∈ exists_independent_linear_projections T.boundary J →
        ∀ y : ↥Y, h y ∈ C →
          ∃ C' ∈ exists_independent_linear_projections (T.pullback_scheme_data Y q h).boundary
              (J.image (pullback_boundary_index_2 T Y q h)),
            y ∈ C' ∧
              ∀ (coordinate_values : ↥Y) (ξ : ↥T.scheme), IsGenericPoint coordinate_values C' → IsGenericPoint ξ C → h coordinate_values = ξ
  disjoint_boundary_components : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ J : Finset (Fin T.boundary.length),
      ∀ C ∈ exists_independent_linear_projections T.boundary J, ∀ C' ∈ exists_independent_linear_projections T.boundary J, C ≠ C' → Disjoint C C'
  finite_boundary_strata : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ J : Finset (Fin T.boundary.length), (exists_independent_linear_projections T.boundary J).Finite
  subset_boundary_support_iff : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      C ∈ exists_independent_linear_projections T.boundary J →
      ∀ i : Fin T.boundary.length,
        (C ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J)
  normalized_gap_basis_criterion : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (J₀ : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ exists_independent_linear_projections T.boundary J₀ →
      ∀ pri_108 : IsOpen (⇑(indexed_ideal_product T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞),
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme),
        ideal_morphism_condition π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) →
        ∀ (J : Finset (Fin T.boundary.length)) (C' : Set ↥X'),
          C' ∈ exists_independent_linear_projections
              (transform_ideal_list_1 π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) T.boundary)
              (J.image (transformed_boundary_index π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) T.boundary)) →
          ∀ coordinate_values : ↥X', IsGenericPoint coordinate_values C' →
            coordinate_values ∉ (pullback_ideal_sheaf π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108)).support ∧
              ∃ C ∈ exists_independent_linear_projections T.boundary J, C ∉ 𝒞 ∧
                C' = closure ((⇑π ⁻¹' C) \
                    (↑(pullback_ideal_sheaf π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108)).support :
                      Set ↥X')) ∧
                  ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π coordinate_values = ξ
  stage_dimension_le : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (s : T.UltrafilterSpecialization) (i : ℕ), i ≤ s.toBlowupSequence_1.length →
      scheme_complexity (s.toBlowupSequence_1.extend_by_product i) ≤ T.dim
  smooth_boundary_intersection : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ J : Finset (Fin T.boundary.length),
      AlgebraicGeometry.Smooth ((indexed_ideal_product T.boundary J).subschemeι ≫ T.structure_morphism_to_spec)
  normalized_gap_basis_spec : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (s : T.UltrafilterSpecialization) (i : ℕ), i ≤ s.toBlowupSequence_1.length → (T.hom_congruence_of_trace_nondegenerate s i).theta_value_entry_nonvanishing
  normalized_gap_pullback : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ I : T.scheme.IdealSheafData, is_admissible_center I →
      ∃ B : ℕ, ∀ x : ↥T.scheme, ideal_order_at I x ≤ (B : ℕ∞)
  local_construction_eq : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData), ideal_morphism_condition π Z →
      ∀ x' : ↥X', x' ∉ (pullback_ideal_sheaf π Z).support →
        ∀ A : T.scheme.IdealSheafData, ideal_order_at (A.comap π) x' = ideal_order_at A (π x')
  boundary_order_eq_one : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ D ∈ T.boundary, ∀ x : ↥T.scheme, x ∈ D.support → ideal_order_at D x = 1
  gap_basis_conclusion : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ exists_independent_linear_projections T.boundary J →
      IsOpen (⇑(indexed_ideal_product T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)
  normalized_gap_stability : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ E' : List T.scheme.IdealSheafData, SchemeOverField.boundary_list_relation T.boundary E' →
      (T.with_boundary E').theta_value_entry_nonvanishing

end SchemeGeometry_7

end
