import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IsNoetherianOfIdealMorphism_M73586
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.MemSupportRestrictIff_M03414
import R.BlowupChartCoordinateApply_M68617
import R.NotMemSupportOfRestrictEqTop_M78761
import R.TransformBoundaryLength_M82921
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.ExistsAffineOpenMem_M62299
import R.SupportComapEqPreimage_M12810
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsIndependentLinearProjections_M37445
import R.ExistsLiftOfSpecialization_M36499
import R.BoundaryOpenSubschemeProperty_M64075
import R.BoundaryOrderEqOne_M83030
import R.FiniteBoundaryStrata_M11374
import R.BoundaryIntersectionBounds_M42939
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem get_transform_append {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (i : ℕ) (hi : i < L.length)
    (hi' : i < (L.map (transform_ideal_sheaf π Z) ++ [pullback_ideal_sheaf π Z]).length) :
    (L.map (transform_ideal_sheaf π Z) ++ [pullback_ideal_sheaf π Z])[i]'hi'
      = transform_ideal_sheaf π Z (L[i]'hi) := by
  have h1 : i < (L.map (transform_ideal_sheaf π Z)).length := by
    rw [List.length_map]; exact hi
  exact (List.getElem_append_left h1).trans (List.getElem_map _)

private theorem get_elem_transformed_boundary_last {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (hi' : L.length < (L.map (transform_ideal_sheaf π Z) ++ [pullback_ideal_sheaf π Z]).length) :
    (L.map (transform_ideal_sheaf π Z) ++ [pullback_ideal_sheaf π Z])[L.length]'hi'
      = pullback_ideal_sheaf π Z := by
  simp [List.getElem_append_right]

theorem get_transformed_boundary_1 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (j : Fin L.length) :
    (transform_ideal_list_1 π Z L).get (transformed_boundary_index π Z L j) = transform_ideal_sheaf π Z (L.get j) := by
  simp only [List.get_eq_getElem]
  exact get_transform_append π Z L (j : ℕ) j.isLt _

theorem mem_indexed_product_support_iff {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (y : ↥Y) :
    y ∈ (indexed_ideal_product L J).support ↔ ∀ j ∈ J, y ∈ (L.get j).support := by
  have hsup : ∀ A B : Y.IdealSheafData,
      y ∈ (A ⊔ B).support ↔ y ∈ A.support ∧ y ∈ B.support := by
    intro A B
    rw [Scheme.IdealSheafData.support_sup]
    exact Iff.rfl
  rw [indexed_ideal_product_eq_sup]
  induction J using Finset.induction_on with
  | empty =>
      have hbot : (⨆ j ∈ (∅ : Finset (Fin L.length)), L.get j) = ⊥ := by simp
      rw [hbot]
      constructor
      · intro _ j hj
        exact absurd hj (Finset.notMem_empty j)
      · intro _
        rw [mem_support_iff_stalk_le_maximal_ideal, ideal_sheaf_stalk_bot]
        exact bot_le
  | insert a s _ ih =>
      rw [Finset.iSup_insert, hsup, Finset.forall_mem_insert]
      exact and_congr_right fun _ => ih

theorem mem_transform_support_off_center_1 {X X' : Scheme.{u}}
    [IsLocallyNoetherian X'] (π : X' ⟶ X) (Z D : X.IdealSheafData) (x' : ↥X')
    (hx' : π x' ∉ Z.support) :
    x' ∈ (transform_ideal_sheaf π Z D).support ↔ π x' ∈ D.support := by
  have hsupp : ((transform_ideal_sheaf π Z D).support : Set ↥X') =
      closure (⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X))) :=
    support_transform_eq_closure_1 π Z D
  constructor
  · intro hx
    have h1 : x' ∈ closure (⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X))) := by
      have h0 : x' ∈ ((transform_ideal_sheaf π Z D).support : Set ↥X') := hx
      rw [hsupp] at h0
      exact h0
    have h2 : closure (⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X)))
        ⊆ ⇑π.base ⁻¹' ((D.support : Set ↥X)) := by
      refine closure_minimal (fun y hy => hy.1) ?_
      exact (Scheme.IdealSheafData.support D).isClosed.preimage π.base.hom.continuous
    exact h2 h1
  · intro hx
    have h3 : x' ∈ ⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X)) := ⟨hx, hx'⟩
    have h4 := subset_closure h3
    rw [← hsupp] at h4
    exact h4

theorem transformed_boundary_product_support (T : SchemeOverField.{u}) (X' : Scheme.{u})
    (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData)
    (J : Finset (Fin T.boundary.length)) (x' : ↥X') :
    x' ∈ (indexed_ideal_product (transform_ideal_list_1 π Z T.boundary)
            (Finset.image (transformed_boundary_index π Z T.boundary) J)).support ↔
      ∀ j ∈ J, x' ∈ (transform_ideal_sheaf π Z (T.boundary.get j)).support := by
  rw [mem_indexed_product_support_iff]
  constructor
  · intro h j hj
    have h1 := h (transformed_boundary_index π Z T.boundary j) (Finset.mem_image_of_mem _ hj)
    rwa [get_transformed_boundary_1] at h1
  · intro h j' hj'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    rw [get_transformed_boundary_1]
    exact h j hj

private theorem indexed_product_support_off_center {X X' : Scheme.{u}} [IsLocallyNoetherian X']
    (π : X' ⟶ X) (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J : Finset (Fin L.length)) (x' : ↥X') (hx' : π x' ∉ Z.support) :
    x' ∈ (indexed_ideal_product (transform_ideal_list_1 π Z L) (J.image (transformed_boundary_index π Z L))).support ↔
      π x' ∈ (indexed_ideal_product L J).support := by
  rw [mem_indexed_product_support_iff, mem_indexed_product_support_iff]
  constructor
  · intro h j hj
    have h1 := h (transformed_boundary_index π Z L j) (Finset.mem_image_of_mem _ hj)
    rw [get_transformed_boundary_1] at h1
    exact (mem_transform_support_off_center_1 π Z (L.get j) x' hx').mp h1
  · intro h j' hj'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    rw [get_transformed_boundary_1]
    exact (mem_transform_support_off_center_1 π Z (L.get j) x' hx').mpr (h j hj)

private theorem boundary_support_after_blowup
    (T : SchemeOverField.{u}) (Z : T.scheme.IdealSheafData)
    (h_loc_19049 : boundary_resolution_condition T.structure_morphism_to_spec Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : ideal_morphism_condition π Z)
    [IsLocallyNoetherian X'] [NoetherianSpace ↥X']
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥X')
    (h_arg_5611 : IsIrreducible C')
    (h_arg_2585 : C' ⊆ (↑(indexed_ideal_product (transform_ideal_list_1 π Z T.boundary)
        (J.image (transformed_boundary_index π Z T.boundary))).support : Set ↥X'))
    (h_arg_4303 : ∀ D : Set ↥X', IsIrreducible D → C' ⊆ D →
        D ⊆ (↑(indexed_ideal_product (transform_ideal_list_1 π Z T.boundary)
          (J.image (transformed_boundary_index π Z T.boundary))).support : Set ↥X') → D = C')
    (coordinate_values : ↥X') (h_loc_11991 : IsGenericPoint coordinate_values C') :
    coordinate_values ∉ (pullback_ideal_sheaf π Z).support := by
  intro hmem
  have h_mem_887 : π coordinate_values ∈ Z.support := by
    have h0 : coordinate_values ∈ (↑(Z.comap π).support : Set ↥X') := hmem
    rw [support_comap_eq_preimage_3 π Z] at h0
    exact h0
  have h_mem_723 : coordinate_values ∈ (indexed_ideal_product (transform_ideal_list_1 π Z T.boundary)
      (J.image (transformed_boundary_index π Z T.boundary))).support := h_arg_2585 h_loc_11991.mem
  have hpos := boundary_transform_at_point
    T.structure_morphism_to_spec π Z T.boundary hπ h_loc_19049 coordinate_values h_mem_887
  obtain ⟨U, h_mem_729, m, c, a, hinj, hnone, hsome⟩ := hpos
  have hlen : (T.boundary.map (transform_ideal_sheaf π Z) ++ [pullback_ideal_sheaf π Z]).length
      = T.boundary.length + 1 := by simp
  have hnlt : T.boundary.length
      < (T.boundary.map (transform_ideal_sheaf π Z) ++ [pullback_ideal_sheaf π Z]).length := by
    rw [hlen]; exact Nat.lt_succ_self _
  have h_loc_3830 :
      (T.boundary.map (transform_ideal_sheaf π Z) ++ [pullback_ideal_sheaf π Z])[T.boundary.length]'hnlt
        = pullback_ideal_sheaf π Z := get_elem_transformed_boundary_last π Z T.boundary hnlt
  have hexists : ∃ t : Fin m, a T.boundary.length = some t := by
    cases hh : a T.boundary.length with
    | none =>
        exfalso
        have h0 := hnone T.boundary.length hnlt hh
        rw [h_loc_3830] at h0
        exact not_mem_support_of_restrict_eq_top (pullback_ideal_sheaf π Z) U coordinate_values h_mem_729 h0 hmem
    | some t => exact ⟨t, rfl⟩
  obtain ⟨t₀, h_arg_8365⟩ := hexists
  have h_mem_1310 : restrict_ideal_sheaf (pullback_ideal_sheaf π Z) U = c.coordinate_stratum_ideal_1 {t₀} := by
    have h0 := hsome T.boundary.length hnlt t₀ h_arg_8365
    rwa [h_loc_3830] at h0
  have h_loc_19714 : ∀ j : Fin T.boundary.length, ∃ t : Fin m,
      j ∈ J → (a (j : ℕ) = some t ∧
        restrict_ideal_sheaf (transform_ideal_sheaf π Z (T.boundary.get j)) U = c.coordinate_stratum_ideal_1 {t}) := by
    intro j
    by_cases hj : j ∈ J
    · have h_lt_447 : (j : ℕ)
          < (T.boundary.map (transform_ideal_sheaf π Z) ++ [pullback_ideal_sheaf π Z]).length := by
        rw [hlen]; exact Nat.lt_succ_of_lt j.isLt
      have h_loc_23063 : (T.boundary.map (transform_ideal_sheaf π Z)
            ++ [pullback_ideal_sheaf π Z])[(j : ℕ)]'h_lt_447
          = transform_ideal_sheaf π Z (T.boundary.get j) := by
        rw [List.get_eq_getElem]
        exact get_transform_append π Z T.boundary (j : ℕ) j.isLt h_lt_447
      have h_mem_1378 : coordinate_values ∈ (transform_ideal_sheaf π Z (T.boundary.get j)).support :=
        (transformed_boundary_product_support T X' π Z J coordinate_values).mp h_mem_723 j hj
      cases hh : a (j : ℕ) with
      | none =>
          exfalso
          have h0 := hnone (j : ℕ) h_lt_447 hh
          rw [h_loc_23063] at h0
          exact not_mem_support_of_restrict_eq_top _ U coordinate_values h_mem_729 h0 h_mem_1378
      | some t =>
          refine ⟨t, fun _ => ⟨rfl, ?_⟩⟩
          have h0 := hsome (j : ℕ) h_lt_447 t hh
          rwa [h_loc_23063] at h0
    · exact ⟨t₀, fun h => absurd h hj⟩
  choose h_arg_714 h_arg_3164 using h_loc_19714
  have h_loc_15829 : t₀ ∉ J.image h_arg_714 := by
    intro hcon
    obtain ⟨j, hj, h_loc_6798⟩ := Finset.mem_image.mp hcon
    have h1 : a (j : ℕ) = some t₀ := by rw [(h_arg_3164 j hj).1, h_loc_6798]
    have h_lt_447 : (j : ℕ)
        < (T.boundary.map (transform_ideal_sheaf π Z) ++ [pullback_ideal_sheaf π Z]).length := by
      rw [hlen]; exact Nat.lt_succ_of_lt j.isLt
    have h2 := hinj (j : ℕ) h_lt_447 T.boundary.length hnlt t₀ h1 h_arg_8365
    exact absurd h2 (Nat.ne_of_lt j.isLt)
  have h_loc_14307 : restrict_ideal_sheaf (indexed_ideal_product (transform_ideal_list_1 π Z T.boundary)
        (J.image (transformed_boundary_index π Z T.boundary))) U
      = ⨆ j' ∈ J.image (transformed_boundary_index π Z T.boundary),
          restrict_ideal_sheaf ((transform_ideal_list_1 π Z T.boundary).get j') U := by
    rw [indexed_ideal_product_eq_sup]
    exact IdealSheafPullback_1.restrict_ideal_finset_sup U
      (fun j' => (transform_ideal_list_1 π Z T.boundary).get j') _
  have h_lt_1185 : (⨆ j' ∈ J.image (transformed_boundary_index π Z T.boundary),
          restrict_ideal_sheaf ((transform_ideal_list_1 π Z T.boundary).get j') U)
      = ⨆ j ∈ J, restrict_ideal_sheaf
          ((transform_ideal_list_1 π Z T.boundary).get (transformed_boundary_index π Z T.boundary j)) U :=
    Finset.iSup_finset_image
  have h_loc_18256 : (⨆ j ∈ J, restrict_ideal_sheaf
          ((transform_ideal_list_1 π Z T.boundary).get (transformed_boundary_index π Z T.boundary j)) U)
      = ⨆ j ∈ J, c.coordinate_stratum_ideal_1 {h_arg_714 j} := by
    refine iSup_congr fun j => iSup_congr fun hj => ?_
    rw [get_transformed_boundary_1]
    exact (h_arg_3164 j hj).2
  have h_mem_1717 : (⨆ j ∈ J, c.coordinate_stratum_ideal_1 {h_arg_714 j}) = c.coordinate_stratum_ideal_1 (J.image h_arg_714) := by
    rw [IdealSheafPullback_1.coordinate_stratum_eq_sup_singletons, Finset.iSup_finset_image]
  have hZU : restrict_ideal_sheaf (indexed_ideal_product (transform_ideal_list_1 π Z T.boundary)
        (J.image (transformed_boundary_index π Z T.boundary))) U = c.coordinate_stratum_ideal_1 (J.image h_arg_714) :=
    h_loc_14307.trans (h_lt_1185.trans (h_loc_18256.trans h_mem_1717))
  obtain ⟨O, h_loc_10684, h_ne_79, h_loc_23149⟩ := exists_component_of_maximal_irreducible
    ((↑(indexed_ideal_product (transform_ideal_list_1 π Z T.boundary)
        (J.image (transformed_boundary_index π Z T.boundary))).support : Set ↥X'))
    (Scheme.IdealSheafData.support (indexed_ideal_product (transform_ideal_list_1 π Z T.boundary)
      (J.image (transformed_boundary_index π Z T.boundary)))).isClosed C' h_arg_5611 h_arg_2585 h_arg_4303
  have h_mem_1353 : coordinate_values ∈ O := by
    obtain ⟨y, h_mem_1530, hyA⟩ := h_ne_79
    exact (h_loc_11991.mem_open_set_iff h_loc_10684).mpr ⟨y, h_loc_23149 ⟨h_mem_1530, hyA⟩, h_mem_1530⟩
  obtain ⟨V, h_arg_7208, h_loc_13353⟩ :=
    AlgebraicGeometry.Scheme.exists_affine_open_subset (X := X') (x := coordinate_values)
      (U := U ⊓ ⟨O, h_loc_10684⟩) ⟨h_mem_729, h_mem_1353⟩
  have hVU : (V : X'.Opens) ≤ U := le_trans h_loc_13353 inf_le_left
  have h_loc_6571 : restrict_ideal_sheaf (indexed_ideal_product (transform_ideal_list_1 π Z T.boundary)
        (J.image (transformed_boundary_index π Z T.boundary))) (V : X'.Opens)
      = (c.exists_algebraically_closed_lift hVU).coordinate_stratum_ideal_1 (J.image h_arg_714) :=
    restrict_coordinate_ideal hVU c _ _ hZU
  have h_le_6567 : restrict_ideal_sheaf (pullback_ideal_sheaf π Z) (V : X'.Opens)
      = (c.exists_algebraically_closed_lift hVU).coordinate_stratum_ideal_1 {t₀} :=
    restrict_coordinate_ideal hVU c _ _ h_mem_1310
  refine coordinate_stratum_of_not_mem (π ≫ T.structure_morphism_to_spec) V.2
    (c.exists_algebraically_closed_lift hVU) _ _ (J.image h_arg_714) t₀ h_loc_15829 h_loc_6571 h_le_6567 coordinate_values h_arg_7208 h_mem_723 ?_
  rintro x ⟨hxA, hxV⟩
  have h_loc_23743 := h_loc_13353 hxV
  have h_loc_13692 : x ∈ O := h_loc_23743.2
  have hCE : C' ⊆ (↑(pullback_ideal_sheaf π Z).support : Set ↥X') :=
    (h_loc_11991.mem_closed_set_iff
      (Scheme.IdealSheafData.support (pullback_ideal_sheaf π Z)).isClosed).mp hmem
  exact hCE (h_loc_23149 ⟨h_loc_13692, hxA⟩)

theorem boundary_component_transform :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (J₀ : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ exists_independent_linear_projections T.boundary J₀,
          ∀ (pri_108 : IsOpen (⇑(indexed_ideal_product T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞)) (X' : Scheme.{u})
            (π : X' ⟶ T.scheme),
            ideal_morphism_condition π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) →
              ∀ (J : Finset (Fin T.boundary.length)),
                ∀ C' ∈ exists_independent_linear_projections
                      (transform_ideal_list_1 π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) T.boundary)
                      (Finset.image
                        (transformed_boundary_index π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) T.boundary) J),
                  ∀ coordinate_values : ↥X', IsGenericPoint coordinate_values C' →
                    coordinate_values ∉ (pullback_ideal_sheaf π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108)).support ∧
                      ∃ C ∈ exists_independent_linear_projections T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              (↑(pullback_ideal_sheaf π
                                  (boundary_open_ideal T.boundary J₀ 𝒞 pri_108)).support : Set ↥X')) ∧
                            ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π coordinate_values = ξ := by
  intro T hT J₀ 𝒞 h𝒞 pri_108 X' π hπ J C' hC' coordinate_values h_loc_11991
  have : IsNoetherian T.scheme := hT.is_noetherian_of_ideal_morphism
  have : IsNoetherian X' := noetherian_of_ideal_morphism hπ
  have : IsLocallyNoetherian X' := inferInstance
  have : NoetherianSpace ↥X' := inferInstance
  obtain ⟨h_arg_5611, h_arg_2585, h_arg_4303⟩ := hC'
  have h_loc_19049 : boundary_resolution_condition T.structure_morphism_to_spec (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) T.boundary :=
    SchemeSections.boundary_open_subscheme_property T hT J₀ 𝒞 h𝒞 pri_108
  have h_loc_13276 : coordinate_values ∉ (pullback_ideal_sheaf π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108)).support :=
    boundary_support_after_blowup T _ h_loc_19049 X' π hπ J C' h_arg_5611 h_arg_2585 h_arg_4303 coordinate_values h_loc_11991
  have h_loc_21219 : π coordinate_values ∉ (boundary_open_ideal T.boundary J₀ 𝒞 pri_108).support := by
    intro hcon
    apply h_loc_13276
    have h0 : coordinate_values ∈ (↑((boundary_open_ideal T.boundary J₀ 𝒞 pri_108).comap π).support : Set ↥X') := by
      rw [support_comap_eq_preimage_3]
      exact hcon
    exact h0
  have h_mem_723 : coordinate_values ∈ (indexed_ideal_product
      (transform_ideal_list_1 π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) T.boundary)
      (J.image (transformed_boundary_index π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) T.boundary))).support :=
    h_arg_2585 h_loc_11991.mem
  have h_mem_2277 : π coordinate_values ∈ (indexed_ideal_product T.boundary J).support :=
    (indexed_product_support_off_center π _ T.boundary J coordinate_values h_loc_21219).mp h_mem_723
  have h_loc_21166 : IsClosed ((indexed_ideal_product T.boundary J).support : Set ↥T.scheme) :=
    (Scheme.IdealSheafData.support (indexed_ideal_product T.boundary J)).isClosed
  have h_loc_6331 : closure ({π coordinate_values} : Set ↥T.scheme)
      ⊆ ((indexed_ideal_product T.boundary J).support : Set ↥T.scheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr h_mem_2277) h_loc_21166
  have hmax : ∀ D : Set ↥T.scheme, IsIrreducible D → closure ({π coordinate_values} : Set ↥T.scheme) ⊆ D →
      D ⊆ ((indexed_ideal_product T.boundary J).support : Set ↥T.scheme) →
      D = closure ({π coordinate_values} : Set ↥T.scheme) := by
    intro D h_irred_1 hCD hDA
    obtain ⟨η, h_loc_21340⟩ : ∃ η : ↥T.scheme, IsGenericPoint η (closure D) :=
      QuasiSober.sober (IsIrreducible.closure h_irred_1) isClosed_closure
    have h_mem_161 : π coordinate_values ∈ closure D :=
      subset_closure (hCD (subset_closure (Set.mem_singleton _)))
    have h_loc_7551 : η ∉ (boundary_open_ideal T.boundary J₀ 𝒞 pri_108).support := by
      intro hcon
      apply h_loc_21219
      have h1 : closure D
          ⊆ (↑(boundary_open_ideal T.boundary J₀ 𝒞 pri_108).support : Set ↥T.scheme) := by
        rw [← h_loc_21340]
        exact closure_minimal (Set.singleton_subset_iff.mpr hcon)
          (Scheme.IdealSheafData.support (boundary_open_ideal T.boundary J₀ 𝒞 pri_108)).isClosed
      exact h1 h_mem_161
    have hs : π coordinate_values ∈ closure ({η} : Set ↥T.scheme) := by
      rw [h_loc_21340]; exact h_mem_161
    obtain ⟨x, h_le_3077, h_arg_2588⟩ := exists_lift_of_specialization π
      (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) hπ η h_loc_7551 coordinate_values h_loc_21219 hs
    have h_loc_3726 : π x ∉ (boundary_open_ideal T.boundary J₀ 𝒞 pri_108).support := by
      rw [h_le_3077]; exact h_loc_7551
    have h_mem_2005 : x ∈ (indexed_ideal_product
        (transform_ideal_list_1 π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) T.boundary)
        (J.image (transformed_boundary_index π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) T.boundary))).support := by
      refine (indexed_product_support_off_center π _ T.boundary J x h_loc_3726).mpr ?_
      have h1 : π x ∈ closure D := by
        rw [h_le_3077]; exact h_loc_21340.mem
      exact (closure_minimal hDA h_loc_21166) h1
    have h_loc_22467 : closure ({x} : Set ↥X') ⊆ (↑(indexed_ideal_product
        (transform_ideal_list_1 π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) T.boundary)
        (J.image (transformed_boundary_index π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) T.boundary))).support
          : Set ↥X') :=
      closure_minimal (Set.singleton_subset_iff.mpr h_mem_2005)
        (Scheme.IdealSheafData.support (indexed_ideal_product
          (transform_ideal_list_1 π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) T.boundary)
          (J.image (transformed_boundary_index π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) T.boundary)))).isClosed
    have h_subset_13 : C' ⊆ closure ({x} : Set ↥X') :=
      (h_loc_11991.mem_closed_set_iff isClosed_closure).mp h_arg_2588
    have h_loc_12036 : closure ({x} : Set ↥X') = C' :=
      h_arg_4303 _ (IsIrreducible.closure isIrreducible_singleton) h_subset_13 h_loc_22467
    have h_mem_794 : x ∈ C' := by
      rw [← h_loc_12036]; exact subset_closure (Set.mem_singleton x)
    have h_mem_1891 : x ∈ closure ({coordinate_values} : Set ↥X') := by
      rw [h_loc_11991.def]
      exact h_mem_794
    have h_mem_965 : π x ∈ closure ({π coordinate_values} : Set ↥T.scheme) := by
      have hsub : closure ({coordinate_values} : Set ↥X')
          ⊆ ⇑π.base ⁻¹' closure ({π coordinate_values} : Set ↥T.scheme) := by
        refine closure_minimal (Set.singleton_subset_iff.mpr ?_) ?_
        · exact subset_closure (Set.mem_singleton _)
        · exact isClosed_closure.preimage π.base.hom.continuous
      exact hsub h_mem_1891
    refine Set.Subset.antisymm ?_ hCD
    have h2 : closure D ⊆ closure ({π coordinate_values} : Set ↥T.scheme) := by
      rw [← h_loc_21340]
      refine closure_minimal (Set.singleton_subset_iff.mpr ?_) isClosed_closure
      rw [← h_le_3077]; exact h_mem_965
    exact fun z hz => h2 (subset_closure hz)
  have h_loc_24457 : closure ({π coordinate_values} : Set ↥T.scheme) ∈ exists_independent_linear_projections T.boundary J :=
    ⟨IsIrreducible.closure isIrreducible_singleton, h_loc_6331, hmax⟩
  have h_loc_7499 : closure ({π coordinate_values} : Set ↥T.scheme) ∉ 𝒞 := by
    intro hcon
    apply h_loc_21219
    have h1 : π coordinate_values ∈ ⋃₀ 𝒞 := ⟨_, hcon, subset_closure (Set.mem_singleton _)⟩
    rw [← boundary_open_support T hT J₀ 𝒞 h𝒞 pri_108] at h1
    exact h1
  have h_loc_20057 : C' = closure ((⇑π ⁻¹' closure ({π coordinate_values} : Set ↥T.scheme)) \
      (↑(pullback_ideal_sheaf π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108)).support : Set ↥X')) := by
    apply Set.Subset.antisymm
    · rw [← h_loc_11991.def]
      refine closure_mono (Set.singleton_subset_iff.mpr ?_)
      exact ⟨subset_closure (Set.mem_singleton _), h_loc_13276⟩
    · refine closure_minimal ?_ ?_
      · rintro x ⟨hx1, hx2⟩
        have h_loc_3726 : π x ∉ (boundary_open_ideal T.boundary J₀ 𝒞 pri_108).support := by
          intro hcon
          apply hx2
          have h0 : x ∈ (↑((boundary_open_ideal T.boundary J₀ 𝒞 pri_108).comap π).support
              : Set ↥X') := by
            rw [support_comap_eq_preimage_3]
            exact hcon
          exact h0
        obtain ⟨x₀, hx₀, hxx₀⟩ := exists_lift_of_specialization π
          (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) hπ (π coordinate_values) h_loc_21219 x h_loc_3726 hx1
        have h_loc_18901 : x₀ = coordinate_values :=
          injective_off_center π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) hπ x₀ coordinate_values
            (by rw [hx₀]; exact h_loc_21219) h_loc_21219 hx₀
        rw [h_loc_18901] at hxx₀
        rw [← h_loc_11991.def]
        exact hxx₀
      · rw [← h_loc_11991.def]
        exact isClosed_closure
  refine ⟨h_loc_13276, closure ({π coordinate_values} : Set ↥T.scheme), h_loc_24457, h_loc_7499, h_loc_20057, ?_⟩
  intro ξ hgen
  have h0 : IsGenericPoint (π coordinate_values) (closure ({π coordinate_values} : Set ↥T.scheme)) := rfl
  exact IsGenericPoint.eq h0 hgen

end SchemeGeometry_7

end
