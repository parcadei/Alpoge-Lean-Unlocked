import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IsNoetherianOfIdealMorphism_M73586
import R.TransformEqComapConstruction_M47406
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.PullbackChartCoordinateDivisor_M58397
import R.NotMemSupportOfRestrictEqTop_M78761
import R.TransformBoundaryLength_M82921
import R.ReindexSomeComplement_M10784
import R.EtaleCoordinateChart_M97060
import R.NotMemSupportOfRestrictTop_M90830
import R.MemOrderAtLeastLocus_M29553
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M91027
import R.IdentityBoundaryCondition_M00602
import R.ContDiffClmApplyOfContDiff_M10244
import R.BoundaryIdealsEq_M76172
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.SemilinearDegreeTransfer_M95436
import R.StructureMorphismZero_M25883
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

namespace SchemeGeometry_8

private theorem mem_closed_compl_1 {α : Type u} [TopologicalSpace α]
    (S : TopologicalSpace.Closeds α) (x : α) : x ∈ S.compl ↔ x ∉ S := Iff.rfl

private theorem bounded_star_top {Y : Scheme.{u}} (F : Y.IdealSheafData) :
    bounded_star_subalgebra F (⊤ : Y.IdealSheafData) = ⊤ := by
  have h := comap_le_transform_1 (𝟙 Y) F (⊤ : Y.IdealSheafData)
  rw [transform_eq_comap_construction, Scheme.IdealSheafData.comap_id,
    Scheme.IdealSheafData.comap_id] at h
  exact top_le_iff.mp h

private theorem restrict_ideal_sheaf_mul {X : Scheme.{u}} (A B : X.IdealSheafData) (U : X.Opens) :
    restrict_ideal_sheaf (A * B) U = restrict_ideal_sheaf A U * restrict_ideal_sheaf B U :=
  Scheme.IdealSheafData.ideal_sheaf_comap_mul A B U.ι

private theorem restrict_ideal_transform {X : Scheme.{u}} [IsLocallyNoetherian X]
    (Z D : X.IdealSheafData) (U : X.Opens) :
    restrict_ideal_sheaf (transform_ideal_sheaf (𝟙 X) Z D) U =
      bounded_star_subalgebra (restrict_ideal_sheaf Z U) (restrict_ideal_sheaf D U) := by
  have h1 := restrict_transform_ideal_sheaf (𝟙 X) Z D U
  have h2 := transform_comp_open U (𝟙 U.toScheme) Z D
  rw [Category.id_comp] at h2
  rw [h1, Category.comp_id, h2, transform_eq_comap_construction, Scheme.IdealSheafData.comap_id,
    Scheme.IdealSheafData.comap_id]

private theorem map_eq_self_of_fixed {α : Type u} (g : α → α) : ∀ l : List α,
    (∀ (i : ℕ) (h : i < l.length), g (l[i]'h) = l[i]'h) → l.map g = l
  | [], _ => rfl
  | a :: t, h => by
      have h0 : g a = a := h 0 (Nat.succ_pos _)
      have ht : t.map g = t :=
        map_eq_self_of_fixed g t (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
      rw [List.map_cons, h0, ht]

private theorem erase_idx_map_of_fixed_elsewhere {α : Type u} (g : α → α) : ∀ (l : List α) (j : ℕ),
    (∀ (i : ℕ) (h : i < l.length), i ≠ j → g (l[i]'h) = l[i]'h) →
    (l.map g).eraseIdx j = l.eraseIdx j
  | [], _, _ => rfl
  | _ :: t, 0, h => by
      have ht : t.map g = t :=
        map_eq_self_of_fixed g t
          (fun i hi => h (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_ne_zero i))
      show t.map g = t
      exact ht
  | a :: t, (m + 1), h => by
      have h0 : g a = a := h 0 (Nat.succ_pos _) (Nat.succ_ne_zero m).symm
      have ht := erase_idx_map_of_fixed_elsewhere g t m
        (fun i hi hij => h (i + 1) (Nat.succ_lt_succ hi) (fun e => hij (by omega)))
      show g a :: (t.map g).eraseIdx m = a :: t.eraseIdx m
      rw [h0, ht]

theorem transform_boundary_id (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) (i : ℕ) (hi : i < T.boundary.length) (hij : i ≠ j) :
    transform_ideal_sheaf (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj)
        ((T.boundary.get ⟨i, hi⟩).comap (𝟙 T.scheme)) = T.boundary.get ⟨i, hi⟩ := by
  have := hV.is_noetherian_of_ideal_morphism
  rw [Scheme.IdealSheafData.comap_id]
  refine ideal_eq_of_locally_eq _ _ fun x => ?_
  by_cases hx : x ∈ (SchemeGeometry.boundary_ideal_sheaf T j hj).support
  · obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, hZU⟩ :=
      exists_boundary_coordinate_chart_1 T hV j hj x hx
    refine ⟨U, hxU, ?_⟩
    rw [restrict_ideal_transform, hZU]
    cases hai : a i with
    | none =>
        rw [hnone i hi hai]
        exact bounded_star_top _
    | some t =>
        have denominator_mul_height_le_prod : t ≠ b := by
          intro e
          apply hij
          refine hinj i j hi hj b ?_ hab
          rw [hai, e]
        have ht := hsome i hi t hai
        have tangent_size_one_of_height_axioms : QuasiCompact
            (ideal_locus_morphism (SchemeGeometry.boundary_ideal_sheaf T j hj) (T.boundary.get ⟨i, hi⟩)) :=
          ideal_locus_quasi_compact _ _
        have rat_norm_inv_two_le_one := quasi_compact_restricted_ideal_locus
          (SchemeGeometry.boundary_ideal_sheaf T j hj) (T.boundary.get ⟨i, hi⟩) U
        rw [hZU, ht] at rat_norm_inv_two_le_one
        have := rat_norm_inv_two_le_one
        rw [ht]
        exact c.transform_coordinate_divisor t b denominator_mul_height_le_prod
  · refine ⟨(SchemeGeometry.boundary_ideal_sheaf T j hj).support.compl,
      (mem_closed_compl_1 _ _).mpr hx, ?_⟩
    have hst := transform_away_from_center (𝟙 T.scheme)
      (SchemeGeometry.boundary_ideal_sheaf T j hj) (T.boundary.get ⟨i, hi⟩)
      (SchemeGeometry.boundary_ideal_sheaf T j hj).support.compl
      (fun y hy => by
        have h' : y ∉ (SchemeGeometry.boundary_ideal_sheaf T j hj).support :=
          (mem_closed_compl_1 _ y).mp hy
        simpa using h')
    rw [hst, Scheme.IdealSheafData.comap_id]

theorem boundary_ideal_adapted (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) :
    ideal_sheaf_over_field_condition T.structure_morphism_to_spec (SchemeGeometry.boundary_ideal_sheaf T j hj) :=
  ⟨boundary_ideal_condition T hV j hj, boundary_subscheme_smooth T hV j hj⟩

theorem boundary_transform_mul (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) :
    transform_ideal_sheaf (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj)
          ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme)) *
        SchemeGeometry.boundary_ideal_sheaf T j hj =
      T.boundary.get ⟨j, hj⟩ := by
  have := hV.is_noetherian_of_ideal_morphism
  rw [Scheme.IdealSheafData.comap_id]
  refine ideal_eq_of_locally_eq _ _ fun x => ?_
  by_cases hx : x ∈ (SchemeGeometry.boundary_ideal_sheaf T j hj).support
  · obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, hZU⟩ :=
      exists_boundary_coordinate_chart_1 T hV j hj x hx
    refine ⟨U, hxU, ?_⟩
    have h_le_2821 := hsome j hj b hab
    have tangent_size_one_of_height_axioms : QuasiCompact
        (ideal_locus_morphism (SchemeGeometry.boundary_ideal_sheaf T j hj) (T.boundary.get ⟨j, hj⟩)) :=
      ideal_locus_quasi_compact _ _
    have rat_norm_inv_two_le_one := quasi_compact_restricted_ideal_locus
      (SchemeGeometry.boundary_ideal_sheaf T j hj) (T.boundary.get ⟨j, hj⟩) U
    rw [hZU, h_le_2821] at rat_norm_inv_two_le_one
    have := rat_norm_inv_two_le_one
    rw [restrict_ideal_sheaf_mul, restrict_ideal_transform, hZU, h_le_2821,
      c.coordinate_stratum_locus_kernel b, Scheme.IdealSheafData.top_mul]
  · refine ⟨(SchemeGeometry.boundary_ideal_sheaf T j hj).support.compl,
      (mem_closed_compl_1 _ _).mpr hx, ?_⟩
    have h_loc_11800 : restrict_ideal_sheaf (SchemeGeometry.boundary_ideal_sheaf T j hj)
        (SchemeGeometry.boundary_ideal_sheaf T j hj).support.compl = ⊤ := by
      have h := restrict_pullback_eq_top_off_center (𝟙 T.scheme)
        (SchemeGeometry.boundary_ideal_sheaf T j hj) (SchemeGeometry.boundary_ideal_sheaf T j hj).support.compl
        (fun y hy => by
          have h' : y ∉ (SchemeGeometry.boundary_ideal_sheaf T j hj).support :=
            (mem_closed_compl_1 _ y).mp hy
          simpa using h')
      rwa [pullback_ideal_id] at h
    have hst := transform_away_from_center (𝟙 T.scheme)
      (SchemeGeometry.boundary_ideal_sheaf T j hj) (T.boundary.get ⟨j, hj⟩)
      (SchemeGeometry.boundary_ideal_sheaf T j hj).support.compl
      (fun y hy => by
        have h' : y ∉ (SchemeGeometry.boundary_ideal_sheaf T j hj).support :=
          (mem_closed_compl_1 _ y).mp hy
        simpa using h')
    rw [restrict_ideal_sheaf_mul, hst, Scheme.IdealSheafData.comap_id, h_loc_11800,
      Scheme.IdealSheafData.mul_top]

theorem boundary_transform_support (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) :
    Disjoint
      ((transform_ideal_sheaf (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj)
          ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme))).support : Set ↥T.scheme)
      (((SchemeGeometry.boundary_ideal_sheaf T j hj).support : Set ↥T.scheme)) := by
  have := hV.is_noetherian_of_ideal_morphism
  rw [Scheme.IdealSheafData.comap_id, Set.disjoint_right]
  intro x hx
  obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, hZU⟩ :=
    exists_boundary_coordinate_chart_1 T hV j hj x hx
  have h_le_2821 := hsome j hj b hab
  have tangent_size_one_of_height_axioms : QuasiCompact
      (ideal_locus_morphism (SchemeGeometry.boundary_ideal_sheaf T j hj) (T.boundary.get ⟨j, hj⟩)) :=
    ideal_locus_quasi_compact _ _
  have rat_norm_inv_two_le_one := quasi_compact_restricted_ideal_locus
    (SchemeGeometry.boundary_ideal_sheaf T j hj) (T.boundary.get ⟨j, hj⟩) U
  rw [hZU, h_le_2821] at rat_norm_inv_two_le_one
  have := rat_norm_inv_two_le_one
  have hres : restrict_ideal_sheaf (transform_ideal_sheaf (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj)
      (T.boundary.get ⟨j, hj⟩)) U = ⊤ := by
    rw [restrict_ideal_transform, hZU, h_le_2821]
    exact c.coordinate_stratum_locus_kernel b
  exact not_mem_support_of_restrict_top _ U hres x hxU

theorem erase_boundary_take (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) :
    ((SchemeGeometry.boundary_at_index T j hj).eraseIdx j).take (T.boundary.length - 1) =
      T.boundary.eraseIdx j := by
  have hlist : (T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
        (transform_ideal_sheaf (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj)) =
      T.boundary.map (fun D =>
        transform_ideal_sheaf (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj) (D.comap (𝟙 T.scheme))) := by
    simp only [List.map_map, Function.comp_def]
  have key := erase_idx_map_of_fixed_elsewhere
    (fun D : T.scheme.IdealSheafData =>
      transform_ideal_sheaf (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj) (D.comap (𝟙 T.scheme)))
    T.boundary j
    (fun i h hij => transform_boundary_id T hV j hj i h hij)
  have hlen : j < (T.boundary.map (fun D =>
      transform_ideal_sheaf (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj)
        (D.comap (𝟙 T.scheme)))).length := by
    simpa using hj
  show ((((T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
        (transform_ideal_sheaf (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj))) ++
      [pullback_ideal_sheaf (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj)]).eraseIdx j).take
      (T.boundary.length - 1) = T.boundary.eraseIdx j
  rw [hlist, List.eraseIdx_append_of_lt_length hlen, key]
  exact List.take_left' (List.length_eraseIdx_of_lt hj)

theorem boundary_stage_boundary (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing)
    (j : ℕ) (hj : j < T.boundary.length) :
    ideal_sheaves_over_field ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec)
      ((((SchemeGeometry.boundary_at_index T j hj).eraseIdx j).take (T.boundary.length - 1)).map
        fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) := by
  rw [erase_boundary_take T hV j hj]
  exact ideal_sheaves_over_field_restrict_component T.structure_morphism_to_spec T.boundary hV.scheme_compatibility j hj
    (T.boundary.get ⟨j, hj⟩) rfl

end SchemeGeometry_8

end SchemeGeometry_7

end
