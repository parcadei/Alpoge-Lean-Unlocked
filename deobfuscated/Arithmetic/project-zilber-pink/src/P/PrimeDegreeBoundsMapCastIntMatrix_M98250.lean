import Mathlib
import P.AnalyticCoordinateData_M41451

set_option autoImplicit false

namespace is_admissible_matrix.K.NaturalArithmetic_4

open SiegelGeometry

section Gen
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)}

theorem closed_subset {W : Set A} (h : F.Closed_1 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun τ hτ => hτ.1

theorem closed_inter_1 {Y Z : Set A} (hY : F.Closed_1 X 𝓕 Y) (int_109 : F.Closed_1 X 𝓕 Z) : F.Closed_1 X 𝓕 (Y ∩ Z) := by
  obtain ⟨T1, h1, rfl⟩ := hY
  obtain ⟨adjoint_translation_formula, h2, rfl⟩ := int_109
  refine ⟨T1 ∪ adjoint_translation_formula, Set.union_subset h1 h2, ?_⟩
  ext τ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨⟨hx, ha⟩, -, hb⟩
    exact ⟨hx, fun f hf => hf.elim (ha f) (hb f)⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx, fun f hf => h f (Or.inl hf)⟩, hx, fun f hf => h f (Or.inr hf)⟩

theorem interpolation_data_mono {W₁ W₂ : Set A} (h : W₁ ⊆ W₂) : F.exists_convex_interpolation_data X 𝓕 W₁ ⊆ F.exists_convex_interpolation_data X 𝓕 W₂ := by
  rintro n ⟨c, hc, hcs⟩
  exact ⟨c, hc, fun i => ⟨(hcs i).1, (hcs i).2.trans h⟩⟩

theorem zero_bounded_and_mem_polar {W : Set A} (hW : F.matrix_domain_condition X 𝓕 W) : 0 ∈ F.exists_convex_interpolation_data X 𝓕 W :=
  ⟨fun _ => W, fun i j hij => absurd hij (by rw [Fin.lt_def]; have := i.2; have := j.2; omega), fun _ => ⟨hW, subset_rfl⟩⟩

theorem dimension_mono {W₁ W₂ : Set A} (hb : BddAbove (F.exists_convex_interpolation_data X 𝓕 W₂)) (hW₁ : F.matrix_domain_condition X 𝓕 W₁) (h : W₁ ⊆ W₂) :
    F.dim X 𝓕 W₁ ≤ F.dim X 𝓕 W₂ :=
  csSup_le_csSup hb ⟨0, zero_bounded_and_mem_polar hW₁⟩ (interpolation_data_mono h)

theorem dimension_eq_infimum {is_subalgebra_orbit_image : Set A → Prop} (hb : BddAbove (F.exists_convex_interpolation_data X 𝓕 X)) (intermediate_field_valuation_condition_holds_3 : ∀ S, is_subalgebra_orbit_image S → F.matrix_domain_condition X 𝓕 S)
    {W S0 : Set A} (h : IsLeast {S | is_subalgebra_orbit_image S ∧ W ⊆ S} S0) :
    sInf {n | ∃ S, is_subalgebra_orbit_image S ∧ W ⊆ S ∧ F.dim X 𝓕 S = n} = F.dim X 𝓕 S0 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨S0, h.1.1, h.1.2, rfl⟩
  · refine le_csInf ⟨F.dim X 𝓕 S0, S0, h.1.1, h.1.2, rfl⟩ ?_
    rintro n ⟨S, hS, h_loc_8291, rfl⟩
    exact dimension_mono (hb.mono (interpolation_data_mono (closed_subset (intermediate_field_valuation_condition_holds_3 S hS).1))) (intermediate_field_valuation_condition_holds_3 S0 h.1.1) (h.2 ⟨hS, h_loc_8291⟩)

end Gen

structure CubicSplittingHeightData {A A' : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (X' : Set A') (𝓕' : Set (A' → ℂ)) (φ : Set A → Set A') :
    Prop where
  U : ∀ W W₁, φ (W ∪ W₁) = φ W ∪ φ W₁
  e : φ ∅ = ∅
  B : Set.BijOn φ {W | F.Closed_1 X 𝓕 W} {W' | F.Closed_1 X' 𝓕' W' ∧ W' ⊆ φ X}
  Uc : ∀ W W₁, F.Closed_1 X 𝓕 W → F.Closed_1 X 𝓕 W₁ → F.Closed_1 X 𝓕 (W ∪ W₁)
  c0 : F.Closed_1 X 𝓕 ∅
  total_degree_X_and_coeff_le_one : F.Closed_1 X 𝓕 X

section Iso
variable {A A' : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {X' : Set A'} {𝓕' : Set (A' → ℂ)} {φ : Set A → Set A'}
  (h : CubicSplittingHeightData X 𝓕 X' 𝓕' φ)
include h

theorem mono {W W₁ : Set A} (hs : W ⊆ W₁) : φ W ⊆ φ W₁ := by
  have e := h.U W W₁
  rw [Set.union_eq_right.2 hs] at e
  rw [e]
  exact Set.subset_union_left

theorem exists_root_reflection_matrix {W W₁ : Set A} (hW : F.Closed_1 X 𝓕 W) (hW₁ : F.Closed_1 X 𝓕 W₁) (hs : φ W ⊆ φ W₁) : W ⊆ W₁ := by
  have e : φ (W ∪ W₁) = φ W₁ := by rw [h.U, Set.union_eq_right.2 hs]
  have e2 : W ∪ W₁ = W₁ := h.B.injOn (h.Uc W W₁ hW hW₁) hW₁ e
  rw [← e2]
  exact Set.subset_union_left

theorem ssubset_iff_image_ssubset {W W₁ : Set A} (hW : F.Closed_1 X 𝓕 W) (hW₁ : F.Closed_1 X 𝓕 W₁) : W ⊂ W₁ ↔ φ W ⊂ φ W₁ := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨mono h h1, fun h3 => h2 (exists_root_reflection_matrix h hW₁ hW h3)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨exists_root_reflection_matrix h hW hW₁ h1, fun h3 => h2 (mono h h3)⟩

theorem prime_degree_bounds_map_cast_int_matrix {W : Set A} (hW : F.Closed_1 X 𝓕 W) : F.Closed_1 X' 𝓕' (φ W) ∧ φ W ⊆ φ X := h.B.mapsTo hW

theorem surjective_aeval_of_presentation_equiv {W' : Set A'} (hW' : F.Closed_1 X' 𝓕' W') (hs : W' ⊆ φ X) : ∃ W, F.Closed_1 X 𝓕 W ∧ φ W = W' := by
  obtain ⟨W, hW, e⟩ := h.B.surjOn ⟨hW', hs⟩
  exact ⟨W, hW, e⟩

theorem lattice_condition_mul_vec_iff {W : Set A} (hW : F.Closed_1 X 𝓕 W) : W.Nonempty ↔ (φ W).Nonempty := by
  rw [Set.nonempty_iff_ne_empty, Set.nonempty_iff_ne_empty, not_iff_not]
  constructor
  · rintro rfl
    exact h.e
  · intro e
    rw [← h.e] at e
    exact h.B.injOn hW h.c0 e

theorem matrix_domain_iff_image {W : Set A} (hW : F.Closed_1 X 𝓕 W) : F.matrix_domain_condition X 𝓕 W ↔ F.matrix_domain_condition X' 𝓕' (φ W) := by
  constructor
  · rintro ⟨-, eva_108, hirr⟩
    refine ⟨(prime_degree_bounds_map_cast_int_matrix h hW).1, (lattice_condition_mul_vec_iff h hW).1 eva_108, fun Y' Z' hY' hZ' hs => ?_⟩
    have h_loc_19477 := (prime_degree_bounds_map_cast_int_matrix h h.total_degree_X_and_coeff_le_one).1
    obtain ⟨Y, hY, h_diff_28⟩ := surjective_aeval_of_presentation_equiv h (closed_inter_1 hY' h_loc_19477) Set.inter_subset_right
    obtain ⟨Z, int_109, h_loc_22377⟩ := surjective_aeval_of_presentation_equiv h (closed_inter_1 hZ' h_loc_19477) Set.inter_subset_right
    have h_loc_22594 : φ W ⊆ φ X := (prime_degree_bounds_map_cast_int_matrix h hW).2
    have h1 : φ W ⊆ φ (Y ∪ Z) := by
      rw [h.U, h_diff_28, h_loc_22377]
      intro a ha
      rcases hs ha with h' | h'
      · exact Or.inl ⟨h', h_loc_22594 ha⟩
      · exact Or.inr ⟨h', h_loc_22594 ha⟩
    rcases hirr Y Z hY int_109 (exists_root_reflection_matrix h hW (h.Uc Y Z hY int_109) h1) with h3 | h3
    · left
      exact (mono h h3).trans (h_diff_28 ▸ Set.inter_subset_left)
    · right
      exact (mono h h3).trans (h_loc_22377 ▸ Set.inter_subset_left)
  · rintro ⟨-, eva_108, hirr⟩
    refine ⟨hW, (lattice_condition_mul_vec_iff h hW).2 eva_108, fun Y Z hY int_109 hs => ?_⟩
    have h1 := mono h hs
    rw [h.U] at h1
    rcases hirr (φ Y) (φ Z) (prime_degree_bounds_map_cast_int_matrix h hY).1 (prime_degree_bounds_map_cast_int_matrix h int_109).1 h1 with h3 | h3
    · exact Or.inl (exists_root_reflection_matrix h hW hY h3)
    · exact Or.inr (exists_root_reflection_matrix h hW int_109 h3)

theorem interpolation_data_map {W : Set A} (hW : F.Closed_1 X 𝓕 W) : F.exists_convex_interpolation_data X 𝓕 W = F.exists_convex_interpolation_data X' 𝓕' (φ W) := by
  ext n
  constructor
  · rintro ⟨c, hc, hcs⟩
    refine ⟨φ ∘ c, fun i j hij => ?_, fun i => ⟨(matrix_domain_iff_image h (hcs i).1.1).1 (hcs i).1, mono h (hcs i).2⟩⟩
    exact (ssubset_iff_image_ssubset h (hcs i).1.1 (hcs j).1.1).1 (hc hij)
  · rintro ⟨c', hc', hcs'⟩
    have hd : ∀ i, ∃ D, F.Closed_1 X 𝓕 D ∧ φ D = c' i := fun i =>
      surjective_aeval_of_presentation_equiv h (hcs' i).1.1 ((hcs' i).2.trans (prime_degree_bounds_map_cast_int_matrix h hW).2)
    choose d hdc hde using hd
    refine ⟨d, fun i j hij => (ssubset_iff_image_ssubset h (hdc i) (hdc j)).2 (by rw [hde, hde]; exact hc' hij), fun i =>
      ⟨(matrix_domain_iff_image h (hdc i)).2 (by rw [hde]; exact (hcs' i).1), exists_root_reflection_matrix h (hdc i) hW (by rw [hde]; exact (hcs' i).2)⟩⟩

theorem trdeg_quotient_of_ker_aeval {W : Set A} (hW : F.Closed_1 X 𝓕 W) : F.dim X 𝓕 W = F.dim X' 𝓕' (φ W) := by
  unfold F.dim
  rw [interpolation_data_map h hW]

end Iso

theorem symmetric_transform_components : is_admissible_matrix.analytic_derivative_condition_23 := by
  intro A A' X 𝓕 is_subalgebra_orbit_image X' 𝓕' h_arg_2979 φ hN' hS' h_loc_17227 hU h0 hB hUc h_loc_12695 h_loc_7120
  classical
  have h_loc_8274 : F.Closed_1 X 𝓕 X := ((h_loc_7120 X).1 h_loc_17227).1
  have h : CubicSplittingHeightData X 𝓕 X' 𝓕' φ := ⟨hU, h0, hB, hUc, h_loc_12695, h_loc_8274⟩
  have h_loc_5444 : h_arg_2979 (φ X) := ((h_loc_7120 X).1 h_loc_17227).2
  have intermediate_field_valuation_condition_holds_3 : ∀ S, is_subalgebra_orbit_image S → F.matrix_domain_condition X 𝓕 S := fun S hS =>
    (matrix_domain_iff_image h ((h_loc_7120 S).1 hS).1).2 (hS'.1 _ ((h_loc_7120 S).1 hS).2)
  have h_loc_11777 : ∀ W, F.matrix_domain_condition X 𝓕 W → ∃ S0, IsLeast {S | is_subalgebra_orbit_image S ∧ W ⊆ S} S0 ∧
      IsLeast {S' | h_arg_2979 S' ∧ φ W ⊆ S'} (φ S0) ∧ F.Closed_1 X 𝓕 S0 := by
    intro W hW
    obtain ⟨S', h_arg_2164⟩ := hS'.2 (φ W) ((matrix_domain_iff_image h hW.1).1 hW)
    have h_subset_9 : S' ⊆ φ X := h_arg_2164.2 ⟨h_loc_5444, mono h (closed_subset hW.1)⟩
    obtain ⟨S0, h_arg_4911, h_loc_22765⟩ := surjective_aeval_of_presentation_equiv h (hS'.1 S' h_arg_2164.1.1).1 h_subset_9
    have hS0 : is_subalgebra_orbit_image S0 := (h_loc_7120 S0).2 ⟨h_arg_4911, h_loc_22765 ▸ h_arg_2164.1.1⟩
    refine ⟨S0, ⟨⟨hS0, exists_root_reflection_matrix h hW.1 h_arg_4911 (h_loc_22765 ▸ h_arg_2164.1.2)⟩, ?_⟩, h_loc_22765 ▸ h_arg_2164, h_arg_4911⟩
    rintro S ⟨hS, h_loc_8291⟩
    have hSc := ((h_loc_7120 S).1 hS).1
    exact exists_root_reflection_matrix h h_arg_4911 hSc (h_loc_22765 ▸ h_arg_2164.2 ⟨((h_loc_7120 S).1 hS).2, mono h h_loc_8291⟩)
  have hbdd : BddAbove (F.exists_convex_interpolation_data X 𝓕 X) := by
    rw [interpolation_data_map h h_loc_8274]
    exact hN'.bdd.mono (interpolation_data_mono (closed_subset (prime_degree_bounds_map_cast_int_matrix h h_loc_8274).1))
  have hN : F.NoetherianHeightHypotheses X 𝓕 := by
    refine ⟨h_loc_12695, hUc, fun 𝒞 eva_108 nonvanishing_on_closed_ball_of_frequently => ?_, hbdd⟩
    obtain ⟨Y', hY'⟩ := hN'.wf (φ '' 𝒞) (eva_108.image φ) (by rintro _ ⟨Y, hY, rfl⟩; exact (prime_degree_bounds_map_cast_int_matrix h (nonvanishing_on_closed_ball_of_frequently Y hY)).1)
    obtain ⟨⟨Y, hY, rfl⟩, stable_subspace_of_commuting_span⟩ := hY'
    exact ⟨Y, hY, fun Z int_109 h_le_5853 => exists_root_reflection_matrix h (nonvanishing_on_closed_ball_of_frequently Y hY) (nonvanishing_on_closed_ball_of_frequently Z int_109) (stable_subspace_of_commuting_span ⟨Z, int_109, rfl⟩ (mono h h_le_5853))⟩
  have h_loc_20176 : ∀ W, F.matrix_domain_condition X 𝓕 W → F.local_derivation_defect X 𝓕 is_subalgebra_orbit_image W = F.local_derivation_defect X' 𝓕' h_arg_2979 (φ W) := by
    intro W hW
    obtain ⟨S0, hl, hl', h_arg_4911⟩ := h_loc_11777 W hW
    unfold F.local_derivation_defect
    rw [dimension_eq_infimum hbdd intermediate_field_valuation_condition_holds_3 hl, dimension_eq_infimum hN'.bdd hS'.1 hl', trdeg_quotient_of_ker_aeval h h_arg_4911, trdeg_quotient_of_ker_aeval h hW.1]
  refine ⟨hN, ⟨intermediate_field_valuation_condition_holds_3, fun W hW => (h_loc_11777 W hW).elim fun S0 hS0 => ⟨S0, hS0.1⟩⟩, interpolation_data_map h h_loc_8274, fun h_loc_20420 V hV => ?_⟩
  have h_loc_13694 : ∀ W, F.domain_pair_condition X 𝓕 is_subalgebra_orbit_image V W → F.domain_pair_condition X' 𝓕' h_arg_2979 (φ V) (φ W) := by
    rintro W ⟨hW, hWV, hmax⟩
    refine ⟨(matrix_domain_iff_image h hW.1).1 hW, mono h hWV, fun W'' h_loc_16231 hlt hle => ?_⟩
    obtain ⟨W₂, h_arg_13698, rfl⟩ := surjective_aeval_of_presentation_equiv h h_loc_16231.1 (hle.trans (prime_degree_bounds_map_cast_int_matrix h hV.1).2)
    have hW₂ := (matrix_domain_iff_image h h_arg_13698).2 h_loc_16231
    have := hmax W₂ hW₂ ((ssubset_iff_image_ssubset h hW.1 h_arg_13698).2 hlt) (exists_root_reflection_matrix h h_arg_13698 hV.1 hle)
    rwa [h_loc_20176 W hW, h_loc_20176 W₂ hW₂] at this
  refine Set.Finite.of_finite_image (f := φ) ((h_loc_20420 (φ V) ((matrix_domain_iff_image h hV.1).1 hV) (prime_degree_bounds_map_cast_int_matrix h hV.1).2).subset ?_) ?_
  · rintro _ ⟨W, hW, rfl⟩
    exact h_loc_13694 W hW
  · intro W hW W₁ hW₁ e
    exact h.B.injOn hW.1.1 hW₁.1.1 e

end is_admissible_matrix.K.NaturalArithmetic_4
