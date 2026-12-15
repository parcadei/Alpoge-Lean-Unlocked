import Mathlib
import P.ExistsIntermediateFieldWithIndepGenera_M07519
set_option autoImplicit false

namespace SiegelGeometry.F

variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {is_subalgebra_orbit_image : Set A → Prop}

private theorem local_derivation_defect_le_dim_sub {W T : Set A} (hT : is_subalgebra_orbit_image T) (h_le_8599 : W ⊆ T) :
    local_derivation_defect X 𝓕 is_subalgebra_orbit_image W ≤ (dim X 𝓕 T : ℤ) - dim X 𝓕 W := by
  unfold local_derivation_defect
  have h : sInf {n | ∃ S, is_subalgebra_orbit_image S ∧ W ⊆ S ∧ dim X 𝓕 S = n} ≤ dim X 𝓕 T :=
    Nat.sInf_le ⟨T, hT, h_le_8599, rfl⟩
  omega

private theorem exists_least_orbit_closure
    (hmono : ∀ W W', W ⊆ W' → dim X 𝓕 W ≤ dim X 𝓕 W')
    (h_loc_11777 : ∀ W, matrix_domain_condition X 𝓕 W → ∃ S, IsLeast {S | is_subalgebra_orbit_image S ∧ W ⊆ S} S) {W : Set A}
    (hW : matrix_domain_condition X 𝓕 W) :
    ∃ T, is_subalgebra_orbit_image T ∧ W ⊆ T ∧ (∀ T', is_subalgebra_orbit_image T' → W ⊆ T' → T ⊆ T') ∧
      local_derivation_defect X 𝓕 is_subalgebra_orbit_image W = (dim X 𝓕 T : ℤ) - dim X 𝓕 W := by
  obtain ⟨T, ⟨hT, h_le_8599⟩, hei_109⟩ := h_loc_11777 W hW
  refine ⟨T, hT, h_le_8599, fun T' h₁ h₂ => hei_109 ⟨h₁, h₂⟩, ?_⟩
  unfold local_derivation_defect
  have eva_108 : ({n | ∃ S, is_subalgebra_orbit_image S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : Set ℕ).Nonempty :=
    ⟨_, T, hT, h_le_8599, rfl⟩
  obtain ⟨S, hS, h_loc_8291, hSn⟩ := Nat.sInf_mem eva_108
  have h₁ : sInf {n | ∃ S, is_subalgebra_orbit_image S ∧ W ⊆ S ∧ dim X 𝓕 S = n} ≤ dim X 𝓕 T :=
    Nat.sInf_le ⟨T, hT, h_le_8599, rfl⟩
  have h₂ : dim X 𝓕 T ≤ dim X 𝓕 S := hmono _ _ (hei_109 ⟨hS, h_loc_8291⟩)
  have h₃ : sInf {n | ∃ S, is_subalgebra_orbit_image S ∧ W ⊆ S ∧ dim X 𝓕 S = n} = dim X 𝓕 T := by omega
  rw [h₃]

theorem complex_binary_matrix_of_symplectic_shift : exists_symplectic_action_with_shift → complex_binary_matrix := by
  intro h1 A X 𝓕 is_subalgebra_orbit_image hN hS0 h_arg_10670 S V hS hV h_le_3214
  obtain ⟨-, -, -, hmono, intermediate_field_valuation_condition_holds_3⟩ := h1 A X 𝓕 hN
  have hlt : ∀ W W', matrix_domain_condition X 𝓕 W → matrix_domain_condition X 𝓕 W' → W ⊂ W' →
      dim X 𝓕 W < dim X 𝓕 W' := fun W W' hW hW' h => (intermediate_field_valuation_condition_holds_3 W hW).2 W' hW' h
  refine ⟨{Q | domain_pair_condition X 𝓕 is_subalgebra_orbit_image V Q ∧ coordinate_triple_condition X 𝓕 is_subalgebra_orbit_image S V Q},
    (h_arg_10670 V hV).subset fun Q hQ => hQ.1, fun Q hQ => hQ.2, ?_⟩
  rintro W ⟨T, hT, -, h_arg_14233, hdim⟩
  have hW : matrix_domain_condition X 𝓕 W := h_arg_14233.prop.1
  have hWV : W ⊆ V := fun x hx => (h_arg_14233.prop.2 hx).1
  have h_le_8599 : W ⊆ T := fun x hx => (h_arg_14233.prop.2 hx).2
  have h_lt_850 : local_derivation_defect X 𝓕 is_subalgebra_orbit_image W < (dim X 𝓕 S : ℤ) - dim X 𝓕 V := by
    have := local_derivation_defect_le_dim_sub (X := X) (𝓕 := 𝓕) hT h_le_8599
    omega
  set D : Set ℕ := {d | ∃ W', matrix_domain_condition X 𝓕 W' ∧ W ⊆ W' ∧ W' ⊆ V ∧
    local_derivation_defect X 𝓕 is_subalgebra_orbit_image W' ≤ local_derivation_defect X 𝓕 is_subalgebra_orbit_image W ∧ dim X 𝓕 W' = d}
  have h_loc_14352 : D.Nonempty := ⟨_, W, hW, subset_rfl, hWV, le_rfl, rfl⟩
  have h_loc_6824 : BddAbove D := ⟨dim X 𝓕 V, by
    rintro _ ⟨W', -, -, h_arg_4670, -, rfl⟩
    exact hmono _ _ h_arg_4670⟩
  obtain ⟨U, hU, hWU, hUV, h_loc_23227, hdU⟩ := Nat.sSup_mem h_loc_14352 h_loc_6824
  have h_loc_20420 : domain_pair_condition X 𝓕 is_subalgebra_orbit_image V U := by
    refine ⟨hU, hUV, fun U' hU' hUU' h_arg_1634 => ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    have hmem : dim X 𝓕 U' ∈ D := ⟨U', hU', hWU.trans hUU'.subset, h_arg_1634, hcon.trans h_loc_23227, rfl⟩
    have h₁ := le_csSup h_loc_6824 hmem
    have h₂ := hlt _ _ hU hU' hUU'
    omega
  obtain ⟨T', hT', hUT', h_loc_11777, h_arg_14401⟩ := exists_least_orbit_closure hmono hS0.2 hU
  refine ⟨U, ⟨h_loc_20420, T', hT', h_loc_11777 S hS (hUV.trans h_le_3214),
    ⟨⟨hU, Set.subset_inter hUV hUT'⟩, ?_⟩, ?_⟩, hWU⟩
  · rintro Y ⟨hY, h_arg_10999⟩ hUY
    by_contra h_loc_304
    have hss : U ⊂ Y := ⟨hUY, h_loc_304⟩
    have h₁ := h_loc_20420.2.2 Y hY hss (h_arg_10999.trans Set.inter_subset_left)
    have h₂ := local_derivation_defect_le_dim_sub (X := X) (𝓕 := 𝓕) hT'
      (h_arg_10999.trans Set.inter_subset_right)
    have h₃ := hlt _ _ hU hY hss
    omega
  · omega

end SiegelGeometry.F
