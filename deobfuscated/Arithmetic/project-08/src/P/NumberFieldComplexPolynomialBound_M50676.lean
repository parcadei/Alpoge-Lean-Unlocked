module

public import P.ExtensionDegreeCondition_M52356

@[expose] public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

open Module Corollaries_1.DedekindExtensions_1 ComplexConjugate

private lemma complex_set_affine_image {S : Set ℂ} (hS : complex_set_condition_1 S)
    {α : ℂ} (β : ℂ) {r : ℚ} (hα : ‖α‖ = r) :
    complex_set_condition_1 ((fun z ↦ α * z + β) '' S) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
  obtain ⟨q, hq⟩ := hS z hz z' hz'
  exact ⟨r * q, by rw [add_sub_add_right_eq_sub, ← mul_sub, norm_mul, hα, hq]; push_cast; ring⟩

variable {K : Type} [Field K] [NumberField K]

private lemma complex_condition_preimage {σ : K ≃ₐ[ℚ] K} {τ : K →+* ℂ}
    (hτ : ∀ x, τ (σ x) = conj (τ x)) {S : Set ℂ} (hS : complex_set_condition_1 S) :
    automorphism_set_condition_2 σ (τ ⁻¹' S) := by
  intro x hx y hy
  obtain ⟨q, hq⟩ := hS _ hx _ hy
  refine ⟨q, τ.injective ?_⟩
  rw [map_mul, hτ, Complex.mul_conj', map_sub, hq, map_pow, map_ratCast]
  push_cast
  rfl

private lemma cospherical_bound_preimage {σ : K ≃ₐ[ℚ] K} {τ : K →+* ℂ}
    (hτ : ∀ x, τ (σ x) = conj (τ x)) (hC : collinear_or_cospherical_of_affine_norm_eq) {S : Set ℂ} {α β : ℂ} (hα : α ≠ 0)
    {B : ℕ} (h_loc_18716 : ∀ T ⊆ S, Collinear ℝ T ∨ EuclideanGeometry.Cospherical T → T.encard ≤ B) :
    bounded_galois_orbit σ (τ ⁻¹' ((fun z ↦ α * z + β) '' S)) B := by
  intro a b c d eva_108
  have hne' : (τ a, τ b, τ c, τ d) ≠ (0, 0, 0, 0) := by
    contrapose! eva_108
    simp only [Prod.mk.injEq, map_eq_zero_iff τ τ.injective] at eva_108 ⊢
    exact eva_108
  let T := {z ∈ S | τ a * (α * z + β) * conj (α * z + β) + τ b * (α * z + β) +
    τ c * conj (α * z + β) + τ d = 0}
  have hT : T.encard ≤ B :=
    h_loc_18716 T (Set.sep_subset _ _) (hC α β _ _ _ _ T hα hne' fun z hz ↦ hz.2)
  refine le_trans ?_ hT
  rw [← τ.injective.encard_image]
  refine (Set.encard_le_encard ?_).trans (Set.encard_image_le (fun z ↦ α * z + β) T)
  rintro _ ⟨x, ⟨⟨z, hz, hzx⟩, hx⟩, rfl⟩
  refine ⟨z, ⟨hz, ?_⟩, hzx⟩
  have h := congrArg τ hx
  simp only [map_add, map_mul, hτ, map_zero] at h
  simp only at hzx
  rw [hzx]
  exact h

theorem number_field_complex_polynomial_bound : number_field_polynomial_condition_89 := by
  intro hU hQ hI hC B N hCB projective_scalar_extension S hS hlt
  by_cases h_arg_479 : ∃ T ⊆ S, B < T.encard ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)
  · obtain ⟨T, hTS, hT, h_loc_8965⟩ := h_arg_479
    exact projective_scalar_extension S T hS hTS hT h_loc_8965
  exfalso
  have h_loc_18716 : ∀ T ⊆ S, Collinear ℝ T ∨ EuclideanGeometry.Cospherical T → T.encard ≤ B :=
    fun T hTS h ↦ not_lt.1 fun hB ↦ h_arg_479 ⟨T, hTS, hB, h⟩
  have hB : (B : ℕ∞) < S.encard := lt_of_le_of_lt (by exact_mod_cast (by omega : B ≤ B + N + 1)) hlt
  have hN : (N : ℕ∞) < S.encard := lt_of_le_of_lt (by exact_mod_cast (by omega : N ≤ B + N + 1)) hlt
  obtain ⟨U, O, hU', hO, h_mem_1740⟩ := Set.one_lt_encard_iff.1
    (lt_of_le_of_lt (by exact_mod_cast (by omega : 1 ≤ B + N + 1)) hlt)
  set α : ℂ := (U - O)⁻¹ with h_loc_7181
  have hα : α ≠ 0 := inv_ne_zero (sub_ne_zero.2 h_mem_1740)
  let w : ℂ → ℂ := fun z ↦ α * z + (-O * α)
  have h_loc_13392 : α * (U - O) = 1 := inv_mul_cancel₀ (sub_ne_zero.2 h_mem_1740)
  have hw : Function.Injective w := fun z z' h ↦ mul_left_cancel₀ hα (add_right_cancel h)
  obtain ⟨q, hq⟩ := hS U hU' O hO
  have hS₁ : complex_set_condition_1 (w '' S) :=
    complex_set_affine_image hS (-O * α) (r := q⁻¹) (by
      rw [h_loc_7181, norm_inv, hq]; push_cast; rfl)
  by_cases h_loc_17422 : ∀ z ∈ S, (w z).im = 0
  · refine hB.not_ge (h_loc_18716 S subset_rfl (hC α (-O * α) 0 1 (-1) 0 S hα (by simp) ?_))
    intro z hz
    rw [Complex.conj_eq_iff_im.2 (h_loc_17422 z hz)]
    ring
  obtain ⟨z₀, hz₀, has_fderiv_at_im_of_has_deriv_at⟩ := not_forall₂.1 h_loc_17422
  have h0 : (0 : ℂ) ∈ w '' S := ⟨O, hO, by simp only [w]; ring⟩
  have h1 : (1 : ℂ) ∈ w '' S := ⟨U, hU', by simp only [w]; linear_combination h_loc_13392⟩
  obtain ⟨k, hk, exists_bounded_lattice_generators_1⟩ := hU _ hS₁ h0 h1 ⟨w z₀, ⟨z₀, hz₀, rfl⟩, has_fderiv_at_im_of_has_deriv_at⟩
  obtain ⟨K, _, _, σ, τ, hτ, hfix, hsurj⟩ := hQ k hk
  have hrange : w '' S ⊆ Set.range τ := by
    intro u hu
    obtain ⟨a, b, rfl⟩ := exists_bounded_lattice_generators_1 u hu
    exact hsurj a b
  have h_loc_11807 : ∀ x, σ (σ x) = x := fun x ↦ τ.injective (by rw [hτ, hτ, Complex.conj_conj])
  obtain ⟨x₀, hx₀⟩ := hrange ⟨z₀, hz₀, rfl⟩
  have h_exists_144 : ∃ x, σ x ≠ x := ⟨x₀, fun h ↦ has_fderiv_at_im_of_has_deriv_at (Complex.conj_eq_iff_im.1 (by
    rw [← hx₀, ← hτ, h]))⟩
  have hcard : (τ ⁻¹' (w '' S)).encard = S.encard := by
    rw [← τ.injective.encard_image, Set.image_preimage_eq_of_subset hrange, hw.encard_image]
  refine hN.not_ge (hcard ▸ hCB K σ _ (hI K σ h_loc_11807 hfix h_exists_144) (complex_condition_preimage hτ hS₁)
    (cospherical_bound_preimage hτ hC hα h_loc_18716))

end Corollaries_1.ArithmeticHeights_1
