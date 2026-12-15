module
public import P.ExtensionDegreeCondition_M52356

@[expose] public section

namespace Corollaries_1.ArithmeticHeights_1

private theorem complex_set_condition_normalize {S : Set ℂ} (hS : complex_set_condition_1 S)
    {O U : ℂ} (hO : O ∈ S) (hU : U ∈ S) :
    complex_set_condition_1 ((fun z ↦ (z - O) / (U - O)) '' S) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  obtain ⟨q, hq⟩ := hS z hz w hw
  obtain ⟨r, hr⟩ := hS U hU O hO
  exact ⟨q / r, by rw [div_sub_div_same, sub_sub_sub_cancel_right, norm_div, hq, hr, Rat.cast_div]⟩

private theorem im_ratio_eq_zero_of_collinear {T : Set ℂ} (hT : Collinear ℝ T) {O U z : ℂ}
    (hO : O ∈ T) (hU : U ∈ T) (h_loc_13606 : O ≠ U) (hz : z ∈ T) : ((z - O) / (U - O)).im = 0 := by
  obtain ⟨v, wed_100⟩ := (collinear_iff_of_mem hO).1 hT
  obtain ⟨r, hr⟩ := wed_100 z hz
  obtain ⟨s, hs⟩ := wed_100 U hU
  have intermediate_field_valuation_condition_holds_3 : (s : ℂ) * v ≠ 0 := by
    have hd := sub_ne_zero.2 h_loc_13606.symm
    rwa [hs, vadd_eq_add, add_sub_cancel_right, Complex.real_smul] at hd
  have height_cons_one_le_sum : v ≠ 0 := right_ne_zero_of_mul intermediate_field_valuation_condition_holds_3
  rw [hr, hs, vadd_eq_add, vadd_eq_add, add_sub_cancel_right, add_sub_cancel_right,
    Complex.real_smul, Complex.real_smul, mul_div_mul_right _ _ height_cons_one_le_sum, ← Complex.ofReal_div,
    Complex.ofReal_im]

private theorem eq_affine_of_im_ratio_zero {O U z : ℂ} (h_loc_13606 : O ≠ U)
    (hz : ((z - O) / (U - O)).im = 0) : z = ((z - O) / (U - O)).re • (U - O) + O := by
  have hd : U - O ≠ 0 := sub_ne_zero.2 h_loc_13606.symm
  have twisted_real_part_cosine_bound : (((z - O) / (U - O)).re : ℂ) = (z - O) / (U - O) :=
    Complex.ext (by simp) (by simp [hz])
  rw [Complex.real_smul, twisted_real_part_cosine_bound, div_mul_cancel₀ _ hd, sub_add_cancel]

theorem complex_polynomial_bound : multivariate_degree_condition_19 := by
  intro B h_arg_4869 S T hS hTS hB hT
  have h_le_5528 : (B : ℕ∞) < T.encard := (ENat.natCast_lt_natCast.2 B.lt_succ_self).trans hB
  have h_loc_24037 : 1 < T.encard := lt_of_le_of_lt (by exact_mod_cast Nat.le_add_left 1 B) hB
  obtain ⟨O, h_loc_22810, U, hUT, h_loc_13606⟩ := Set.one_lt_encard_iff_nontrivial.1 h_loc_24037
  have hd : U - O ≠ 0 := sub_ne_zero.2 h_loc_13606.symm
  set φ : ℂ → ℂ := fun z ↦ (z - O) / (U - O) with hφ
  have hinj : Function.Injective φ := fun z w h ↦ by
    simpa [hφ, div_left_inj' hd] using h
  refine ⟨{z ∈ S | (φ z).im = 0}, Set.sep_subset _ _, ?_, ?_⟩
  · have h_loc_17422 : (B : ℕ∞) < {w ∈ φ '' S | w.im = 0}.encard := by
      refine h_le_5528.trans_le ((hinj.injOn.encard_image).symm.le.trans (Set.encard_le_encard ?_))
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, hTS hz, rfl⟩, im_ratio_eq_zero_of_collinear hT h_loc_22810 hUT h_loc_13606 hz⟩
    have h0 : (0 : ℂ) ∈ φ '' S := ⟨O, hTS h_loc_22810, by simp [hφ]⟩
    have h1 : (1 : ℂ) ∈ φ '' S := ⟨U, hTS hUT, div_self hd⟩
    calc (S \ {z ∈ S | (φ z).im = 0}).encard
        = (φ '' (S \ {z ∈ S | (φ z).im = 0})).encard := (hinj.injOn.encard_image).symm
      _ ≤ {w ∈ φ '' S | w.im ≠ 0}.encard := by
          refine Set.encard_le_encard ?_
          rintro _ ⟨z, ⟨h_mem_158, hz⟩, rfl⟩
          exact ⟨⟨z, h_mem_158, rfl⟩, fun h ↦ hz ⟨h_mem_158, h⟩⟩
      _ ≤ 4 := h_arg_4869 _ (complex_set_condition_normalize hS (hTS h_loc_22810) (hTS hUT)) h0 h1 h_loc_17422
  · refine collinear_iff_exists_forall_eq_smul_vadd _ |>.2 ⟨O, U - O, fun z hz ↦ ?_⟩
    exact ⟨(φ z).re, eq_affine_of_im_ratio_zero h_loc_13606 hz.2⟩

end Corollaries_1.ArithmeticHeights_1
