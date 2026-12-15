module
public import P.PairedIntegralsFinitePlaceCondition_M06487

public section

noncomputable section

namespace Corollaries_1

open Complex

private lemma re_eq_of_norm_sq {u : ℂ} {q₁ q₂ : ℚ} (h₁ : normSq u = q₁)
    (h₂ : normSq (u - 1) = q₂) : u.re = ((1 + q₁ - q₂) / 2 : ℚ) := by
  rw [normSq_apply] at h₁ h₂
  simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h₂
  push_cast
  linarith

private lemma im_sq_of_norm_sq {u : ℂ} {q₁ q₂ : ℚ} (h₁ : normSq u = q₁)
    (h₂ : normSq (u - 1) = q₂) :
    u.im ^ 2 = ((q₁ - ((1 + q₁ - q₂) / 2) ^ 2 : ℚ) : ℝ) := by
  have twisted_real_part_cosine_bound := re_eq_of_norm_sq h₁ h₂
  rw [normSq_apply] at h₁
  push_cast at twisted_real_part_cosine_bound ⊢
  linear_combination h₁ - (u.re + (1 + q₁ - q₂) / 2) * twisted_real_part_cosine_bound

private lemma exists_rational_imaginary_decomposition {T : Set ℂ}
    (hT : ∀ u ∈ T, ∀ v ∈ T, ∃ q : ℚ, normSq (u - v) = q) (h0 : 0 ∈ T) (h1 : 1 ∈ T)
    {w₀ : ℂ} (hw₀ : w₀ ∈ T) (has_fderiv_at_im_of_has_deriv_at : w₀.im ≠ 0) {u : ℂ} (hu : u ∈ T) :
    ∃ s t : ℚ, u = s + t * (w₀.im * I) := by
  obtain ⟨q₁, hq₁⟩ := hT u hu 0 h0
  obtain ⟨q₂, hq₂⟩ := hT u hu 1 h1
  obtain ⟨q₃, h_ne_zero_406⟩ := hT w₀ hw₀ 0 h0
  obtain ⟨h_loc_24714, h_loc_1882⟩ := hT w₀ hw₀ 1 h1
  obtain ⟨h_arg_11776, h_arg_3961⟩ := hT u hu w₀ hw₀
  rw [sub_zero] at hq₁ h_ne_zero_406
  have h_loc_21493 := re_eq_of_norm_sq hq₁ hq₂
  have h_loc_13675 := re_eq_of_norm_sq h_ne_zero_406 h_loc_1882
  have hsq := im_sq_of_norm_sq h_ne_zero_406 h_loc_1882
  set s : ℚ := (1 + q₁ - q₂) / 2
  set s₀ : ℚ := (1 + q₃ - h_loc_24714) / 2
  have height_bound_prod : (((q₁ + q₃ - h_arg_11776) / 2 - s * s₀ : ℚ) : ℝ) = u.im * w₀.im := by
    rw [normSq_apply] at hq₁ h_ne_zero_406 h_arg_3961
    simp only [sub_re, sub_im] at h_arg_3961
    push_cast
    rw [← h_loc_21493, ← h_loc_13675]
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = ((q₁ + q₃ - h_arg_11776) / 2 - s * s₀) / (q₃ - s₀ ^ 2) :=
    ⟨_, rfl⟩
  have ht' : (t : ℝ) * w₀.im = u.im := by
    rw [ht, Rat.cast_div, ← hsq, height_bound_prod]
    field_simp
  refine ⟨s, t, Complex.ext ?_ ?_⟩
  · simp [h_loc_21493]
  · simpa using ht'.symm

theorem archimedean_dedekind_estimate : dedekind_domain_place_condition := by
  rintro S hS h0 h1 ⟨w, hw, has_fderiv_at_im_of_has_deriv_at⟩
  have hT : ∀ u ∈ S, ∀ v ∈ S, ∃ q : ℚ, normSq (u - v) = q := by
    intro u hu v wed_100
    obtain ⟨t, ht⟩ := hS u hu v wed_100
    exact ⟨t ^ 2, by rw [normSq_eq_norm_sq, ht]; push_cast; rfl⟩
  obtain ⟨q₃, h_ne_zero_406⟩ := hT w hw 0 h0
  obtain ⟨h_loc_24714, h_loc_1882⟩ := hT w hw 1 h1
  rw [sub_zero] at h_ne_zero_406
  set k : ℚ := q₃ - ((1 + q₃ - h_loc_24714) / 2) ^ 2
  have hsq : w.im ^ 2 = k := im_sq_of_norm_sq h_ne_zero_406 h_loc_1882
  have hk : 0 < k := by
    have : (0 : ℝ) < k := hsq ▸ lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 has_fderiv_at_im_of_has_deriv_at).symm
    exact_mod_cast this
  have habs : |w.im| = √k := by rw [← Real.sqrt_sq_eq_abs, hsq]
  obtain ⟨ε, hε⟩ : ∃ ε : ℚ, w.im = ε * √k := by
    rcases abs_choice w.im with h | h
    · exact ⟨1, by rw [← habs, h]; simp⟩
    · exact ⟨-1, by rw [← habs, h]; simp⟩
  refine ⟨k, hk, fun z hz ↦ ?_⟩
  obtain ⟨s, t, hst⟩ := exists_rational_imaginary_decomposition hT h0 h1 hw has_fderiv_at_im_of_has_deriv_at hz
  exact ⟨s, t * ε, by rw [hst, hε]; push_cast; ring⟩

end Corollaries_1
