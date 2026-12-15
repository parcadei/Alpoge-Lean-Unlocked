module
public import P.FractionalLinearDifference_M62941

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open AbcStatement_1 w_arith.V.EffectiveForm_1 IntegralPolynomialModules

private theorem mem_line_iff_normalized_im_eq_zero {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) {O U : ℂ}
    (hO : O ∈ complex_region_1 a b c) (hU : U ∈ complex_region_1 a b c) (h_loc_13606 : O ≠ U) (z : ℂ) :
    z ∈ complex_region_1 a b c ↔ ((z - O) / (U - O)).im = 0 := by
  have hd : U - O ≠ 0 := sub_ne_zero.2 h_loc_13606.symm
  simp only [complex_region_1, Set.mem_ofPred_eq] at hO hU ⊢
  rw [Complex.div_im, ← sub_div, div_eq_zero_iff, or_iff_left (Complex.normSq_pos.2 hd).ne']
  simp only [Complex.sub_re, Complex.sub_im]
  constructor
  · intro hz
    rcases hab with ha | hb
    · refine mul_left_cancel₀ ha ?_
      linear_combination (z.im - O.im) * (hU - hO) - (U.im - O.im) * (hz - hO)
    · refine mul_left_cancel₀ hb ?_
      linear_combination (U.re - O.re) * (hz - hO) - (z.re - O.re) * (hU - hO)
  · intro h
    have twisted_real_part_cosine_bound : U.re - O.re ≠ 0 ∨ U.im - O.im ≠ 0 := by
      by_contra! h'
      exact hd (Complex.ext (by simpa using h'.1) (by simpa using h'.2))
    rcases twisted_real_part_cosine_bound with twisted_real_part_cosine_bound | has_fderiv_at_im_of_has_deriv_at
    · refine mul_left_cancel₀ twisted_real_part_cosine_bound ?_
      linear_combination (z.re - O.re) * (hU - hO) + b * h + (U.re - O.re) * hO
    · refine mul_left_cancel₀ has_fderiv_at_im_of_has_deriv_at ?_
      linear_combination (z.im - O.im) * (hU - hO) - a * h + (U.im - O.im) * hO

private theorem dist_normalized_eq (O U z w : ℂ) :
    dist ((z - O) / (U - O)) ((w - O) / (U - O)) = dist z w / dist U O := by
  rw [Complex.dist_eq, Complex.dist_eq, Complex.dist_eq, div_sub_div_same,
    sub_sub_sub_cancel_right, norm_div]

private theorem complex_set_condition_normalize {S : Set ℂ} (hS : complex_set_condition_1 S)
    {O U : ℂ} (hO : O ∈ S) (hU : U ∈ S) :
    complex_set_condition_1 ((fun z ↦ (z - O) / (U - O)) '' S) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  obtain ⟨q, hq⟩ := hS z hz w hw
  obtain ⟨r, hr⟩ := hS U hU O hO
  exact ⟨q / r, by rw [div_sub_div_same, sub_sub_sub_cancel_right, norm_div, hq, hr, Rat.cast_div]⟩

private theorem normalized_distance_condition {g g' : ℕ} {O U z w : ℂ} (hzw : distance_condition g z w)
    (h_loc_13606 : distance_condition g' O U) :
    distance_condition (g * g') ((z - O) / (U - O)) ((w - O) / (U - O)) := by
  obtain ⟨s, hs, hs'⟩ := hzw
  obtain ⟨r, hr, hr'⟩ := h_loc_13606
  exact ⟨s / r, hs.hol_100 hr, by rw [dist_normalized_eq, hs', dist_comm, hr', Rat.cast_div]⟩

private theorem distance_condition_mul {b g' : ℕ} {O U z w : ℂ} (h_loc_13606 : O ≠ U)
    (h : distance_condition b ((z - O) / (U - O)) ((w - O) / (U - O))) (hr : distance_condition g' O U) :
    distance_condition (g' * b) z w := by
  obtain ⟨s, hs, hs'⟩ := h
  obtain ⟨r, hr, hr'⟩ := hr
  have hr0 : (r : ℝ) ≠ 0 := hr' ▸ dist_ne_zero.2 h_loc_13606
  rw [dist_normalized_eq, dist_comm U O, hr'] at hs'
  refine ⟨r * s, hr.mul hs, ?_⟩
  rw [Rat.cast_mul, ← hs', mul_div_cancel₀ _ hr0]

theorem complex_rational_distance_condition : field_height_condition := by
  intro G G' hGG' h_arg_4869 g S hS a b c hab u w hu hw h_loc_23872 hwu
  rintro z ⟨h_mem_158, h_mem_2075⟩ i
  obtain ⟨hinj, h_subset_95, hud⟩ := hu
  have h_loc_13606 : u 0 ≠ u 1 := fun h ↦ absurd (hinj h) (by decide)
  have hd : u 1 - u 0 ≠ 0 := sub_ne_zero.2 h_loc_13606.symm
  set φ : ℂ → ℂ := fun z ↦ (z - u 0) / (u 1 - u 0) with hφ
  have h_inj_167 : Function.Injective φ := fun z w h ↦ by
    simpa [hφ, div_left_inj' hd] using h
  have hL := mem_line_iff_normalized_im_eq_zero hab (h_subset_95 0).2 (h_subset_95 1).2 h_loc_13606
  have hr : distance_condition g (u 0) (u 1) := hud 0 1
  have h0 : φ (u 0) = 0 := by simp [hφ]
  have h1 : φ (u 1) = 1 := div_self hd
  have h_loc_4901 (j : Fin 5) (k : Fin 2) : distance_condition (g * g) (φ (w j)) (φ (u k)) :=
    normalized_distance_condition (hwu _ ⟨j, rfl⟩ k) hr
  have key := h_arg_4869 (g * g) (φ '' S)
    (complex_set_condition_normalize hS (h_subset_95 0).1 (h_subset_95 1).1) ⟨u 0, (h_subset_95 0).1, h0⟩
    ⟨u 1, (h_subset_95 1).1, h1⟩ (φ ∘ w) (h_inj_167.comp hw)
    (fun j ↦ ⟨⟨w j, (h_loc_23872 j).1, rfl⟩, fun h ↦ (h_loc_23872 j).2 ((hL _).2 h), h0 ▸ h_loc_4901 j 0, h1 ▸ h_loc_4901 j 1⟩)
    (φ z) ⟨z, h_mem_158, rfl⟩ ((hL z).1 h_mem_2075)
  have hb : g * G (g * g) ≤ G' g := by
    have h := hGG'.1
    refine hGG'.le (i := 3) ?_ (by norm_num)
    exact h.mat_101 (h.le_iterate_of_growth 2 g)
      (h.apply_le_iterate_succ (h.up (h.mat_101 (h.le_iterate_of_growth 0 g) (h.le_iterate_of_growth 0 g)) (by norm_num)))
  fin_cases i
  · exact (distance_condition_mul h_loc_13606 (h0 ▸ key.1 : distance_condition _ (φ z) (φ (u 0))) hr).mono hb
  · exact (distance_condition_mul h_loc_13606 (h1 ▸ key.2 : distance_condition _ (φ z) (φ (u 1))) hr).mono hb

end Corollaries_1.NumberFieldPolynomials_4
