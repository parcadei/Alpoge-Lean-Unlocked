module
public import P.TwoCubic_M22568

namespace Corollaries_1

open AbcStatement_1 NumberField Real Module

private lemma normalized_delta_pos {δ : ℝ} (hδ : 0 < δ) : 0 < δ / (36 + 5 * δ) := by
  positivity

private lemma polynomial_bound_lt_exp {δ : ℝ} (hδ : 0 < δ) : δ / (36 + 5 * δ) < 1 / 5 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma le_of_rescaled_inequality {δ M Z c : ℝ} (hδ : 0 < δ)
    (h : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M ≤ (1 + δ / (36 + 5 * δ)) * Z + c) :
    M ≤ (6 + δ) * Z + (36 + 5 * δ) / 6 * c := by
  have hpos : 0 < 36 + 5 * δ := by positivity
  have hl : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M = 6 * M / (36 + 5 * δ) := by
    field_simp
    ring
  have hr : (1 + δ / (36 + 5 * δ)) * Z = (36 + 6 * δ) * Z / (36 + 5 * δ) := by
    field_simp
    ring
  rw [hl, hr, div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne'] at h
  nlinarith

private lemma szpiro_exponent_identity {δ : ℝ} (hδ : 0 < δ) :
    (36 + 5 * δ) / 6 * (1 + δ / (36 + 5 * δ)) = 6 + δ := by
  have hpos : 0 < 36 + 5 * δ := by positivity
  field_simp
  ring

private lemma log_abs_number_field_discr_nonneg_1 (F : Type) [Field F] [NumberField F] :
    0 ≤ log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

private lemma normalized_j_ne_zero_ne_one {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (h4 : W.c₄ ≠ 0) (abv_100 : W.c₆ ≠ 0) :
    jInv_1 W / 1728 ≠ 0 ∧ jInv_1 W / 1728 ≠ 1 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  refine ⟨div_ne_zero (div_ne_zero (pow_ne_zero 3 h4) hΔ) h1728, fun h => abv_100 ?_⟩
  rw [jInv_1, div_div, div_eq_one_iff_eq (mul_ne_zero hΔ h1728)] at h
  have hr := W.c_relation
  have h2 : W.c₆ ^ 2 = 0 := by linear_combination h + hr
  exact pow_eq_zero_iff (by norm_num) |>.mp h2

private lemma naive_curve_height_le_of_radical {F : Type} [Field F] [NumberField F] (hN : sharp_szpiro_condition)
    (W : WeierstrassCurve F) (hW : W.Δ ≠ 0) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c)
    (hx : ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ (1 + δ / (36 + 5 * δ)) * logarithmicRadical_1 x + c) :
    naiveCurveHeight_1 W ≤ (6 + δ) * (logTameCond_1 W + 9) + (36 + 5 * δ) / 6 * c := by
  have hB : -(1 + δ / (36 + 5 * δ)) * log 2 ≤ c := by
    have h0 : 0 ≤ (1 + δ / (36 + 5 * δ)) * log 2 :=
      mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    linarith
  apply le_of_rescaled_inequality hδ
  exact hN F W _ c hW (normalized_delta_pos hδ) (polynomial_bound_lt_exp hδ) hB fun h4 abv_100 =>
    hx _ (normalized_j_ne_zero_ne_one W hW h4 abv_100).1 (normalized_j_ne_zero_ne_one W hW h4 abv_100).2

private lemma curve_bound_of_uniformity (hN : sharp_szpiro_condition) (hU : Uniform_1) : szpiro_with_discriminant_error := by
  intro δ hδ d
  obtain ⟨A, hA⟩ := hU _ (normalized_delta_pos hδ) d
  refine ⟨9 * (6 + δ) + (36 + 5 * δ) / 6 * max A 0, fun F _ _ hd W hW => ?_⟩
  have hD := log_abs_number_field_discr_nonneg_1 F
  have hm : A ≤ max A 0 := le_max_left A 0
  have hm0 : 0 ≤ max A 0 := le_max_right A 0
  have hc : 0 ≤ max A 0 * (1 + log |(discr F : ℝ)|) := mul_nonneg hm0 (by linarith)
  have h := naive_curve_height_le_of_radical hN W hW hδ hc fun x hx0 hx1 => by
    have h1 := hA F hd x hx0 hx1
    have h2 : A * (1 + log |(discr F : ℝ)|) ≤ max A 0 * (1 + log |(discr F : ℝ)|) :=
      mul_le_mul_of_nonneg_right hm (by linarith)
    linarith
  have h_loc_102 : 9 * (6 + δ) ≤ 9 * (6 + δ) * (1 + log |(discr F : ℝ)|) := by nlinarith
  linarith

private lemma sharp_szpiro_of_uniformity (hN : sharp_szpiro_condition) (hU : abc_field_inequality) :
    szpiro_with_normalized_discriminant := by
  intro δ hδ d
  obtain ⟨C, hC⟩ := hU _ (normalized_delta_pos hδ) d
  refine ⟨9 * (6 + δ) + (36 + 5 * δ) / 6 * max C 0, fun F _ _ hd W hW => ?_⟩
  have hD : 0 ≤ log |(discr F : ℝ)| / d :=
    div_nonneg (log_abs_number_field_discr_nonneg_1 F) (Nat.cast_nonneg d)
  have hm : C ≤ max C 0 := le_max_left C 0
  have hm0 : 0 ≤ max C 0 := le_max_right C 0
  have he : 0 < 1 + δ / (36 + 5 * δ) := by positivity
  have hc : 0 ≤ (1 + δ / (36 + 5 * δ)) * (log |(discr F : ℝ)| / d) + max C 0 := by positivity
  have h := naive_curve_height_le_of_radical hN W hW hδ hc fun x hx0 hx1 => by
    have h1 := hC F hd x hx0 hx1
    rw [mul_add] at h1
    linarith
  have hk : (36 + 5 * δ) / 6 * ((1 + δ / (36 + 5 * δ)) * (log |(discr F : ℝ)| / d) + max C 0) =
      (6 + δ) * (log |(discr F : ℝ)| / d) + (36 + 5 * δ) / 6 * max C 0 := by
    rw [mul_add, ← mul_assoc, szpiro_exponent_identity hδ]
  rw [hk] at h
  linarith

private lemma sharp_szpiro_of_curve_bound (hF : sharp_szpiro_conjecture_for_two_cubics) (hS : szpiro_with_discriminant_error) :
    szpiro_ratio_log_tame_conductor_bound := by
  intro δ hδ d
  obtain ⟨A, hA⟩ := hS (12 * δ) (by positivity) d
  refine ⟨(max A 0 + log 1729) / 12, fun F _ _ hd W hW => ?_⟩
  have hD := log_abs_number_field_discr_nonneg_1 F
  have h1 := hF F W hW
  have h2 := hA F hd W hW
  have hl : 0 ≤ log (1729 : ℝ) := Real.log_nonneg (by norm_num)
  have h3 : A * (1 + log |(discr F : ℝ)|) ≤ max A 0 * (1 + log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_max_left A 0) (by linarith)
  have h4 : log 1729 ≤ log 1729 * (1 + log |(discr F : ℝ)|) := by nlinarith
  linarith

private lemma sharp_szpiro_of_field_reduction (hF : sharp_szpiro_conjecture_for_two_cubics) (hS : szpiro_with_normalized_discriminant) :
    sharp_szpiro_ratio_bound_fixed_degree := by
  intro δ hδ d
  obtain ⟨C, hC⟩ := hS (12 * δ) (by positivity) d
  refine ⟨(C + log 1729) / 12, fun F _ _ hd W hW => ?_⟩
  have h1 := hF F W hW
  have h2 := hC F hd W hW
  linarith

public theorem dedekind_weierstrass_condition_holds : szpiro_height_reductions_of_auxiliary_estimates := by
  intro hN hF
  refine ⟨fun hU => ?_, fun hU => ?_⟩
  · have hS := curve_bound_of_uniformity hN hU
    exact ⟨hS, sharp_szpiro_of_curve_bound hF hS⟩
  · have hS := sharp_szpiro_of_uniformity hN hU
    exact ⟨hS, sharp_szpiro_of_field_reduction hF hS⟩

end Corollaries_1
