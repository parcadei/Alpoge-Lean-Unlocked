module
public import P.ArithmeticProjectorCondition_M22359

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
  rw [hl, hr, div_le_iff₀ hpos] at h
  · rw [add_mul, div_mul_cancel₀ _ hpos.ne'] at h
    nlinarith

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

private lemma linear_error_bound {m : ℕ} {δ : ℝ} (hδ : δ = 1 / ((m : ℝ) + 1)) :
    1 / ((szpiroIndex_1 m : ℝ) + 1) = δ / (36 + 5 * δ) := by
  subst hδ
  unfold szpiroIndex_1
  push_cast
  field_simp
  ring

private lemma refined_linear_error_bound {m : ℕ} {δ : ℝ} (hδ : δ = 1 / ((m : ℝ) + 1)) :
    1 / ((szpiro_index_bound m : ℝ) + 1) = 12 * δ / (36 + 5 * (12 * δ)) := by
  subst hδ
  unfold szpiro_index_bound
  push_cast
  field_simp
  ring

private lemma inv_nat_succ_mem_unit_interval {m : ℕ} : 0 < 1 / ((m : ℝ) + 1) ∧ 1 / ((m : ℝ) + 1) ≤ 1 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith

private lemma log_ramanujan_le_eleven : log (1729 : ℝ) ≤ 11 := by
  have h2 : log (1729 : ℝ) ≤ log ((2 : ℝ) ^ 11) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h2
  have := Real.log_two_lt_d9
  push_cast at h2
  linarith

private lemma weierstrass_bound_of_approximate_solutions (hN : sharp_szpiro_condition) (A : ℕ → ℕ → ℕ)
    (hA : ∀ d t : ℕ, EtaleSolution d (1 / ((t : ℝ) + 1)) (A d t)) :
    szpiro_exponent_bound (szpiro_bound_of_binary_function A) := by
  intro d m F _ _ hd W hW
  obtain ⟨hδ, hδ1⟩ := inv_nat_succ_mem_unit_interval (m := m)
  set δ : ℝ := 1 / ((m : ℝ) + 1) with h_arg_13908
  set L : ℝ := log |(discr F : ℝ)| with hL
  have hD : 0 ≤ L := log_abs_number_field_discr_nonneg_1 F
  set a : ℝ := (A d (szpiroIndex_1 m) : ℝ) with ha
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hc : 0 ≤ a * (1 + L) := mul_nonneg ha0 (by linarith)
  have h := naive_curve_height_le_of_radical hN W hW hδ hc fun x hx0 hx1 => by
    have h1 := hA d (szpiroIndex_1 m) F hd x hx0 hx1
    rwa [linear_error_bound h_arg_13908] at h1
  have hk : (36 + 5 * δ) / 6 * (a * (1 + L)) ≤ 7 * (a * (1 + L)) :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  have h_loc_102 : (6 + δ) * 9 ≤ 84 * (1 + L) := by nlinarith
  unfold szpiro_bound_of_binary_function
  push_cast
  nlinarith

private lemma dedekind_bound_of_approximate_solutions (hN : sharp_szpiro_condition) (hF : sharp_szpiro_conjecture_for_two_cubics)
    (A : ℕ → ℕ → ℕ) (hA : ∀ d t : ℕ, EtaleSolution d (1 / ((t : ℝ) + 1)) (A d t)) :
    szpiro_two_parameter_bound (szpiro_auxiliary_bound A) := by
  intro d m F _ _ hd W hW
  obtain ⟨hδ, hδ1⟩ := inv_nat_succ_mem_unit_interval (m := m)
  set δ : ℝ := 1 / ((m : ℝ) + 1) with h_arg_13908
  set L : ℝ := log |(discr F : ℝ)| with hL
  have hD : 0 ≤ L := log_abs_number_field_discr_nonneg_1 F
  set a : ℝ := (A d (szpiro_index_bound m) : ℝ) with ha
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hc : 0 ≤ a * (1 + L) := mul_nonneg ha0 (by linarith)
  have h := naive_curve_height_le_of_radical hN W hW (by positivity : 0 < 12 * δ) hc fun x hx0 hx1 => by
    have h1 := hA d (szpiro_index_bound m) F hd x hx0 hx1
    rwa [refined_linear_error_bound h_arg_13908] at h1
  have hf := hF F W hW
  have hl := log_ramanujan_le_eleven
  have hk : (36 + 5 * (12 * δ)) / 6 * (a * (1 + L)) ≤ 16 * (a * (1 + L)) :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  have h_loc_102 : (6 + 12 * δ) * 9 + 11 ≤ 288 * (1 + L) := by nlinarith
  unfold szpiro_auxiliary_bound
  push_cast
  nlinarith

public theorem dedekind_weierstrass_arithmetic : szpiro_and_height_with_discriminant_error := by
  intro hN hF A hA
  exact ⟨weierstrass_bound_of_approximate_solutions hN A hA, dedekind_bound_of_approximate_solutions hN hF A hA⟩

end Corollaries_1
