import P.ContainsSpecialLinear_M70313
import P.CommuteOrBoundedCommonMultiple_M03498

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem intermediate_field_polynomial_condition_35 : intermediate_polynomial_condition_11 := by
  intro formHeight_1 contains_special_linear_2 L Ω K _ _ _ _ _ t x ht hx B hB D hD
  obtain ⟨hff, -, hfH, -, -⟩ := formHeight_1 L Ω K t x ht hx B hB
  have s1 : B D (exi_113 K t) = 0 := by rw [hB.symm]; exact hD
  have s2 : B (is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K)) (exi_113 K t) = 1 := by rw [hB.symm]; exact hfH
  have mul_vec_eq_zero_of_det_ne_zero : B D (is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K)) = B (is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K)) D := hB.symm _ _
  by_contra hn
  push Not at hn
  have hc1 : (0 : ℝ) < min 1 (B D D / (|B (is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K)) (is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K))| + 1)) :=
    lt_min one_pos (div_pos hn (by positivity))
  obtain ⟨de, h_ne_zero_609, h_le_7936⟩ := exists_rat_btwn hc1
  have has_matrix_derivative_at_ratio : (0 : ℝ) < de := h_ne_zero_609
  have exists_normalized_moment_derivative : (de : ℝ) ≤ 1 := (h_le_7936.trans_le (min_le_left _ _)).le
  have has_deriv_at_linear_mul_difference : (de : ℝ) < B D D / (|B (is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K)) (is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K))| + 1) :=
    h_le_7936.trans_le (min_le_right _ _)
  set a := B D D with ha
  set b := B (is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K)) D with hb
  set c := B (is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K)) (is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K)) with hc
  have hlo_173 : (de : ℝ) * (|c| + 1) < a := by rwa [lt_div_iff₀ (by positivity)] at has_deriv_at_linear_mul_difference
  have key : (de : ℝ) ^ 2 * c < a := by
    have h1 : (de : ℝ) ^ 2 * c ≤ de ^ 2 * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) (by positivity)
    have h2 : (de : ℝ) ^ 2 * |c| ≤ de * |c| := by
      have : (de : ℝ) ^ 2 ≤ de := by nlinarith
      exact mul_le_mul_of_nonneg_right this (abs_nonneg c)
    nlinarith [abs_nonneg c]
  have hint : b + de * c < a / (2 * de) + b + de * c / 2 := by
    have : de * c / 2 < a / (2 * de) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  obtain ⟨T, pol_110, polynomial_relation_iff⟩ := exists_rat_btwn hint
  have component_mul_projection_apply : ∀ E, B (D + de • is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K) - T • exi_113 K t) E =
      B D E + de * B (is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K)) E - T * B (exi_113 K t) E := fun E => by
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Rat.smul_def]
  have h_loc_12186 : ∀ E, B E (D + de • is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K) - T • exi_113 K t) =
      B E D + de * B E (is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K)) - T * B E (exi_113 K t) := fun E => by
    simp only [map_add, map_sub, map_smul, Rat.smul_def]
  have hfP : B (exi_113 K t) (D + de • is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K) - T • exi_113 K t) = de := by
    rw [h_loc_12186, hD, hfH, hff]; ring
  have h_le_6846 : B (is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K)) (D + de • is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K) - T • exi_113 K t) = b + de * c - T := by
    rw [h_loc_12186, s2]; ring
  have h_loc_18133 : B (D + de • is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K) - T • exi_113 K t) (D + de • is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K) - T • exi_113 K t) =
      a + 2 * de * b + de ^ 2 * c - 2 * de * T := by
    rw [component_mul_projection_apply, h_loc_12186, h_loc_12186, h_loc_12186, hff, hfH, s1, s2, mul_vec_eq_zero_of_det_ne_zero, hD]; ring
  have e2 : 2 * (de : ℝ) * (a / (2 * de) + b + de * c / 2) = a + 2 * de * b + de ^ 2 * c := by
    field_simp
  have hE := contains_special_linear_2 L Ω K t x ht hx B hB _ (by rw [h_loc_18133]; nlinarith) (by rw [hfP]; exact has_matrix_derivative_at_ratio)
  have := effective_form_bound_nonneg hB (pair_one_admissible x) hE
  rw [h_le_6846] at this
  linarith

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
