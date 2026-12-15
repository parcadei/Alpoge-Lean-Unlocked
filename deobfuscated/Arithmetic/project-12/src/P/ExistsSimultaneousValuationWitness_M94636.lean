import P.MapProductLeDegreeFiltration_M38354
import P.SeparatingFormFamily_M85440

noncomputable section

namespace w_arith.PlaneOctic_1

open NumberField IsDedekindDomain Height Module w_arith.LevelSeven_1 w_arith.LevelSeven_1.Field w_arith.BaseValGeom w_arith.ValueGroupArithmetic

namespace number_field_valuation_condition_holds_12

def F {K : Type} [Field K] (a b c e : K) : K := theta_quartic_addition_formula ((a - b) ^ 2 - 4 * (c * e)) (a * b) (c * e)

theorem four_term_expression_apply {K : Type} [Field K] (v : Fin 4 → K) : four_term_expression v = F (v 0) (v 1) (v 2) (v 3) := rfl

theorem four_term_identity {K : Type} [Field K] (u : Fin 4 → K) :
    four_term_expression (u ∘ conjugate_dual_list_criterion 0) = F (u 0) (u 1) (u 2) (u 3) := by
  simp [four_term_expression_apply, conjugate_dual_list_criterion, Function.comp_apply, Equiv.swap_apply_def]

theorem four_term_swap_middle {K : Type} [Field K] (u : Fin 4 → K) :
    four_term_expression (u ∘ conjugate_dual_list_criterion 1) = F (u 0) (u 2) (u 1) (u 3) := by
  simp [four_term_expression_apply, conjugate_dual_list_criterion, Function.comp_apply, Equiv.swap_apply_def]

theorem four_term_swap_outer {K : Type} [Field K] (u : Fin 4 → K) :
    four_term_expression (u ∘ conjugate_dual_list_criterion 2) = F (u 0) (u 3) (u 2) (u 1) := by
  simp [four_term_expression_apply, conjugate_dual_list_criterion, Function.comp_apply, Equiv.swap_apply_def]

theorem theta_bound_of_reduced_periods {K : Type} [Field K] (a b c e : K) (hs : a + b + c + e = 0) (h : F a b c e = 0) :
    F a b c e = 0 ∧ F b a c e = 0 ∧ F a b e c = 0 ∧ F b a e c = 0 ∧
      F c e a b = 0 ∧ F e c a b = 0 ∧ F c e b a = 0 ∧ F e c b a = 0 := by
  have hm : (c - e) ^ 2 - 4 * (a * b) = (a - b) ^ 2 - 4 * (c * e) := by
    linear_combination (c + e - a - b) * hs
  have hlo_119 : F c e a b = F a b c e := by
    unfold F; rw [hm]; unfold theta_quartic_addition_formula; ring
  have h1 : ∀ x y z w : K, F y x z w = F x y z w := by intro x y z w; unfold F; ring_nf
  have h2 : ∀ x y z w : K, F x y w z = F x y z w := by intro x y z w; unfold F; ring_nf
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; exact h
  · rw [h2]; exact h
  · rw [h1, h2]; exact h
  · rw [hlo_119]; exact h
  · rw [h1, hlo_119]; exact h
  · rw [h2, hlo_119]; exact h
  · rw [h1, h2, hlo_119]; exact h

theorem addition_formula_derivatives {K : Type} [Field K] (α A B C E : K) (hα : α ^ 4 = 2)
    (h1 : A ^ 2 + B ^ 2 = α * C * E) (h2 : C ^ 2 + E ^ 2 = α * A * B) :
    A ^ 8 + B ^ 8 + -C ^ 8 + -E ^ 8 = 0 ∧ F (A ^ 8) (B ^ 8) (-C ^ 8) (-E ^ 8) = 0 := by
  set β := α ^ 2 with h_arg_7427
  set P := A * B with hP
  set Q := C * E with hQ
  have hβ : β ^ 2 = 2 := by rw [h_arg_7427, ← pow_mul]; exact hα
  have s1 : (A ^ 2 + B ^ 2) ^ 2 = β * Q ^ 2 := by rw [h1, h_arg_7427, hQ]; ring
  have s2 : (C ^ 2 + E ^ 2) ^ 2 = β * P ^ 2 := by rw [h2, h_arg_7427, hP]; ring
  have hAB : A ^ 8 + B ^ 8 = 2 * P ^ 4 + 2 * Q ^ 4 - 4 * β * P ^ 2 * Q ^ 2 := by
    linear_combination ((A ^ 2 + B ^ 2) ^ 2 + β * Q ^ 2 - 4 * P ^ 2) * s1 + Q ^ 4 * hβ
  have hCE : C ^ 8 + E ^ 8 = 2 * P ^ 4 + 2 * Q ^ 4 - 4 * β * P ^ 2 * Q ^ 2 := by
    linear_combination ((C ^ 2 + E ^ 2) ^ 2 + β * P ^ 2 - 4 * Q ^ 2) * s2 + P ^ 4 * hβ
  refine ⟨by linear_combination hAB - hCE, ?_⟩
  have hm : (A ^ 8 - B ^ 8) ^ 2 - 4 * (-C ^ 8 * -E ^ 8)
      = 8 * P ^ 2 * Q ^ 2 * (5 * P ^ 2 * Q ^ 2 - 2 * β * (P ^ 4 + Q ^ 4)) := by
    linear_combination (A ^ 8 + B ^ 8 + (2 * P ^ 4 + 2 * Q ^ 4 - 4 * β * P ^ 2 * Q ^ 2)) * hAB
      + 16 * P ^ 4 * Q ^ 4 * hβ
  have hp : A ^ 8 * B ^ 8 = P ^ 8 := by rw [hP]; ring
  have ht : -C ^ 8 * -E ^ 8 = Q ^ 8 := by rw [hQ]; ring
  unfold F
  rw [hm, hp, ht]
  unfold theta_quartic_addition_formula
  linear_combination 65536 * P ^ 8 * Q ^ 8 * (P ^ 4 + Q ^ 4) ^ 2 * (P ^ 8 * β ^ 2 + 2 * P ^ 8
    - 10 * P ^ 6 * Q ^ 2 * β + 2 * P ^ 4 * Q ^ 4 * β ^ 2 + 21 * P ^ 4 * Q ^ 4
    - 10 * P ^ 2 * Q ^ 6 * β + Q ^ 8 * β ^ 2 + 2 * Q ^ 8) * hβ

theorem exists_simultaneous_valuation_witness {K : Type} [Field K] (u : Fin 4 → K) (i0 ist_101 ite_101 ite_102 : Fin 4) (hei_103 : i0 ≠ ist_101)
    (h_ne_143 : i0 ≠ ite_101) (h_loc_5483 : i0 ≠ ite_102) (h12 : ist_101 ≠ ite_101) (h13 : ist_101 ≠ ite_102) (h23 : ite_101 ≠ ite_102)
    (hs : u i0 + u ist_101 + u ite_101 + u ite_102 = 0) (hF : F (u i0) (u ist_101) (u ite_101) (u ite_102) = 0) :
    admissible_quadruple u := by
  obtain ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1, cubic_threshold_le, order_dvd_two_pow, mul_count_le_two_pow_succ, parameter_product_le_degree⟩ := theta_bound_of_reduced_periods _ _ _ _ hs hF
  fin_cases i0 <;> fin_cases ist_101 <;> fin_cases ite_101 <;> fin_cases ite_102 <;>
    simp only [ne_eq, not_true_eq_false] at hei_103 h_ne_143 h_loc_5483 h12 h13 h23 <;>
    first
    | (refine ⟨0, ?_⟩; rw [four_term_identity]; assumption)
    | (refine ⟨1, ?_⟩; rw [four_term_swap_middle]; assumption)
    | (refine ⟨2, ?_⟩; rw [four_term_swap_outer]; assumption)

end number_field_valuation_condition_holds_12

theorem number_field_valuation_condition_holds_12 : admissible_quadruple_of_field_tower := by
  intro K _ u h
  obtain ⟨σ, α, A, B, C, E, hα, h_loc_20418, h_loc_21539, h_loc_1703, h_loc_24171, h1, h2⟩ := h
  obtain ⟨hs, hF⟩ := number_field_valuation_condition_holds_12.addition_formula_derivatives α A B C E hα h1 h2
  have hC : -C ^ 8 = u (σ 2) := by rw [h_loc_1703]; ring
  have hE : -E ^ 8 = u (σ 3) := by rw [h_loc_24171]; ring
  rw [h_loc_20418, h_loc_21539, hC, hE] at hs hF
  exact number_field_valuation_condition_holds_12.exists_simultaneous_valuation_witness u _ _ _ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) hs hF

end w_arith.PlaneOctic_1
