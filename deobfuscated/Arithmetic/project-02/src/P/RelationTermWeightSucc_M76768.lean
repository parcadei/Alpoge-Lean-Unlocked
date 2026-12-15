import P.WeightedNormMulLe_M21367
import P.VojtaConjectureHolds_M69347
import P.LogarithmicRadicalNonneg_M31345

open scoped BigOperators
noncomputable section
namespace w_arith.Flat.One
open Ari_102 NumberField Module w_arith.AllDegreesForm_1 w_arith.ridout_form_condition w_arith.ridout_form_condition.ValuationOperatorBounds

namespace is_principal_ideal_condition

theorem card_admissible_polynomial_family (r : ℕ) : Fintype.card (AdmissiblePolynomialFamily r) = 3 * (r ^ 2 + 1) := by
  simp [AdmissiblePolynomialFamily, Fintype.card_prod, Fintype.card_option]

theorem card_seven_index_constraint (r : ℕ) : Fintype.card (SevenIndexConstraint r) = 2 + 9 * (r ^ 2 + 1) := by
  simp [SevenIndexConstraint, AdmissiblePolynomialFamily, Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  ring

theorem relation_term_weight_succ (t : ℕ) : relation_term_weight (t + 1) = 18 * (t + 2) := by
  unfold relation_term_weight marked_ideal_order
  ring

theorem tuple_height_degree_bound (t : ℕ) :
    order t ≤ arithmetic_degree_bound_4 (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t)) := by
  have hs : 0 < polynomial_size_bound_add_three 3 := by norm_num [polynomial_size_bound_add_three, polynomial_size_bound_8, add_four, polynomial_degree_growth_bound_1]
  have h : 1 ≤ polynomial_index_count (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t)) := by
    unfold polynomial_index_count translated_modular_norm.cross_ratios_in_subfield
    exact Nat.mul_pos (by positivity) (by omega)
  unfold order arithmetic_degree_bound_4
  exact Nat.le_mul_of_pos_right _ h

theorem count_le_residue_degree (t : ℕ) : count_1 t ≤ residue_degree_eq_finrank_of_surjective t := by
  have h1 := tuple_height_degree_bound t
  have h0 : 1 ≤ order t := by unfold order; omega
  have hm : 1 ≤ relation_term_weight t := by simp only [relation_term_weight, marked_ideal_order]; omega
  have hq : 1 ≤ relation_term_weight t ^ 2 := Nat.one_le_pow _ _ hm
  have he : 1 ≤ arithmetic_degree_bound_4 (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t)) := le_trans h0 h1
  have shifted_commutator_sandwich_eq_zero := Nat.mul_le_mul_left (relation_term_weight t ^ 2) he
  have mul_106 := Nat.mul_le_mul_right (arithmetic_degree_bound_4 (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t))) hq
  unfold count_1 residue_degree_eq_finrank_of_surjective
  apply max_le <;> nlinarith

theorem card_seven_index_constraint_le (t : ℕ) : Fintype.card (SevenIndexConstraint (relation_term_weight (t + 1))) ≤ count_1 (t + 1) := by
  rw [card_seven_index_constraint, relation_term_weight_succ]
  unfold count_1
  refine le_trans ?_ (le_max_left _ _)
  rw [relation_term_weight_succ]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

theorem card_admissible_family_le_count (t : ℕ) : Fintype.card (AdmissiblePolynomialFamily (relation_term_weight (t + 1))) ≤ count_1 (t + 1) := by
  rw [card_admissible_polynomial_family, relation_term_weight_succ]
  unfold count_1
  refine le_trans ?_ (le_max_left _ _)
  rw [relation_term_weight_succ]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

theorem card_admissible_family_mul_two_le_count (t : ℕ) :
    Fintype.card (AdmissiblePolynomialFamily (relation_term_weight (t + 1))) * (Fintype.card Unit + 1) ≤ count_1 (t + 1) := by
  rw [card_admissible_polynomial_family, Fintype.card_unit, relation_term_weight_succ]
  unfold count_1
  refine le_trans ?_ (le_max_left _ _)
  rw [relation_term_weight_succ]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

theorem height_bound_succ_eq_discriminant_expression (t : ℕ) (F : Type) [Field F] [NumberField F] :
    (tangent_minor_cross_identity (t + 1) : ℝ) * number_field_bound_1 (order (t + 1)) F =
      (weighted_norm_parameter_bound t : ℝ) * ((1 + Real.log (finrank ℚ F)) ^ 2 + log_discriminant F) := by
  simp only [number_field_bound_1, weighted_norm_parameter_bound]
  push_cast
  ring

theorem le_one_sub_inv_mul_of_mul_le (u N h : ℝ) (hu : 0 < u) (hN : (1 + 1 / u) * N ≤ h) : N ≤ (1 - 1 / (u + 1)) * h := by
  have hc : 0 ≤ 1 - 1 / (u + 1) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have e : (1 - 1 / (u + 1)) * ((1 + 1 / u) * N) = N := by
    field_simp
    ring
  calc N = (1 - 1 / (u + 1)) * ((1 + 1 / u) * N) := e.symm
    _ ≤ (1 - 1 / (u + 1)) * h := mul_le_mul_of_nonneg_left hN hc

end is_principal_ideal_condition

open is_principal_ideal_condition in
theorem principal_ideal_condition_1 : is_principal_ideal_condition := by
  intro hcov E C hE hC t F _ _ x hx0 hx1
  by_contra hlt
  push_neg at hlt
  have h_loc_21268 : Real.log |(discr F : ℝ)| / finrank ℚ F = log_discriminant F := rfl
  rw [h_loc_21268] at hlt
  push_cast at hlt
  set l : ℝ := 1 + Real.log (finrank ℚ F)
  set L : ℝ := log_discriminant F
  set D : ℝ := (weighted_norm_parameter_bound t : ℝ)
  set K : ℝ := (C t (residue_degree_eq_finrank_of_surjective (t + 1)) : ℝ)
  have hN := logarithmic_radical_nonneg x
  have hL : 0 ≤ L := log_discriminant_nonneg_3 F
  have hd : (1 : ℝ) ≤ l := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg h1]
  have hX : l ^ 2 ≤ l ^ E t := pow_le_pow_right₀ hd (hE t)
  have h_loc_24386 : 0 ≤ l ^ 2 := by positivity
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hu : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hs : 0 ≤ (1 + 1 / ((t : ℝ) + 1)) * AbcStatement_1.logarithmicRadical_1 x := mul_nonneg (by positivity) hN
  have hDL : 0 ≤ D * L := mul_nonneg hD0 hL
  have hDX : D * l ^ 2 ≤ D * l ^ E t := mul_le_mul_of_nonneg_left hX hD0
  have hKX : 0 ≤ K * l ^ E t := mul_nonneg hK0 (le_trans h_loc_24386 hX)
  have h_loc_6105 : AbcStatement_1.logarithmicRadical_1 x ≤ (1 - 1 / (((t + 1 : ℕ) : ℝ) + 1)) * AbcStatement_1.ht x := by
    push_cast
    exact le_one_sub_inv_mul_of_mul_le _ _ _ hu (by nlinarith)
  have hsize : (tangent_minor_cross_identity (t + 1) : ℝ) * number_field_bound_1 (order (t + 1)) F ≤ AbcStatement_1.ht x := by
    rw [height_bound_succ_eq_discriminant_expression]
    nlinarith
  obtain ⟨c, h_loc_17786, h_loc_17868, hgen⟩ := hcov F x (t + 1) hx0 hx1 hsize h_loc_6105
  have hθ := hC t F (SevenIndexConstraint (relation_term_weight (t + 1))) (AdmissiblePolynomialFamily (relation_term_weight (t + 1))) (AdmissiblePolynomialFamily (relation_term_weight (t + 1))) Unit (residue_degree_eq_finrank_of_surjective (t + 1)) c
    Sum.inl (card_seven_index_constraint_le t) (card_admissible_family_le_count t) (card_admissible_family_mul_two_le_count t) (count_le_residue_degree (t + 1)) h_loc_17868 hgen
  nlinarith

end w_arith.Flat.One
