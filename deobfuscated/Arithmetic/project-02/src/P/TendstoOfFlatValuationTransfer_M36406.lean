import P.ExistsExponentialCountingParameters_M41348

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Inter

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

def is_real_valuation {F : Type} [Field F] (g : F → ℝ) : Prop := ∀ a a', a ≠ 0 → a' ≠ 0 → g (a * a') = g a + g a'

namespace is_real_valuation

variable {F : Type} [Field F] {g : F → ℝ} (h : is_real_valuation g)
include h

theorem tendsto_of_flat_valuation_transfer : g 1 = 0 := by simpa using h 1 1 one_ne_zero one_ne_zero

theorem exi_104 {a : F} (ha : a ≠ 0) : g a⁻¹ = -g a := by
  have := h a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, h.tendsto_of_flat_valuation_transfer] at this
  linarith

theorem hol_100 {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) : g (a / a') = g a - g a' := by
  rw [div_eq_mul_inv, h _ _ ha (inv_ne_zero ha'), h.exi_104 ha', sub_eq_add_neg]

theorem pow {a : F} (ha : a ≠ 0) (n : ℕ) : g (a ^ n) = n * g a := by
  induction n with
  | zero => simp [h.tendsto_of_flat_valuation_transfer]
  | succ n ih => rw [pow_succ, h _ _ (pow_ne_zero n ha) ha, ih]; push_cast; ring

theorem adjoin_zpow_and_map {a : F} (ha : a ≠ 0) (n : ℤ) : g (a ^ n) = n * g a := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp [h.pow ha]
  · simp [h.exi_104 (pow_ne_zero n ha), h.pow ha]

theorem witt_filtration_finset_prod {J : Type} (s : Finset J) (a : J → F) (ha : ∀ j ∈ s, a j ≠ 0) : g (∏ j ∈ s, a j) = ∑ j ∈ s, g (a j) := by
  induction s using Finset.induction_on with
  | empty => simp [h.tendsto_of_flat_valuation_transfer]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, h _ _ (ha j (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.2 fun i hi => ha i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => ha i (Finset.mem_insert_of_mem hi)]

end is_real_valuation

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem is_real_valuation_of_nnreal (w : Valuation F ℝ≥0) : is_real_valuation fun a => eta_100 (w a) := fun a a' ha ha' => by
  simp only [map_mul]
  exact val_131 ((map_ne_zero w).2 ha) ((map_ne_zero w).2 ha')

def lead (b : Valuation Ω ℝ≥0) (x : Place_1 Ω F) (a : F) : ℝ := eta_100 (b (x.val (a / x.exists_bounded_homogeneous_reduction ^ x.valuation_pow_degree_le_of_total_degree_le a)))

theorem lead_of_exponent_zero (b : Valuation Ω ℝ≥0) {x : Place_1 Ω F} {a : F} (h : x.valuation_pow_degree_le_of_total_degree_le a = 0) :
    lead b x a = eta_100 (b (x.val a)) := by simp [lead, h]

variable [IsCurveFunctionField Ω F]

theorem normalized_element_order_zero_and_val_ne_zero (hC : Bou_101) (x : Place_1 Ω F) {a : F} (ha : a ≠ 0) :
    a / x.exists_bounded_homogeneous_reduction ^ x.valuation_pow_degree_le_of_total_degree_le a ≠ 0 ∧ x.valuation_pow_degree_le_of_total_degree_le (a / x.exists_bounded_homogeneous_reduction ^ x.valuation_pow_degree_le_of_total_degree_le a) = 0 ∧ x.val (a / x.exists_bounded_homogeneous_reduction ^ x.valuation_pow_degree_le_of_total_degree_le a) ≠ 0 := by
  have hp := x.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
  have h1 : a / x.exists_bounded_homogeneous_reduction ^ x.valuation_pow_degree_le_of_total_degree_le a ≠ 0 := div_ne_zero ha (zpow_ne_zero _ hp)
  have h2 : x.valuation_pow_degree_le_of_total_degree_le (a / x.exists_bounded_homogeneous_reduction ^ x.valuation_pow_degree_le_of_total_degree_le a) = 0 := by
    rw [x.ord_div hC.intermediate_field_polynomial_condition_holds_6 ha (zpow_ne_zero _ hp), x.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 hp, x.rec_101 hC.algebraic_extension_condition_3]
    ring
  exact ⟨h1, h2, (x.value_ne_zero_iff_order_eq_zero hC h1 (Or.inr h2.ge)).2 h2⟩

theorem lead_is_real_valuation (hC : Bou_101) (b : Valuation Ω ℝ≥0) (x : Place_1 Ω F) : is_real_valuation (lead b x) := fun a a' ha ha' => by
  obtain ⟨-, h2, h3⟩ := normalized_element_order_zero_and_val_ne_zero hC x ha
  obtain ⟨-, h2', h_loc_24669⟩ := normalized_element_order_zero_and_val_ne_zero hC x ha'
  have hp := x.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
  unfold lead
  rw [hC.intermediate_field_polynomial_condition_holds_6 Ω F x a a' ha ha', zpow_add₀ hp, mul_div_mul_comm,
    x.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (Or.inr h2.ge) (Or.inr h2'.ge), map_mul]
  exact val_131 ((map_ne_zero b).2 h3) ((map_ne_zero b).2 h_loc_24669)

end w_arith.ValuedFieldExtensions_5.Inter
