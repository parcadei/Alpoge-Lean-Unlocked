import P.FiniteArithmeticCondition_M99754

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace finite_place_set_condition

theorem mem_unit_interval_iff_ceil_eq_1 {R j : ℕ} {a : ℝ} : a ∈ Set.Ioc ((R : ℝ) - j - 1) (R - j) ↔ ⌈a⌉ = (R : ℤ) - j := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  rfl

theorem masked_interval_indicator_formula (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) {p : A.F × A.F} (hp : E.uniform_polynomial_criterion p) (a : ℝ) :
    A.finrank_adjoin_le_card_of_galois_labels ((E.exi_113 p).step a) = ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons),
      (Set.Ioc ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j - 1) (E.arithmetic_compatibility_of_three_comparisons - j)).indicator
        (fun _ => A.finrank_adjoin_le_card_of_galois_labels ((E.map_111 (j + 1)).map (binary_monomial_row p (j + 1)))) a := by
  rw [E.step_eq_map_binary_monomial hp]
  simp only [Set.indicator_apply, mem_unit_interval_iff_ceil_eq_1]
  have hidx : E.exists_common_coordinate_indexing a = ((E.arithmetic_compatibility_of_three_comparisons : ℤ) - ⌈a⌉ + 1).toNat := rfl
  generalize E.exists_common_coordinate_indexing a = e at hidx ⊢
  by_cases h1 : (E.arithmetic_compatibility_of_three_comparisons : ℤ) < ⌈a⌉
  · obtain rfl : e = 0 := by omega
    rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), int_102.Sub.sub_eq_of_is_empty (E.map_111 0) ⊥, int_102.Sub.map_bot_1,
      A.degree_bound_of_coordinates_mem]
  by_cases h2 : ⌈a⌉ ≤ -(E.arithmetic_compatibility_of_three_comparisons : ℤ)
  · rw [Finset.sum_eq_zero fun j hj => ite_eq_right (by simp at hj; omega), E.binary_monomial_map_eq_top hp (by omega), A.degree_top_1]
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem j (by simp; omega) fun i _ hi => ite_eq_right (by omega), ite_eq_left (by omega)]

end finite_place_set_condition

open finite_place_set_condition in
theorem finite_place_set_spec : finite_place_set_condition := by
  intro A k E p hp
  rw [MaskedCoefficientBounds.D, funext (masked_interval_indicator_formula A E hp), integral_finsetSum _ fun j _ =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul]
  norm_num

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
