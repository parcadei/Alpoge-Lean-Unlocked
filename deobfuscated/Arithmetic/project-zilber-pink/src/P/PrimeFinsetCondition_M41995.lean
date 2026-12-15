import P.FieldValuedPointCoordinateCondition_M08415

noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
open Ari_102.Pri_101.PolynomialElimination_2 Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents

theorem prime_finset_condition_10 : witt_relation_value_product_formula := by
  intro p _ ι _ dep c K _ _ A _ _ F D n h hc β ξ M hM
  have h1 : ∏ i ∈ Finset.range (D + (β.1.2 + 1)),
      witt_coordinate_eval_1 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (witt_component_transform p i ξ)) (n β i) =
      ∏ i ∈ Finset.range M, witt_coordinate_eval_1 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (witt_component_transform p i ξ)) (n β i) := by
    refine Finset.prod_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    have h0 : n β i ^ p ^ 0 = 0 := h.generator_pow_prime_pow_eq_zero β (by simp only [Finset.mem_range] at hi; omega)
    rw [pow_zero, pow_one] at h0
    rw [h0, witt_coordinate_eval_zero hc.zero]
  rw [← h1, Finset.prod_range_add, mul_right_comm, witt_relation_value, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  intro i _
  rw [map_neg]
  exact witt_eval_mul_neg hc (char_cast_eq_zero K) (h.nil β i) _

end w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
