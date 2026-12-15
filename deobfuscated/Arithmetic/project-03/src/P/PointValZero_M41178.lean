module
public import P.ArithmeticDegreeCondition_M12419

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open w_arith.V

private lemma point_val_zero {L F : Type} [Field L] [Field F] (z : FieldValuedPoint L F) : z.val 0 = 0 := by
  rw [FieldValuedPoint.val, dite_eq_left z.A.zero_mem]
  exact map_zero z.φ

private lemma point_val_one {L F : Type} [Field L] [Field F] (z : FieldValuedPoint L F) : z.val 1 = 1 := by
  rw [FieldValuedPoint.val, dite_eq_left z.A.one_mem]
  exact map_one z.φ

private lemma point_val_mul_1 {L F : Type} [Field L] [Field F] (z : FieldValuedPoint L F) {a b : L} (ha : a ∈ z.A)
    (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [FieldValuedPoint.val, FieldValuedPoint.val, FieldValuedPoint.val, dite_eq_left ha, dite_eq_left hb,
    dite_eq_left (z.A.mul_mem ha hb), ← map_mul]
  rfl

private lemma val_inv_1 {L F : Type} [Field L] [Field F] (z : FieldValuedPoint L F) {a : L} (ha : a ∈ z.A)
    (hi : a⁻¹ ∈ z.A) : z.val a⁻¹ = (z.val a)⁻¹ := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero, point_val_zero, inv_zero]
  · have hmul : z.val a * z.val a⁻¹ = 1 := by
      rw [← point_val_mul_1 z ha hi, mul_inv_cancel₀ h0, point_val_one]
    exact eq_inv_of_mul_eq_one_right hmul

theorem finite_matrix_criterion_8 : arithmetic_degree_condition := by
  intro k L F M _ _ _ _ _ _ D Ξ z a hT hmem hA
  obtain ⟨r, hr, hD⟩ := hT
  let _ : LinearOrder M := LinearOrder.lift' r hr
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Matrix.of_apply, div_eq_mul_inv, div_eq_mul_inv,
      point_val_mul_1 z ((hA i).2.2 i) (hA i).2.1,
      val_inv_1 z (hA i).1 (hA i).2.1]
  · intro s i hlt
    have house_zero_2 : D s (a i) = 0 := (hD i (a i) (hmem i)).2 s hlt
    rw [Matrix.of_apply, house_zero_2, point_val_zero, zero_div]

end Corollaries_1.Curves_1
