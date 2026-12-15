import P.CutOutInWeight_M09808
import P.ResidueCongrMul_M50120
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.Pair.FieldExtensionMeasures

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [IsCurveFunctionField k F]
  [IsCurveFunctionField k F']

theorem place_val_zero (hL : Bou_101) (P : Place_1 k F) : P.val (0 : F) = 0 := by
  have h := P.constant_mem_and_eval hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31 (0 : k)
  rwa [map_zero] at h

theorem val_eq_zero_of_order_ge_one (hL : Bou_101) (P : Place_1 k F) {a : F} (h : P.finrank_le_sum_local_contributions 1 a) :
    P.val a = 0 :=
  P.transfer_of_surjective_reindexing hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31 (by simpa using h)

theorem value_ne_zero_of_order_zero (hL : Bou_101) (P : Place_1 k F) {a : F} (ha : a ≠ 0)
    (h : P.valuation_pow_degree_le_of_total_degree_le a = 0) : P.val a ≠ 0 := by
  intro wed_100
  have h1 := P.sub_residue_mem_next hL.field_extension_condition_31 (Or.inr h.ge : P.finrank_le_sum_local_contributions 0 a)
  rw [wed_100, map_zero, sub_zero] at h1
  rcases h1 with h1 | h1
  · exact ha h1
  · omega

theorem order_ge_one_of_val_eq_zero (hL : Bou_101) (P : Place_1 k F) {a : F} (ha : P.finrank_le_sum_local_contributions 0 a)
    (h : P.val a = 0) : P.finrank_le_sum_local_contributions 1 a := by
  simpa [h] using P.sub_residue_mem_next hL.field_extension_condition_31 ha

theorem exists_integral_fraction_of_valuation_le_one (hL : Bou_101) (P : Place_1 k F) {a : F} (ha : P.finrank_le_sum_local_contributions 0 a) (c : k) :
    P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.residue_congr_mul hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31
    (P.constant_regular_at_place hL.field_algebra_condition c) ha, P.constant_mem_and_eval hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31]

theorem local_value_relation_pow (hL : Bou_101) (U : Submodule k (F × F')) (x : Place_1 k F) (y : Place_1 k F')
    (w : F') (a b : k) (hU : ∀ u ∈ U, x.finrank_le_sum_local_contributions 0 u.1 ∧ y.finrank_le_sum_local_contributions 0 (u.2 * w))
    (hab : ∀ u ∈ U, a * y.val (u.2 * w) = b * x.val u.1) (n : ℕ) :
    ∀ q ∈ U ^ n, x.finrank_le_sum_local_contributions 0 q.1 ∧ y.finrank_le_sum_local_contributions 0 (q.2 * w ^ n) ∧
      a ^ n * y.val (q.2 * w ^ n) = b ^ n * x.val q.1 := by
  have hM := hL.intermediate_field_polynomial_condition_holds_6
  have hA := hL.to_add_valuation_1
  have hC := hL.field_algebra_condition
  have hV := hL.field_extension_condition_31
  induction n with
  | zero =>
    intro q hq
    rw [pow_zero] at hq
    obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hq
    simp only [Prod.algebraMap_apply, pow_zero, mul_one, one_mul]
    refine ⟨x.constant_regular_at_place hC c, y.constant_regular_at_place hC c, ?_⟩
    rw [x.constant_mem_and_eval hM hA hC hV, y.constant_mem_and_eval hM hA hC hV]
  | succ n ih =>
    intro q hq
    rw [pow_succ] at hq
    refine Submodule.mul_induction_on hq (fun q hq u hu => ?_) (fun q r hq hr => ?_)
    · obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one, hq3⟩ := ih q hq
      obtain ⟨hu1, hu2⟩ := hU u hu
      have e2 : (q * u).2 * w ^ (n + 1) = q.2 * w ^ n * (u.2 * w) := by
        rw [Prod.snd_mul, pow_succ]; ring
      rw [e2, Prod.fst_mul]
      refine ⟨by simpa using x.place_bound_const_mul hM tangent_size_one_of_height_axioms hu1, by simpa using y.place_bound_const_mul hM rat_norm_inv_two_le_one hu2, ?_⟩
      rw [y.residue_congr_mul hM hA hC hV rat_norm_inv_two_le_one hu2, x.residue_congr_mul hM hA hC hV tangent_size_one_of_height_axioms hu1]
      calc a ^ (n + 1) * (y.val (q.2 * w ^ n) * y.val (u.2 * w))
          = (a ^ n * y.val (q.2 * w ^ n)) * (a * y.val (u.2 * w)) := by ring
        _ = (b ^ n * x.val q.1) * (b * x.val u.1) := by rw [hq3, hab u hu]
        _ = b ^ (n + 1) * (x.val q.1 * x.val u.1) := by ring
    · obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one, hq3⟩ := hq
      obtain ⟨hr1, rea_104, hlo_128⟩ := hr
      have e2 : (q + r).2 * w ^ (n + 1) = q.2 * w ^ (n + 1) + r.2 * w ^ (n + 1) := by
        rw [Prod.snd_add, add_mul]
      rw [e2, Prod.fst_add]
      refine ⟨hA k F x 0 _ _ tangent_size_one_of_height_axioms hr1, hA k F' y 0 _ _ rat_norm_inv_two_le_one rea_104, ?_⟩
      rw [y.has_value_at_add hM hA hC hV rat_norm_inv_two_le_one rea_104, x.has_value_at_add hM hA hC hV tangent_size_one_of_height_axioms hr1, mul_add, mul_add, hq3, hlo_128]

end w_arith.IntermediateFieldIndependence_2.Pair.FieldExtensionMeasures
