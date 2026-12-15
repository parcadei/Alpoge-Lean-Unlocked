import P.TotalDegreeConstAndCoeffLe_M28530
import P.PrimitiveRecursiveConditionHolds_M37572

namespace w_arith.E.ValuationOperatorBounds
open w_arith w_arith.E.MultiplicativeMajorantFamily

theorem computable_paired_matrix_index (b : ℕ) : Computable (mul_pair_indexed_matrix_apply b) := by
  have height_ratio_le : Computable fun l : ℕ => (l + b + 1) / 2 :=
    Primrec.nat_div.to_comp.comp (add_residue_representatives (add_residue_representatives Computable.id (computable_const_nat b)) (computable_const_nat 1)) (computable_const_nat 2)
  exact (primitive_recursion_condition_holds ℕ _ _ (cartier_operator_pow_sub_pow (computable_const_nat 4) height_ratio_le) (computable_const_nat 1)).2.2.2.2

theorem computable_pow_mul_pow : Computable pow_mul_pow_mem := coeff_mul_sub_extremes_mem (add_residue_representatives Computable.id (computable_const_nat 1)) Computable.id

theorem computable_level_bound : Computable level_bound := computable_paired_matrix_index bounded_constant

theorem computable_natural_bound : Computable auxiliary_scale := by
  have hm := computable_level_bound
  have h1 : Computable fun l => 2 * level_bound l := coeff_mul_sub_extremes_mem (computable_const_nat 2) hm
  have h2 : Computable fun l => 2 * (8 * (level_bound l + 1) ^ 2 * (l + (isa_101 + 2))) :=
    coeff_mul_sub_extremes_mem (computable_const_nat 2) (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 8) (cartier_operator_pow_sub_pow (add_residue_representatives hm (computable_const_nat 1)) (computable_const_nat 2))) (add_residue_representatives Computable.id (computable_const_nat (isa_101 + 2))))
  exact computability_of_primrec ℕ pow_mul_pow_mem _ _ computable_pow_mul_pow h1 h2

theorem le_power_product_bound (N : ℕ) : N ≤ pow_mul_pow_mem N := Nat.le_mul_of_pos_left N (Nat.succ_pos N)

theorem le_core_size_bound (S N : ℕ) : N ≤ core_size_bound S N := by
  induction S generalizing N with
  | zero => exact le_rfl
  | succ S ih =>
    rw [core_size_bound, Function.iterate_succ_apply]
    exact (le_power_product_bound N).trans (ih _)

theorem core_size_bound_succ (S N : ℕ) : core_size_bound (S + 1) N = max N (core_size_bound S (pow_mul_pow_mem N)) := by
  rw [max_eq_right ((le_power_product_bound N).trans (le_core_size_bound _ _)), core_size_bound, core_size_bound, Function.iterate_succ_apply]

end w_arith.E.ValuationOperatorBounds
