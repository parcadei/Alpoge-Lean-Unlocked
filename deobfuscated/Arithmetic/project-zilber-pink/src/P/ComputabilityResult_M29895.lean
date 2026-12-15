import P.TraceCondition_M42898
import P.PrimitiveRecursiveConditionHolds_M37572
import P.ComputableBlockSizeOfPrimitiveRecursio_M69720

namespace w_arith.E.MultiplicativeMajorantFamily
open w_arith w_arith.E w_arith.translated_modular_norm

theorem computability_result : uniform_bound_statement := by
  have hC := computability_condition_7 primitive_recursive_condition_holds primitive_recursion_condition_holds
  refine ⟨(cartier_operator_pow_sub_pow (computable_const_nat 2) (cartier_operator_pow_sub_pow (computable_const_nat 2) (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 100000) Computable.id) (computable_const_nat 100000)))).of_eq fun m => rfl,
    fun D P hD hP => ?_⟩
  have parabolic_lie_automorphism_iff_real : Computable (constantM_1 D P) :=
    (hP.comp (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) Computable.id) (hD.comp (coeff_mul_sub_extremes_mem (computable_const_nat 20) (cartier_operator_pow_sub_pow Computable.id (computable_const_nat 4)))))).of_eq
      fun k => rfl
  have h_loc_4405 : Computable (constantC_1 (constantM_1 D P)) := (coeff_mul_sub_extremes_mem (add_residue_representatives (parabolic_lie_automorphism_iff_real.comp hC) (computable_const_nat 1)) hC).of_eq fun k => rfl
  exact (cartier_operator_pow_sub_pow (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat (10 ^ 4)) (cartier_operator_pow_sub_pow Computable.id (computable_const_nat 8)))
    (add_residue_representatives (h_loc_4405.comp (coeff_mul_sub_extremes_mem (computable_const_nat 1000) (cartier_operator_pow_sub_pow Computable.id (computable_const_nat 8)))) (computable_const_nat 1))) (computable_const_nat 2)).of_eq fun k => rfl

end w_arith.E.MultiplicativeMajorantFamily
