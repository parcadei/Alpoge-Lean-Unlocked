import P.ComputabilityCondition_M13288
import P.ComputableConstNat_M19983

namespace w_arith.E.MultiplicativeMajorantFamily
open w_arith w_arith.translated_modular_norm

theorem computable_block_size_of_primitive_recursion : computability_condition_2 := fun _ _ =>
  coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 32) (cartier_operator_pow_sub_pow (add_residue_representatives Computable.id (computable_const_nat 1)) (computable_const_nat 2)))
    (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 128) (cartier_operator_pow_sub_pow (add_residue_representatives Computable.id (computable_const_nat 2)) (computable_const_nat 2)))
      (cartier_operator_pow_sub_pow (add_residue_representatives Computable.id (computable_const_nat 2)) (computable_const_nat 5)))
          (coeff_mul_sub_extremes_mem (computable_const_nat 16) (cartier_operator_pow_sub_pow (add_residue_representatives Computable.id (computable_const_nat 2)) (computable_const_nat 5))))
      (coeff_mul_sub_extremes_mem (computable_const_nat 16) (cartier_operator_pow_sub_pow (add_residue_representatives Computable.id (computable_const_nat 1)) (computable_const_nat 3))))

end w_arith.E.MultiplicativeMajorantFamily
