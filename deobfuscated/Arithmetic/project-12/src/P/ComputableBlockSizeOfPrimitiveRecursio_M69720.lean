import P.ComputabilityCondition_M41728
import P.ComputableConstNat_M19983

namespace w_arith.E.MultiplicativeMajorantFamily
open w_arith w_arith.translated_modular_norm

theorem computability_condition_12 : effective_function_condition := fun _ _ s _ _ hm hk =>
  have cl := computable_finite_place_weight s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  computable_pow_mul_unit s Computable.fst (computable_height_degree_bound Computable.fst Computable.snd) cl (hm.comp cl) (hk.comp cl)

theorem computability_bound_1 : computable_predicate_condition := fun _ _ _ _ _ hc blo_104 hQ => computable_theta_inverse_matrix hc Computable.fst Computable.snd blo_104 hQ

theorem computable_block_size_of_primitive_recursion : computability_condition_2 := fun _ _ =>
  coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 32) (cartier_operator_pow_sub_pow (add_residue_representatives Computable.id (computable_const_nat 1)) (computable_const_nat 2)))
    (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 128) (cartier_operator_pow_sub_pow (add_residue_representatives Computable.id (computable_const_nat 2)) (computable_const_nat 2)))
      (cartier_operator_pow_sub_pow (add_residue_representatives Computable.id (computable_const_nat 2)) (computable_const_nat 5))) (coeff_mul_sub_extremes_mem (computable_const_nat 16) (cartier_operator_pow_sub_pow (add_residue_representatives Computable.id (computable_const_nat 2)) (computable_const_nat 5))))
      (coeff_mul_sub_extremes_mem (computable_const_nat 16) (cartier_operator_pow_sub_pow (add_residue_representatives Computable.id (computable_const_nat 1)) (computable_const_nat 3))))

theorem computability_condition_7 : computability_condition_13 := fun _ _ =>
  cartier_operator_pow_sub_pow (computable_const_nat 2) (cartier_operator_pow_sub_pow (computable_const_nat 2) (cartier_operator_pow_sub_pow (computable_const_nat 2) (add_residue_representatives Computable.id (computable_const_nat 4))))

theorem computable_arithmetic_condition : effective_enumeration_condition := fun _ _ =>
  coeff_mul_sub_extremes_mem (computable_const_nat 100) (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 100) (cartier_operator_pow_sub_pow (add_residue_representatives Computable.fst (computable_const_nat 1)) (computable_const_nat 3)))
    (coeff_mul_sub_extremes_mem (add_residue_representatives Computable.fst (computable_const_nat 1)) (cartier_operator_pow_sub_pow Computable.snd (computable_const_nat 4))))

end w_arith.E.MultiplicativeMajorantFamily
