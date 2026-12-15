import P.StableLiftOfFibreAndHigh_M81657
import P.ComputableConstNat_M19983
import P.PrimitiveRecursiveConditionHolds_M37572
import P.ComputableBlockSizeOfPrimitiveRecursio_M69720
import P.PrimitiveRecursiveBoundSpec_M68965

namespace ExplicitBounds_1.Curves_1

open w_arith w_arith.D w_arith.E

section
variable {α : Type} [Primcodable α]

private theorem com_103 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun x => f x - g x :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computable_bidegree_bound {a N : α → ℕ} (ha : Computable a)
    (hN : Computable N) : Computable fun x => bidegree_bound (a x) (N x) :=
  add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 8) ha) (cartier_operator_pow_sub_pow hN (computable_const_nat 2))) (add_residue_representatives (coeff_mul_sub_extremes_mem ha hN) (computable_const_nat 2)))
    (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) ha) (com_103 hN (computable_const_nat 1)))

theorem computable_polynomial_size_bound_2 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => polynomial_size_bound_by_degree (a x) (N x) (d x) :=
  coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) (add_residue_representatives hd (computable_const_nat 1))) (add_residue_representatives (add_residue_representatives (computable_bidegree_bound ha hN)
    (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 100) (cartier_operator_pow_sub_pow ha (computable_const_nat 2))) (cartier_operator_pow_sub_pow hN (computable_const_nat 4)))) (computable_const_nat 5))

theorem computable_auxiliary_bound_5 {B blockSize_1 : ℕ → ℕ} {continuous_dbar_norm_sq_sum : ℕ → ℕ → ℕ → ℕ}
    (hB : Computable B) (hO : Computable blockSize_1)
    (h_ne_zero_817 : Computable (fun q : ℕ × ℕ × ℕ => continuous_dbar_norm_sq_sum q.1 q.2.1 q.2.2))
    {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => chart_degree_bound B blockSize_1 continuous_dbar_norm_sq_sum (a x) (N x) (d x) := by
  have hs : Computable fun x => blockSize_1 (polynomial_size_bound_by_degree (a x) (N x) (d x)) :=
    hO.comp (computable_polynomial_size_bound_2 ha hN hd)
  have hb := hB.comp hs
  exact coeff_mul_sub_extremes_mem (h_ne_zero_817.comp (ha.pair (hN.pair hd)))
    (add_residue_representatives (add_residue_representatives hb (coeff_mul_sub_extremes_mem (add_residue_representatives hb (computable_const_nat 1)) hs)) (computable_const_nat 1))

private theorem computable_auxiliary_degree_bound {a N d : α → ℕ} (ha : Computable a)
    (hN : Computable N) :
    Computable fun x => auxiliary_degree_bound_2 (a x) (N x) (d x) :=
  coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) (cartier_operator_pow_sub_pow (add_residue_representatives hN (computable_const_nat 1)) (computable_const_nat 2))) (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem ha hN) hN) (computable_const_nat 1))

private theorem computable_integer_height_bound_1 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => integer_height_bound (a x) (N x) (d x) :=
  add_residue_representatives hd (coeff_mul_sub_extremes_mem hN (coeff_mul_sub_extremes_mem ha (com_103 hN (computable_const_nat 1))))

private theorem computable_integral_bound_2 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => integral_ring_bound (a x) (N x) (d x) :=
  coeff_mul_sub_extremes_mem (add_residue_representatives (coeff_mul_sub_extremes_mem ha hN) (computable_const_nat 2)) (add_residue_representatives (add_residue_representatives (computable_integer_height_bound_1 ha hN hd) hd) (computable_const_nat 2))

private theorem computable_number_field_bound_7 {a N : α → ℕ} (ha : Computable a)
    (hN : Computable N) :
    Computable fun x => scaled_pred_sum (a x) (N x) :=
  add_residue_representatives (coeff_mul_sub_extremes_mem hN (com_103 (coeff_mul_sub_extremes_mem ha hN) (computable_const_nat 1)))
    (coeff_mul_sub_extremes_mem hN (coeff_mul_sub_extremes_mem ha (com_103 hN (computable_const_nat 1))))

private theorem computable_polynomial_degree_bound_3 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => logarithmic_degree_bound_parameter (a x) (N x) (d x) := by
  have hS : Computable fun x => degree_cutoff_2 (a x) (N x) :=
    coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 64) (cartier_operator_pow_sub_pow (add_residue_representatives hN (computable_const_nat 1)) (computable_const_nat 6)))
      (cartier_operator_pow_sub_pow (add_residue_representatives (coeff_mul_sub_extremes_mem ha hN) (computable_const_nat 1)) (computable_const_nat 4))
  have hcols (k : ℕ) : Computable fun x => (k * N x + 1) * (k * a x * N x + 1) :=
    coeff_mul_sub_extremes_mem (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat k) hN) (computable_const_nat 1)) (add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat k) ha) hN) (computable_const_nat 1))
  have hN1 : Computable fun x => (N x - 1 + 1) * (a x * N x + 1) :=
    coeff_mul_sub_extremes_mem (add_residue_representatives (com_103 hN (computable_const_nat 1)) (computable_const_nat 1)) (add_residue_representatives (coeff_mul_sub_extremes_mem ha hN) (computable_const_nat 1))
  have hR : Computable fun x => independence_bound (a x) (N x) := add_residue_representatives hN1 (hcols 2)
  have hY : Computable fun x => paired_difference_degree_cutoff (a x) (N x) := add_residue_representatives hN1 hN1
  exact add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem hd (add_residue_representatives (hcols 3) hR)) (add_residue_representatives (add_residue_representatives (add_residue_representatives hS (hcols 3)) hR) (computable_const_nat 3)))
    (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem hd (add_residue_representatives (hcols 2) hY)) (add_residue_representatives (add_residue_representatives (add_residue_representatives hS (hcols 2)) hY) (computable_const_nat 3)))

end

private theorem computable_triple_projections : Computable (fun q : ℕ × ℕ × ℕ => q.1) ∧
    Computable (fun q : ℕ × ℕ × ℕ => q.2.1) ∧
    Computable (fun q : ℕ × ℕ × ℕ => q.2.2) :=
  ⟨.fst, .comp .fst .snd, .comp .snd .snd⟩

theorem computable_recursive_constant : Computable natural_parameter_bound_1 :=
  primrec_nat_bound.to_comp

theorem computable_perfect_field_bound (cartier_operator_of_perfect_field : ℕ → ℕ → ℕ → ℕ)
    (h_loc_4405 : Computable fun q : ℕ × ℕ × ℕ => cartier_operator_of_perfect_field q.1 q.2.1 q.2.2) :
    Computable fun q : ℕ × ℕ × ℕ => perfect_field_bound_transform cartier_operator_of_perfect_field q.1 q.2.1 q.2.2 := by
  obtain ⟨ha, hN, hd⟩ := computable_triple_projections
  have hr := computable_auxiliary_degree_bound (d := fun q : ℕ × ℕ × ℕ => q.2.2) ha hN
  have hm : Computable fun q : ℕ × ℕ × ℕ => derived_degree_bound auxiliary_degree_bound_2 q.1 q.2.1 q.2.2 :=
    add_residue_representatives (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem hr (add_residue_representatives (add_residue_representatives (computable_const_nat 1) hN) (computable_integral_bound_2 ha hN hd))) (computable_const_nat 1))
      (computable_integer_height_bound_1 ha hN hd)) (computable_integral_bound_2 ha hN hd)
  have hs := computable_number_field_bound_7 ha hN
  have hg : Computable fun q : ℕ × ℕ × ℕ => recursive_degree_estimate_1 auxiliary_degree_bound_2 q.1 q.2.1 q.2.2 :=
    coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem hd (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 2) hs) (computable_const_nat 2)))
      (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem hr (add_residue_representatives (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem ha hN) hN) ha) (computable_const_nat 6))) (coeff_mul_sub_extremes_mem (computable_const_nat 2) hs))
        (computable_const_nat 3))
  have hp : Computable fun q : ℕ × ℕ × ℕ => ternary_function_degree_bound auxiliary_degree_bound_2 q.1 q.2.1 q.2.2 :=
    coeff_mul_sub_extremes_mem hd (add_residue_representatives (add_residue_representatives (computable_const_nat 1) (coeff_mul_sub_extremes_mem (computable_const_nat 4) (coeff_mul_sub_extremes_mem hN (coeff_mul_sub_extremes_mem ha (com_103 hN (computable_const_nat 1))))))
      (coeff_mul_sub_extremes_mem (computable_const_nat 2) (coeff_mul_sub_extremes_mem hr (add_residue_representatives hN (computable_const_nat 1)))))
  exact coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (add_residue_representatives (add_residue_representatives hm (coeff_mul_sub_extremes_mem h_loc_4405 (add_residue_representatives hm (computable_const_nat 1)))) (computable_const_nat 1))
      (add_residue_representatives (add_residue_representatives (add_residue_representatives hg (computable_polynomial_degree_bound_3 ha hN hd)) hp) (computable_const_nat 1)))
    (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 4) (computable_bidegree_bound ha hN)) (computable_const_nat 4))

theorem arithmetic_computability_criterion : effective_mordell_sharp := by
  obtain ⟨ha, hN, hd⟩ := computable_triple_projections
  have h_loc_4405 : Computable fun q : ℕ × ℕ × ℕ => arithmetic_degree_bound q.1 q.2.1 q.2.2 :=
    coeff_mul_sub_extremes_mem (computable_const_nat 100) (cartier_operator_pow_sub_pow (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem ha hN) hd) (computable_const_nat 2)) (computable_const_nat 3))
  exact ⟨polynomial_degree_bound_11, computable_auxiliary_bound_5 computable_recursive_constant
    (MultiplicativeMajorantFamily.computable_block_size_of_primitive_recursion MultiplicativeMajorantFamily.primitive_recursive_condition_holds MultiplicativeMajorantFamily.primitive_recursion_condition_holds) (computable_perfect_field_bound _ h_loc_4405) ha hN hd,
    independent_sum_growth⟩

end ExplicitBounds_1.Curves_1
