import P.PolynomialComputability_M83964
import P.ComputableConstNat_M19983

namespace w_arith.D

section
variable {α : Type} [Primcodable α] {f g : α → ℕ}

private theorem combine_coordinate_families (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem primrec_factorial_1 : Primrec Nat.factorial :=
  (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem computable_factorial_comp (hf : Computable f) : Computable fun a => (f a).factorial :=
  primrec_factorial_1.to_comp.comp hf
end

private theorem computable_triple_fst : Computable fun q : ℕ × ℕ × ℕ => q.1 := Computable.fst
private theorem cross_ratio_height : Computable fun q : ℕ × ℕ × ℕ => q.2.1 := Computable.fst.comp Computable.snd
private theorem exists_bounded_annihilating_polynomials : Computable fun q : ℕ × ℕ × ℕ => q.2.2 := Computable.snd.comp Computable.snd

private theorem computable_cubic_degree_bound : Computable fun q : ℕ × ℕ × ℕ => degree_sum_le_cubic_bound q.1 q.2.1 := by
  unfold degree_sum_le_cubic_bound cross_ratios_in_subfield
  exact add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 8) computable_triple_fst) (cartier_operator_pow_sub_pow cross_ratio_height (computable_const_nat 2))) (add_residue_representatives (coeff_mul_sub_extremes_mem computable_triple_fst cross_ratio_height) (computable_const_nat 2)))
    (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) computable_triple_fst) (combine_coordinate_families cross_ratio_height (computable_const_nat 1)))

private theorem computable_auxiliary_degree_bound_1 : Computable fun q : ℕ × ℕ × ℕ => auxiliary_degree_bound_2 q.1 q.2.1 q.2.2 := by
  unfold auxiliary_degree_bound_2
  exact add_residue_representatives (coeff_mul_sub_extremes_mem (computable_factorial_comp cross_ratio_height) (cartier_operator_pow_sub_pow (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (add_residue_representatives cross_ratio_height (computable_const_nat 1)) (add_residue_representatives cross_ratio_height (computable_const_nat 2)))
    (cartier_operator_pow_sub_pow (add_residue_representatives (coeff_mul_sub_extremes_mem computable_triple_fst cross_ratio_height) (computable_const_nat 1)) (computable_const_nat 2))) (coeff_mul_sub_extremes_mem cross_ratio_height (add_residue_representatives cross_ratio_height (computable_const_nat 1))))) (coeff_mul_sub_extremes_mem cross_ratio_height (add_residue_representatives cross_ratio_height (computable_const_nat 1)))

private theorem computable_integer_height_bound : Computable fun q : ℕ × ℕ × ℕ => integer_height_bound q.1 q.2.1 q.2.2 := by
  unfold integer_height_bound
  exact add_residue_representatives exists_bounded_annihilating_polynomials (coeff_mul_sub_extremes_mem cross_ratio_height (coeff_mul_sub_extremes_mem computable_triple_fst (combine_coordinate_families cross_ratio_height (computable_const_nat 1))))

private theorem computable_integral_ring_bound : Computable fun q : ℕ × ℕ × ℕ => integral_ring_bound q.1 q.2.1 q.2.2 := by
  unfold integral_ring_bound
  exact coeff_mul_sub_extremes_mem (add_residue_representatives (coeff_mul_sub_extremes_mem computable_triple_fst cross_ratio_height) (computable_const_nat 2)) (add_residue_representatives (add_residue_representatives computable_integer_height_bound exists_bounded_annihilating_polynomials) (computable_const_nat 2))

private theorem computable_arithmetic_degree_bound_on_triples : Computable fun q : ℕ × ℕ × ℕ => scaled_pred_sum q.1 q.2.1 := by
  unfold scaled_pred_sum
  exact add_residue_representatives (coeff_mul_sub_extremes_mem cross_ratio_height (combine_coordinate_families (coeff_mul_sub_extremes_mem computable_triple_fst cross_ratio_height) (computable_const_nat 1))) (coeff_mul_sub_extremes_mem cross_ratio_height (coeff_mul_sub_extremes_mem computable_triple_fst (combine_coordinate_families cross_ratio_height (computable_const_nat 1))))

private theorem computable_degree_cutoff : Computable fun q : ℕ × ℕ × ℕ => degree_cutoff_2 q.1 q.2.1 := by
  unfold degree_cutoff_2
  exact coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 64) (cartier_operator_pow_sub_pow (add_residue_representatives cross_ratio_height (computable_const_nat 1)) (computable_const_nat 6))) (cartier_operator_pow_sub_pow (add_residue_representatives (coeff_mul_sub_extremes_mem computable_triple_fst cross_ratio_height) (computable_const_nat 1)) (computable_const_nat 4))

private theorem computable_coefficient_bound_on_triples : Computable fun q : ℕ × ℕ × ℕ => polynomial_coefficient_bound_5 q.1 q.2.1 := by
  unfold polynomial_coefficient_bound_5
  exact add_residue_representatives (coeff_mul_sub_extremes_mem (add_residue_representatives (combine_coordinate_families cross_ratio_height (computable_const_nat 1)) (computable_const_nat 1)) (add_residue_representatives (coeff_mul_sub_extremes_mem computable_triple_fst cross_ratio_height) (computable_const_nat 1)))
    (coeff_mul_sub_extremes_mem (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 2) cross_ratio_height) (computable_const_nat 1)) (add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) computable_triple_fst) cross_ratio_height) (computable_const_nat 1)))

private theorem computable_degree_growth_bound : Computable fun q : ℕ × ℕ × ℕ => degree_growth_bound_7 q.1 q.2.1 := by
  unfold degree_growth_bound_7
  exact add_residue_representatives (coeff_mul_sub_extremes_mem (add_residue_representatives (combine_coordinate_families cross_ratio_height (computable_const_nat 1)) (computable_const_nat 1)) (add_residue_representatives (coeff_mul_sub_extremes_mem computable_triple_fst cross_ratio_height) (computable_const_nat 1)))
    (coeff_mul_sub_extremes_mem (add_residue_representatives (combine_coordinate_families cross_ratio_height (computable_const_nat 1)) (computable_const_nat 1)) (add_residue_representatives (coeff_mul_sub_extremes_mem computable_triple_fst cross_ratio_height) (computable_const_nat 1)))

private theorem computable_polynomial_degree_bound_6 : Computable fun q : ℕ × ℕ × ℕ => logarithmic_degree_bound_parameter q.1 q.2.1 q.2.2 := by
  unfold logarithmic_degree_bound_parameter
  have h3 : Computable fun q : ℕ × ℕ × ℕ => (3 * q.2.1 + 1) * (3 * q.1 * q.2.1 + 1) :=
    coeff_mul_sub_extremes_mem (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 3) cross_ratio_height) (computable_const_nat 1)) (add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 3) computable_triple_fst) cross_ratio_height) (computable_const_nat 1))
  have h2 : Computable fun q : ℕ × ℕ × ℕ => (2 * q.2.1 + 1) * (2 * q.1 * q.2.1 + 1) :=
    coeff_mul_sub_extremes_mem (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 2) cross_ratio_height) (computable_const_nat 1)) (add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) computable_triple_fst) cross_ratio_height) (computable_const_nat 1))
  exact add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem exists_bounded_annihilating_polynomials (add_residue_representatives h3 computable_coefficient_bound_on_triples)) (add_residue_representatives (add_residue_representatives (add_residue_representatives computable_degree_cutoff h3) computable_coefficient_bound_on_triples) (computable_const_nat 3)))
    (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem exists_bounded_annihilating_polynomials (add_residue_representatives h2 computable_degree_growth_bound)) (add_residue_representatives (add_residue_representatives (add_residue_representatives computable_degree_cutoff h2) computable_degree_growth_bound) (computable_const_nat 3)))

theorem arithmetic_computability_condition_holds : arithmetic_computability_condition := by
  intro cartier_operator_of_perfect_field h_loc_4405
  have hr := computable_auxiliary_degree_bound_1
  have hm : Computable fun q : ℕ × ℕ × ℕ => derived_degree_bound auxiliary_degree_bound_2 q.1 q.2.1 q.2.2 := by
    unfold derived_degree_bound
    exact add_residue_representatives (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem hr (add_residue_representatives (add_residue_representatives (computable_const_nat 1) cross_ratio_height) computable_integral_ring_bound)) (computable_const_nat 1)) computable_integer_height_bound) computable_integral_ring_bound
  have h1 : Computable fun q : ℕ × ℕ × ℕ =>
      combine_ternary_degree_bounds (derived_degree_bound auxiliary_degree_bound_2) cartier_operator_of_perfect_field q.1 q.2.1 q.2.2 := by
    unfold combine_ternary_degree_bounds
    exact add_residue_representatives hm (coeff_mul_sub_extremes_mem h_loc_4405 (add_residue_representatives hm (computable_const_nat 1)))
  have hg : Computable fun q : ℕ × ℕ × ℕ => recursive_degree_estimate_1 auxiliary_degree_bound_2 q.1 q.2.1 q.2.2 := by
    unfold recursive_degree_estimate_1
    exact coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem exists_bounded_annihilating_polynomials (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 2) computable_arithmetic_degree_bound_on_triples) (computable_const_nat 2)))
      (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem hr (add_residue_representatives (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem computable_triple_fst cross_ratio_height) cross_ratio_height) computable_triple_fst) (computable_const_nat 6))) (coeff_mul_sub_extremes_mem (computable_const_nat 2) computable_arithmetic_degree_bound_on_triples)) (computable_const_nat 3))
  have h3 : Computable fun q : ℕ × ℕ × ℕ => combined_degree_bound_3 (recursive_degree_estimate_1 auxiliary_degree_bound_2) logarithmic_degree_bound_parameter q.1 q.2.1 q.2.2 := by
    unfold combined_degree_bound_3
    exact add_residue_representatives hg computable_polynomial_degree_bound_6
  have h5 : Computable fun q : ℕ × ℕ × ℕ => ternary_function_degree_bound auxiliary_degree_bound_2 q.1 q.2.1 q.2.2 := by
    unfold ternary_function_degree_bound
    exact coeff_mul_sub_extremes_mem exists_bounded_annihilating_polynomials (add_residue_representatives (add_residue_representatives (computable_const_nat 1) (coeff_mul_sub_extremes_mem (computable_const_nat 4) (coeff_mul_sub_extremes_mem cross_ratio_height (coeff_mul_sub_extremes_mem computable_triple_fst (combine_coordinate_families cross_ratio_height (computable_const_nat 1))))))
      (coeff_mul_sub_extremes_mem (computable_const_nat 2) (coeff_mul_sub_extremes_mem hr (add_residue_representatives cross_ratio_height (computable_const_nat 1)))))
  unfold prime_case_bound combined_polynomial_bound_1
  exact coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (add_residue_representatives h1 (computable_const_nat 1)) (add_residue_representatives (add_residue_representatives h3 h5) (computable_const_nat 1))) (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 4) computable_cubic_degree_bound) (computable_const_nat 4))

end w_arith.D
