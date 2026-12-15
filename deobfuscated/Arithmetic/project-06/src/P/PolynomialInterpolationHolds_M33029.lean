import P.NormKroneckerEqMul_M89961
import P.MemBinaryPadicWeightFiltrationOfLe_M60646
import P.BinaryWeightEqSum_M62534

noncomputable section
namespace w_arith.IntegralPoints_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2
open D

theorem polynomial_interpolation_holds : polynomial_interpolation_condition := by
  intro p hp K hK h_loc_8746 r m P A inverse_matrix_relations decode_assignment e n c k hm hr1 hP hA h_loc_1940 number_field_polynomial_4 hrel val_151 hk
  have hL := quadratic_variable_relation (p := p) (K := K) conjugate_correspondence_condition_holds (isHomogeneous_X K (1 : Fin 2))
    (by simp) (T := e) (n := n)
  obtain ⟨a, b, hη, ha, hb⟩ := hL
  simp only [aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero] at hη
  have hg := monomial_mem_weight_filtration_2 (p := p) m (e * 1 + n + 1)
  have h1 : (C m : Pol_101 K not_independent_of_single_generator) ^ p - (X (scalar_tower_polynomial_comparison 3 0) * X (scalar_tower_polynomial_comparison 0 0) + X (scalar_tower_polynomial_comparison 4 0) * X (scalar_tower_polynomial_comparison 2 0)) ^ p =
      (r 1).coeff 0 ^ p := by
    rw [hr1, sub_pow_char]
  have h2 := geom_sum₂_mul ((C m : Pol_101 K not_independent_of_single_generator) ^ p)
    ((X (scalar_tower_polynomial_comparison 3 0) * X (scalar_tower_polynomial_comparison 0 0) + X (scalar_tower_polynomial_comparison 4 0) * X (scalar_tower_polynomial_comparison 2 0)) ^ p) (e * 1 + n + 1)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (C m : Pol_101 K not_independent_of_single_generator) ^ (p * (e * 1 + n + 1)) =
      (X (scalar_tower_polynomial_comparison 3 0) * X (scalar_tower_polynomial_comparison 0 0) + X (scalar_tower_polynomial_comparison 4 0) * X (scalar_tower_polynomial_comparison 2 0)) ^ (p * (e * 1 + n + 1)) +
      (r 1).coeff 0 ^ p * ∑ i ∈ Finset.range (e * 1 + n + 1), ((C m : Pol_101 K not_independent_of_single_generator) ^ p) ^ i *
        ((X (scalar_tower_polynomial_comparison 3 0) * X (scalar_tower_polynomial_comparison 0 0) + X (scalar_tower_polynomial_comparison 4 0) * X (scalar_tower_polynomial_comparison 2 0)) ^ p) ^ (e * 1 + n + 1 - 1 - i) := by
    rw [pow_mul, pow_mul]
    linear_combination (-1 : Pol_101 K not_independent_of_single_generator) * h2 + (∑ i ∈ Finset.range (e * 1 + n + 1), ((C m : Pol_101 K not_independent_of_single_generator) ^ p) ^ i *
      ((X (scalar_tower_polynomial_comparison 3 0) * X (scalar_tower_polynomial_comparison 0 0) + X (scalar_tower_polynomial_comparison 4 0) * X (scalar_tower_polynomial_comparison 2 0)) ^ p) ^ (e * 1 + n + 1 - 1 - i)) * h1
  have local_valuation_transfer_of_variable_family := mul_eq_linear_combination parabolic_lie_automorphism_exp_of_nilpotent_ad hη hrel
  have hk' : 2 * ((n : ℝ) + 1 + ((e * 1 : ℕ) : ℝ)) + c ≤ k := by
    rw [mul_one]
    exact_mod_cast hk
  have hLr : ((e * 1 + n + 1 : ℕ) : ℝ) = ((e * 1 : ℕ) : ℝ) + n + 1 := by push_cast; ring
  have log_size_le : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
  have ht : (0 : ℝ) ≤ ((e * 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  obtain ⟨hw0, hw1⟩ := coeff_mem_associated_submodule r val_151 0
  have he := (coeff_mem_associated_submodule r val_151 1).1
  have hmem : (C m : Pol_101 K not_independent_of_single_generator) ^ (p * (e * 1 + n + 1)) * P ∈
      (Submodule.span K {disjoint_average_norm_dist_bounds p not_independent_of_single_generator K (X 0) ^ (n + 1)} ⊔ associated_submodule_2 p K 2 k r) * weight_filtration_1 p not_independent_of_single_generator K 1 k := by
    rw [local_valuation_transfer_of_variable_family]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
      refine add_mem (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 ha hA) ?_) (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hb hP) ?_) <;> linarith
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw0) (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 ha h_loc_1940) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw1) (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 ha number_field_polynomial_4) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right he) (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hg hP) (by linarith))
  have hu : (m ^ (p * (e * 1 + n + 1)))⁻¹ • ((C m : Pol_101 K not_independent_of_single_generator) ^ (p * (e * 1 + n + 1)) * P) = P := by
    rw [← C_mul', ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hm), map_one, one_mul]
  rw [← hu]
  exact Submodule.smul_mem _ _ hmem

end w_arith.IntegralPoints_1
