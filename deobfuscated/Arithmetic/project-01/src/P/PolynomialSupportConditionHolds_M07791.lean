import P.PrimeBlockHypotheses_M94776
import P.MemBinaryPadicWeightFiltrationOfLe_M01844

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition (witt_polynomial_submodule lifting_degree_bound scaled_arithmetic_degree_difference polynomial_index_count number_field_size_bound_1 arithmetic_growth_bound theta_table_size recursive_weight_bound_1)
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (polynomial_complexity_bound_1)
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition.place_polynomial_vanishing_condition (mem_binary_padic_weight_filtration_of_le mem_mul_of_le_of_le mem_weight_filtration_mono_2 lifted_variable_mem_weight_filtration_one weight_filtration_estimate_1 degree_bound_lower_estimates)

private theorem recursive_weight_expansion (q r s l m κ : ℕ) (τ : SevenIndexConstraint r → ℝ) :
    recursive_weight_bound_1 1 q r s l m κ (τ ∘ seven_constraint_index r) 0 =
      (lifting_degree_bound q s l m + polynomial_index_count s l m) * family_evaluation q r τ - scaled_arithmetic_degree_difference r s l m * τ SevenIndexConstraint.beta := by
  simp only [recursive_weight_bound_1, w_arith.ridout_form_condition.family_evaluation, family_evaluation, Function.comp_apply, Nat.cast_one, one_mul]
  rfl

theorem polynomial_support_condition_holds_2 : polynomial_weight_filtration_estimate := by
  intro h_loc_16911 h_arg_10534 h_loc_15041 h_arg_5862 h_ne_79 q s l m κ r k hq hr hl hk p _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ hh hδ h_loc_16210 τ hτ
  obtain ⟨-, hS2, -⟩ := degree_bound_lower_estimates (d := 1) (s := s) (l := l) (m := m) (κ := κ) le_rfl hq hr
  obtain ⟨n, WittCoordinateLift, A, h1, h2⟩ := h_ne_79 h_loc_16911 h_arg_10534 h_loc_15041 h_arg_5862 q s l m κ r k hq hr hl hk p (PrimeLocalAnalysis.padic_matrix_set_transform p) g₀ θ s₀ n₀ M
    hg₀ hθ hs₀ hn₀ hM h δ hh hδ h_loc_16210
  have hc : 16 * polynomial_complexity_bound_1 q r s l m κ ≤ theta_table_size 1 q r s l m κ := by unfold polynomial_complexity_bound_1; omega
  have h_loc_24255 : (4 * polynomial_complexity_bound_1 q r s l m κ : ℝ) ≤ k := by exact_mod_cast (show 4 * polynomial_complexity_bound_1 q r s l m κ ≤ k by omega)
  have hN : (2 * polynomial_complexity_bound_1 q r s l m κ : ℝ) + scaled_arithmetic_degree_difference r s l m + κ ≤ ((theta_table_size 1 q r s l m κ / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * polynomial_complexity_bound_1 q r s l m κ + scaled_arithmetic_degree_difference r s l m + κ ≤ theta_table_size 1 q r s l m κ / 2 by omega)
  have h_loc_11712 : ∀ j, WittCoordinateLift j ∈ prime_block_hypotheses p q s l m κ r k g₀ θ s₀ n₀ M τ 1 := fun j => by
    obtain ⟨-, hd, h_diff_5, hlead⟩ := h2 j
    refine weight_filtration_estimate_1 (j := 0) (γ := recursive_weight_bound_1 1 q r s l m κ (τ ∘ seven_constraint_index r))
      (mem_binary_padic_weight_filtration_of_le hd (by linarith)) ?_ fun _ => mem_mul_of_le_of_le le_sup_left (mem_weight_filtration_mono_2 h_loc_24255) hlead
    rw [recursive_weight_expansion]
    exact h_diff_5 τ hτ
  have hy : disjoint_average_norm_dist_bounds p (block_index r m) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ lifting_degree_bound q s l m *
        aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] h) =
      idempotent_block_polynomial p (PrimeLocalAnalysis.padic_matrix_set_transform p) r m SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ lifting_degree_bound q s l m *
        disjoint_average_norm_dist_bounds p (block_index r m) (PrimeLocalAnalysis.padic_matrix_set_transform p) (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] h) := by
    rw [map_mul, map_pow]; rfl
  rw [hy, ← sub_add_cancel (_ * _)
    (∑ j, idempotent_block_polynomial p (PrimeLocalAnalysis.padic_matrix_set_transform p) r m SevenIndexConstraint.beta ^ scaled_arithmetic_degree_difference r s l m * WittCoordinateLift j * A j)]
  refine add_mem (mem_mul_of_le_of_le le_sup_right (mem_weight_filtration_mono_2 (by linarith)) h1) (Submodule.sum_mem _ fun j _ => ?_)
  rw [show idempotent_block_polynomial p (PrimeLocalAnalysis.padic_matrix_set_transform p) r m SevenIndexConstraint.beta ^ scaled_arithmetic_degree_difference r s l m * WittCoordinateLift j * A j =
    WittCoordinateLift j * (idempotent_block_polynomial p (PrimeLocalAnalysis.padic_matrix_set_transform p) r m SevenIndexConstraint.beta ^ scaled_arithmetic_degree_difference r s l m * A j) by ring]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_left (h_loc_11712 j))
    (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (lifted_variable_mem_weight_filtration_one m SevenIndexConstraint.beta) _) (h2 j).1) ?_)
  simp only [mul_one]
  linarith

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
