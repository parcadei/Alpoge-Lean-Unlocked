import P.PrimeBlockHypotheses_M94776
import P.SubmoduleMulMono_M14841

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition (lifting_degree_bound arithmetic_growth_bound theta_table_size geometric_stage_bound arithmetic_growth_bound_1 arithmetic_degree_bound_4 recursive_weight_bound_1)
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (polynomial_system_vanishing_condition)

theorem prime_bound_of_polynomial_vanishing (h_loc_16911 : polynomial_system_vanishing_condition) (h_arg_10534 : polynomial_relation_condition_2) (h_loc_15041 : multivariate_degree_bound_3) (h_arg_5862 : mapped_polynomial_mem_witt_relation_span)
    (h_ne_79 : polynomial_relation_condition_7) (h_arg_11005 : polynomial_weight_filtration_estimate) (h_loc_22327 : bounded_degree_certificate) (h_loc_22189 : weighted_ideal_estimate_1)
    (h_loc_12608 : block_weight_filtration_membership) : exists_power_mem_weighted_poly_filtration := by
  intro q s l m κ r k hC hq hr hl hk p _ hp g₀ θ s₀ n₀ M hg hθ hs hn hM τ hτ
  have hX : 0 < 100 * 1 * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
  have hY : 0 < arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound 1 q s l m κ (1 + 1) := by
    unfold geometric_stage_bound arithmetic_growth_bound_1; positivity
  have hSB : theta_table_size 1 q r s l m κ =
      100 * 1 * q * r ^ 4 * (arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound 1 q s l m κ (1 + 1)) := rfl
  have rea_104 : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * 1 * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * 1 * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ geometric_stage_bound 1 q s l m κ (1 + 1) := by
      unfold geometric_stage_bound arithmetic_growth_bound_1
      have : 1 ≤ (8 * 1) ^ (1 + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound 1 q s l m κ (1 + 1)) hX
    omega
  obtain ⟨h, δ, log_height_linear_family, hhom, hδ, hmem⟩ := hC p (PrimeLocalAnalysis.padic_matrix_set_transform p) θ (r ^ 2) hθ rea_104 hκ
  refine ⟨lifting_degree_bound q s l m + δ, ?_⟩
  have h_le_515 : 2 * (theta_table_size 1 q r s l m κ / 2) ≤ k := by omega
  have h0 := h_arg_11005 h_loc_16911 h_arg_10534 h_loc_15041 h_arg_5862 h_ne_79 q s l m κ r k hq hr hl hk p hp g₀ θ s₀ n₀ M hg hθ hs hn hM h δ hhom hδ
    hmem τ hτ
  have h1 := h_loc_22189 h_arg_5862 h_loc_22327 q s l m κ r k hq hr hk p hp g₀ θ s₀ n₀ M hM h δ log_height_linear_family hhom hδ
  obtain ⟨h2, h3⟩ := h_loc_12608 q s l m κ r hq hr p (PrimeLocalAnalysis.padic_matrix_set_transform p) δ hδ τ hτ
  have key := w_arith.A.filtered_derivative_induction (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (n := m + 1) (k := k) (φ := Unit)
    (rr := fun i => eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : SevenIndexConstraint r => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p))
      (witt_lift_of_bivariate_polynomial r (arithmetic_growth_bound q m) (prime_polynomial_atlas g₀ θ) s₀ n₀ M i)) (τ := τ)
    (γ := recursive_weight_bound_1 1 q r s l m κ (τ ∘ seven_constraint_index r))
    (U := fun j _ => disjoint_average_norm_dist_bounds p _ _ (X (parameter_index_sequence r j)) ^ polynomial_stage_bound_1 q s l m κ j)
    (F := fun j => if j = 0 then
      disjoint_average_norm_dist_bounds p (block_index r m) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ lifting_degree_bound q s l m * aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] h)
      else disjoint_average_norm_dist_bounds p (block_index r m) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ (lifting_degree_bound q s l m + δ)))
    (d := 1) le_rfl h_le_515 ?_ ?_ ?_
  · exact key
  · exact h0
  · intro j hj f
    obtain rfl : j = 0 := by omega
    exact h1
  · intro j hj1 hj2
    obtain rfl : j = 1 := by omega
    exact ⟨w_arith.A.weight_filtration_mono_1 (by exact_mod_cast hk) h2, h3⟩

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
