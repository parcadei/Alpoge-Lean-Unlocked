import P.PrimeBlockHypotheses_M94776

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition (lifting_degree_bound theta_table_size geometric_stage_bound arithmetic_growth_bound_1 arithmetic_growth_bound)
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (semilinear_degree_transfer)

namespace weighted_ideal_estimate_1

theorem mem_weight_filtration_of_degree_le {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K] (f : MvPolynomial (SevenIndexConstraint r) K) {n : ℕ}
    (hf : f.totalDegree ≤ n) : disjoint_average_norm_dist_bounds p (block_index r m) K f ∈ weight_filtration_1 p (block_index r m) K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine mem_iff_support_weight_le.2 fun b hb => ?_
  rw [mem_weighted_polynomial_subspace_iff.1 (homogeneous_transform_mem (p := p) (fun _ => Nat.succ_pos m) (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem polynomial_average_bound {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K] {S : Submodule K (Pol_101 K (block_index r m))}
    {x f : MvPolynomial (SevenIndexConstraint r) K} {n : ℕ} (hx : disjoint_average_norm_dist_bounds p (block_index r m) K x ∈ S) (hf : f.totalDegree ≤ n) :
    disjoint_average_norm_dist_bounds p (block_index r m) K (x * f) ∈ S * weight_filtration_1 p (block_index r m) K 1 (n : ℝ) := by
  rw [map_mul]
  exact Submodule.mul_mem_mul hx (mem_weight_filtration_of_degree_le f hf)

theorem total_degree_mul_le_add_1 {σ K : Type} [Field K] {x y : MvPolynomial σ K} {m n : ℕ} (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem degree_bound_lower_estimates (q s l m κ r : ℕ) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    polynomial_stage_bound_1 q s l m κ 1 = 8 * arithmetic_growth_bound_1 q s l m κ ∧ 24 * arithmetic_growth_bound_1 q s l m κ ≤ theta_table_size 1 q r s l m κ / 2 := by
  refine ⟨by simp [polynomial_stage_bound_1, geometric_stage_bound], ?_⟩
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  unfold theta_table_size
  simp only [geometric_stage_bound]
  set T := arithmetic_growth_bound q m + ridout_form_condition.arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m
  set S := arithmetic_growth_bound_1 q s l m κ
  calc 24 * S * 2 ≤ 1 * (100 * (T + 64 * S)) := by omega
    _ ≤ q * r ^ 4 * (100 * (T + 64 * S)) := Nat.mul_le_mul_right _ hqr
    _ = _ := by ring

end weighted_ideal_estimate_1

open weighted_ideal_estimate_1 in
theorem weighted_ideal_estimate : weighted_ideal_estimate_1 := by
  intro lattice_period_condition_holds h_lt_325 q s l m κ r k hq hr hk p _ _ g₀ θ s₀ n₀ M hM h δ h0 hh hδ
  obtain ⟨hG, hN⟩ := degree_bound_lower_estimates q s l m κ r hq hr
  set padic_matrix_set_transform := PrimeLocalAnalysis.padic_matrix_set_transform p
  set relation_witness_weight := lifting_degree_bound q s l m with h_loc_18871
  set B := arithmetic_growth_bound_1 q s l m κ with hB
  set G := polynomial_stage_bound_1 q s l m κ 1
  set N := theta_table_size 1 q r s l m κ / 2
  set c := semilinear_degree_transfer p padic_matrix_set_transform m M
  have hc : c ≠ 0 := (hM.map (semilinear_degree_transfer p padic_matrix_set_transform m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := h_lt_325 padic_matrix_set_transform r h δ G c h0 hh hc
  set a := (X SevenIndexConstraint.auxiliary_variable_polynomial_transform : MvPolynomial (SevenIndexConstraint r) padic_matrix_set_transform)
  set u := (C c⁻¹ ^ G : MvPolynomial (SevenIndexConstraint r) padic_matrix_set_transform) with hu
  have hu1 : u * C c ^ G = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : a ^ (relation_witness_weight + δ) = a ^ relation_witness_weight * aeval ![a, X SevenIndexConstraint.exists_common_polynomial_denominator] h * (u * Q₁) + a ^ G * (u * a ^ relation_witness_weight * Q₂) +
      (X SevenIndexConstraint.left_index_constraint * a + X SevenIndexConstraint.right_index_constraint * X SevenIndexConstraint.exists_common_polynomial_denominator - C c) * (u * a ^ relation_witness_weight * Q₃) := by
    rw [pow_add]
    linear_combination (u * a ^ relation_witness_weight) * hE - (a ^ δ * a ^ relation_witness_weight) * hu1
  have hB1 : relation_witness_weight + κ + 1 ≤ B := by rw [h_loc_18871, hB, arithmetic_growth_bound_1]
  have val_151 : 1 ≤ k := by omega
  have h_loc_9115 : disjoint_average_norm_dist_bounds p (block_index r m) padic_matrix_set_transform (X SevenIndexConstraint.left_index_constraint * a + X SevenIndexConstraint.right_index_constraint * X SevenIndexConstraint.exists_common_polynomial_denominator - C c) ∈
      witt_relation_span p padic_matrix_set_transform r m k (witt_constraint_polynomials_1 p padic_matrix_set_transform r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M) := by
    have e : (X SevenIndexConstraint.left_index_constraint * a + X SevenIndexConstraint.right_index_constraint * X SevenIndexConstraint.exists_common_polynomial_denominator - C c : MvPolynomial (SevenIndexConstraint r) padic_matrix_set_transform) =
        map (semilinear_degree_transfer p padic_matrix_set_transform m) (witt_constraint_polynomials_1 p padic_matrix_set_transform r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M 4) := by
      simp [a, c, witt_constraint_polynomials_1, witt_lift_of_bivariate_polynomial]
    rw [e]
    exact lattice_period_condition_holds p padic_matrix_set_transform r m k _ 4 val_151
  have hu0 : u.totalDegree ≤ 0 := by rw [hu, ← map_pow, totalDegree_C]
  have haK : (a ^ relation_witness_weight).totalDegree ≤ relation_witness_weight := (totalDegree_X_pow _ _).le
  rw [key, map_add, map_add]
  refine add_mem (add_mem (polynomial_average_bound ?_ ?_) (polynomial_average_bound ?_ ?_)) (polynomial_average_bound ?_ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := total_degree_mul_le_add_1 hu0 h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow]
    exact Submodule.mem_span_singleton_self _
  · have := total_degree_mul_le_add_1 (total_degree_mul_le_add_1 hu0 haK) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right h_loc_9115)
  · have := total_degree_mul_le_add_1 (total_degree_mul_le_add_1 hu0 haK) h3
    omega

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
