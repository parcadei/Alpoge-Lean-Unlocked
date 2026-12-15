import P.TruncatedCubicCoefficientLe_M46944

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.M
open PolynomialMethods PolynomialMethods.FiniteVariableFamily
variable [Sc]
section
variable {S : BoundedCoefficientFamily} {u v : ℕ → ℕ} {a i j : ℕ}
theorem h_arg_1049.exists_integral_regular_representation (x : has_normalized_inverse_data S (WeightedIrreducibilityBounds a) i) : has_normalized_inverse_data S (ModularBranchData (↑) fun _ : ℕ => a) i := has_normalized_inverse_data.normalized_inverse_modular_branch_1
theorem h_arg_1049.theta_polynomial_criterion (x : has_normalized_inverse_data S (ModularBranchData (↑) u) i) (y : has_normalized_inverse_data S (ModularBranchData (↑) v) j) : has_normalized_inverse_data S (ModularBranchData (↑) fun X => u X + v X) (Nat.add 1 (Nat.add i j)) := has_normalized_inverse_data.normalized_inverse_branch_add_1
theorem h_arg_1049.pm (x : has_normalized_inverse_data S (ModularBranchData (↑) u) i) (y : has_normalized_inverse_data S (ModularBranchData (↑) v) j) : has_normalized_inverse_data S (ModularBranchData (↑) fun X => u X * v X) (Nat.add 1 (Nat.add i j)) := has_normalized_inverse_data.normalized_inverse_branch_mul_1
theorem h_arg_1049.pp (x : has_normalized_inverse_data S (ModularBranchData (↑) u) i) (y : has_normalized_inverse_data S (WeightedIrreducibilityBounds a) j) : has_normalized_inverse_data S (ModularBranchData (↑) fun X => u X ^ a) (Nat.add 1 (Nat.add i j)) := has_normalized_inverse_data.normalized_inverse_branch_pow
theorem h_arg_1049.chart_linear_comp_eq_transition (x : has_normalized_inverse_data S (ModularBranchData (↑) u) i) : has_normalized_inverse_data S (bounded_predicate_family fun c => ∀ X, 2 ≤ X → u X ≤ X ^ c) i := has_normalized_inverse_data.normalized_inverse_growth_bound
theorem h_arg_1049.exi_101 (a : ℕ) (h : a ≤ 16 := by decide) : has_normalized_inverse_data S (WeightedIrreducibilityBounds a) 2 := .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds (16 : ℕ)) (fun _ e => h.trans e) (x := has_normalized_inverse_data.bounded_projection_nat_cast)
end
theorem finite_variable_determinant_bound (n r d c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation : ℕ) : FiniteVariableFamily.determinant_product_equations ((WeightedIrreducibilityBounds n).eve_100 ((WeightedIrreducibilityBounds r).eve_100 ((WeightedIrreducibilityBounds d).eve_100 ((WeightedIrreducibilityBounds c1).eve_100 ((WeightedIrreducibilityBounds c2).eve_100 ((WeightedIrreducibilityBounds curve_point_vanishing_of_fiber_hypotheses).eve_100 (WeightedIrreducibilityBounds integer_ring_criterion_of_saturation))))))) 999 WeightedIrreducibilityBounds
    fun c : ℕ => ∀ W : ℕ, 2 ≤ W → ((4 * (2 * ((2 * ((2 * n ^ 4 * (1 + integer_ring_criterion_of_saturation) ^ c1 * (16 * c1 * (W + W ^ d) ^ c2 + 2 + 16 * W) + 1) * (1 + integer_ring_criterion_of_saturation) ^ c1) + 1) ^ n) ^ n * W ^ integer_ring_criterion_of_saturation)) ^ (curve_point_vanishing_of_fiber_hypotheses * 4) *
      W ^ curve_point_vanishing_of_fiber_hypotheses + 1) * r ≤ W ^ c := by
  suffices h : ∀ R, n ≤ R → r ≤ R → d ≤ R → c1 ≤ R → c2 ≤ R → curve_point_vanishing_of_fiber_hypotheses ≤ R → integer_ring_criterion_of_saturation ≤ R → ∀ W : ℕ, 2 ≤ W → ((4 * (2 * ((2 * ((2 * n ^ 4 * (1 + integer_ring_criterion_of_saturation) ^ c1 * (16 * c1 * (W + W ^ d) ^ c2 + 2 + 16 * W) + 1) * (1 + integer_ring_criterion_of_saturation) ^ c1) + 1) ^ n) ^ n * W ^ integer_ring_criterion_of_saturation)) ^ (curve_point_vanishing_of_fiber_hypotheses * 4) *
      W ^ curve_point_vanishing_of_fiber_hypotheses + 1) * r ≤ W ^ complex_scalar_tuple_condition 999 R from
    .reindex_bounded_family ⟨_, h (n + r + d + c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩ fun R s =>
      ⟨_, le_refl (complex_scalar_tuple_condition 999 R), h R s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2⟩
  intro R hn hr hd h1 h2 h3 h4
  have i : has_normalized_inverse_data (WeightedIrreducibilityBounds R) (ModularBranchData (↑) fun X : ℕ => X) 2 := has_normalized_inverse_data.normalized_inverse_identity
  have x : ∀ {m}, m ≤ R → has_normalized_inverse_data (WeightedIrreducibilityBounds R) (WeightedIrreducibilityBounds m) 0 := fun l => ⟨fun _ e => l.trans e⟩
  have E := h_arg_1049.theta_polynomial_criterion (h_arg_1049.theta_polynomial_criterion (h_arg_1049.pm (h_arg_1049.pm (h_arg_1049.exists_integral_regular_representation (h_arg_1049.exi_101 16)) (h_arg_1049.exists_integral_regular_representation (x h1))) (h_arg_1049.pp (h_arg_1049.theta_polynomial_criterion i (h_arg_1049.pp i (x hd))) (x h2))) (h_arg_1049.exists_integral_regular_representation (h_arg_1049.exi_101 2))) (h_arg_1049.pm (h_arg_1049.exists_integral_regular_representation (h_arg_1049.exi_101 16)) i)
  have q := h_arg_1049.pp (h_arg_1049.theta_polynomial_criterion (h_arg_1049.exists_integral_regular_representation (h_arg_1049.exi_101 1)) (h_arg_1049.exists_integral_regular_representation (x h4))) (x h1)
  have Y := h_arg_1049.pm (h_arg_1049.pm (h_arg_1049.exists_integral_regular_representation (h_arg_1049.exi_101 2)) (h_arg_1049.pp (h_arg_1049.pp (h_arg_1049.theta_polynomial_criterion (h_arg_1049.pm (h_arg_1049.exists_integral_regular_representation (h_arg_1049.exi_101 2)) (h_arg_1049.pm (h_arg_1049.theta_polynomial_criterion (h_arg_1049.pm (h_arg_1049.pm (h_arg_1049.pm (h_arg_1049.exists_integral_regular_representation (h_arg_1049.exi_101 2)) (h_arg_1049.pp (h_arg_1049.exists_integral_regular_representation (x hn)) (h_arg_1049.exi_101 4))) q) E) (h_arg_1049.exists_integral_regular_representation (h_arg_1049.exi_101 1))) q))
    (h_arg_1049.exists_integral_regular_representation (h_arg_1049.exi_101 1))) (x hn)) (x hn))) (h_arg_1049.pp i (x h4))
  exact (h_arg_1049.chart_linear_comp_eq_transition (h_arg_1049.pm (h_arg_1049.theta_polynomial_criterion (h_arg_1049.pm (h_arg_1049.pp (h_arg_1049.pm (h_arg_1049.exists_integral_regular_representation (h_arg_1049.exi_101 4)) Y) (@has_normalized_inverse_data.mul _ _ _ _ _ _ (x h3) (h_arg_1049.exi_101 4))) (h_arg_1049.pp i (x h3))) (h_arg_1049.exists_integral_regular_representation (h_arg_1049.exi_101 1))) (h_arg_1049.exists_integral_regular_representation (x hr)))).le R le_rfl _
    (valuation_bound_mono_3 (by decide) le_rfl)
end finite_scale_index.polynomial_differentiation_condition_1.M
