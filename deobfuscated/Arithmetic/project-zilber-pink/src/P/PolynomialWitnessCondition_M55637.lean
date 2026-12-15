import P.ExistsPolynomialGlCurveOfNilpotent_M36243

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index base_or_paired_fiber_index aeval_sum_eq_zero_iff augmented_variable packing_parameter_bound_1 exists_integral_lift_of_integer trace_projected_ad_mul_ad diagonal_homeomorph level_operator_weight augmented_variable_weight transform_filtered_polynomial determinant_equations_of_special_linear polynomial_size_bound_of_real_parameter)

def polynomial_witness_condition : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_ring p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (exists_integral_lift_of_integer n k τ) a ≤ E i) ∧
      E i ≤ (n + 1) * k ^ 3) →
  ∀ (m : witt_vector_ring p) (z' : augmented_variable_index ι Unit s → witt_vector_ring p), m * z' aeval_sum_eq_zero_iff = 1 →
    witt_polynomial_weight_condition p n s (trace_projected_ad_mul_ad k) z' (relativeLogHeight_1 n k τ E ρ u) (block_coordinate_index_1 s) g (augmented_variable_weight_1 n k τ u) (transform_filtered_polynomial k γ) →
    witt_polynomial_weight_condition p n s k (fun l => m ^ exists_integral_lift_of_integer n k τ l * z' (Sum.inl l)) ρ u g τ γ

def multivariate_polynomial_hypothesis_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (q : ℕ), q.Coprime p → IsUnit ((q : ℕ) : witt_vector_ring p)

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
