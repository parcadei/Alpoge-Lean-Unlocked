import P.WittOperatorEval_M00535

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField ConstantTuple_1
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

def uniform_ternary_bound (B : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin d) (witt_vector_ring p)) (e₀ : ℕ)
      (T : Finset ι) (N θ θ' : ℝ) (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ weight_filtration_1 p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ weight_filtration_submodule dep (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => n - dep l) fun l => eval (fun i => ((ω i : ℤ) : witt_vector_ring p)) (Ξ l)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ' + θ)) →
      ∀ z : Fin d → witt_vector_ring p,
        Q ∈ weight_filtration_submodule dep (PrimeLocalAnalysis.padic_matrix_set_transform p) (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => n - dep l) fun l => eval z (Ξ l)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ'

abbrev number_field_polynomial_property : Prop := uniform_ternary_bound fueter_polya_parameter_bound

end w_arith.AllDegreesForm_1.DifferentialHypotheses
