import P.ConstantSizeC_M35199

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

def card_common_zeros_le_of_not_dvd : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], fueter_polya_parameter_bound d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : Pol_101 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ weight_filtration_1 p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ fueter_polya_parameter_bound d n M) →
        Q ∈ weight_filtration_submodule dep K (integer_witt_lift p K fun l => eval ω (Ξ l)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ weight_filtration_submodule dep K (integer_witt_lift p K fun l => eval z (Ξ l)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ'

def differential_extension_condition_2 : Prop := (∀ l l' M M', l ≤ l' → M ≤ M' → quadratic_update_recursive_bound l M ≤ quadratic_update_recursive_bound l' M') ∧
  ∀ l M, quadratic_update_recursive_bound l M ≤ (8 * M + 8) ^ (3 ^ l)

end w_arith.ConstantTuple_1
