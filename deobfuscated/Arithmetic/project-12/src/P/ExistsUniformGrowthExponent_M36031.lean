module
public import P.PullbackLinearOperator_M34589

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

def witt_coordinate_span_1 {ι κ : Type} (w : ℝ) (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) : Submodule K (AnalyticCoordinateData K n ι) :=
  (weighted_polynomial_subspace p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

def coordinate_witt_vector : WittVector p (AnalyticCoordinateData K n (α ⊕ β)) := witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p _ K (.inl a)) den

def extended_variable_polynomial : WittCoordinateLift p (α ⊕ β) (AnalyticCoordinateData K n (α ⊕ β)) :=
  Sum.elim 0 fun l => rel p K n den num l * -witt_vector_shift n (coordinate_witt_vector p K n den)

def exists_uniform_growth_exponent [Finite α] [Finite β] (t : ℕ) : AnalyticCoordinateData K n (α ⊕ β) →ₗ[K] AnalyticCoordinateData K n (α ⊕ β) :=
  ∑ I ∈ bou_104 p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((coordinate_witt_vector p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - relation_term_weight_2 p I)) *
      ev K _ (extended_variable_polynomial p K n den num) (monomial I 1)) ∘ₗ D p K I

end

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
