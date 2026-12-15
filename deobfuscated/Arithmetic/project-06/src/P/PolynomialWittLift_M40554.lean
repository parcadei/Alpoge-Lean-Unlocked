import P.NumberFieldPolynomialProperty_M42872

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses.MultivariateElimination
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def polynomial_witt_lift (p : ℕ) [Fact p.Prime] (n : ℕ) (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) {d : ℕ}
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) : WittCoordinateLift p ι (Pol_101 K fun _ : Fin d => n) :=
  WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => n - dep l) fun l => eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : Fin d => n) K) (Ξ l)

def witt_lift_polynomial_family_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) (dep : ι → ℕ) (d n : ℕ)
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (z : Fin d → WittVector p K) (R : Pol_101 K dep), (∀ l, dep l ≤ n) →
    ev K (fun _ : Fin d => n) z (ev K dep (polynomial_witt_lift p n K dep Ξ) R) =
      ev K dep (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => n - dep l) fun l => eval z (Ξ l)) R

def witt_lift_polynomial_relation_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (d n e₀ : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (N : ℝ) (R : Pol_101 K dep), (∀ l, dep l ≤ n) →
    (∀ l, (Ξ l).totalDegree ≤ e₀) → R ∈ weight_filtration_1 p dep K 1 N →
    ev K dep (polynomial_witt_lift p n K dep Ξ) R ∈ weight_filtration_1 p (fun _ : Fin d => n) K 1 (e₀ * N)

def witt_lift_polynomial_degree_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (d n : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (y : Fin d → WittVector p K) (θ : ℝ) (R : Pol_101 K dep),
    (∀ l, dep l ≤ n) → R ∈ weight_filtration_submodule dep K (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => n - dep l) fun l => eval y (Ξ l)) 1 θ →
    ev K dep (polynomial_witt_lift p n K dep Ξ) R ∈ weight_filtration_submodule (fun _ : Fin d => n) K y 1 θ

end w_arith.AllDegreesForm_1.DifferentialHypotheses.MultivariateElimination
