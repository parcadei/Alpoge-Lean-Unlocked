import P.LiftWittPolynomials_M08444
import P.WittConditionOfPrimePowerWeights_M41495

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.E.finsupp_integer_weight_compatibility.PolynomialSubstitution_22

namespace has_polynomial_representation

theorem augmented_witt_coefficient_condition {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (m : ℕ)
    (c : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    MultivariatePolynomial_2.witt_coefficient_condition (augmented_atlas_filtration (ι := ι) (φ := Unit) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ) 0 m
      (WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : w_arith.E.finsupp_integer_weight_compatibility.augmented_variable_index ι Unit s => n)) c) := by
  have hk : ∀ x : PrimeLocalAnalysis.padic_matrix_set_transform p, algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (fun _ : w_arith.E.finsupp_integer_weight_compatibility.augmented_variable_index ι Unit s => n)) x ∈
      (augmented_atlas_filtration (ι := ι) (φ := Unit) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ).F 0 := by
    intro x
    change _ ∈ weightedHomogeneousSubmodule _ _ _
    rw [mem_weightedHomogeneousSubmodule, MvPolynomial.algebraMap_eq]
    exact isWeightedHomogeneous_C _ _
  exact MultivariatePolynomial_2.witt_coefficient_condition.algebraic_relation_of_cofinite_specializations hk c

end has_polynomial_representation

open has_polynomial_representation in
theorem has_polynomial_representation_holds : has_polynomial_representation := by
  intro ι κ _ _ n s k τ u p _ ρ E hE i j _
  apply weighted_membership_of_augmented_filtration
  have key : MultivariatePolynomial_2.witt_coefficient_condition (augmented_atlas_filtration (ι := ι) (φ := Unit) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ) (E i : ℤ) j
      (lift_witt_polynomials p n (relativeLogHeight_1 (s := s) n k τ E ρ u) (Sum.inl i)) := by
    simp only [lift_witt_polynomials, relativeLogHeight_1, weighted_homogenization]
    rw [← coe_eval₂Hom, map_sum]
    refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun a ha => ?_
    rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod]
    refine ((augmented_witt_coefficient_condition p n k τ j _).mul (witt_coefficient_condition_prod_pow _ _ _ (fun v => (w_arith.E.finsupp_integer_weight_compatibility.augmented_exponent n k τ v : ℤ))
      fun v _ => witt_condition_of_prime_power_weights p _ n k τ v j)).ideal_morphism_transport ?_
    rw [zero_add, augmented_exponent_sum_eq_weight, augmented_weight_bound (φ := Unit) (s := s) n k τ _ a (hE i a ha)]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
