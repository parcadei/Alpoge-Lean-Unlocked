import P.FinsuppWeightScale_M09440
import P.TruncateEqIffCoeffEq_M14500

namespace w_arith.witt_lift_polynomial_condition
open Ari_102.Pri_101.PolynomialElimination_2

section
variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem coeff_mem_weighted_filtration (g : ℕ → ℤ) {u : RelationTerm (exponent_vector 2 (m + 1)) → ℤ}
    (hu : ∀ v : RelationTerm (exponent_vector 2 (m + 1)), u v = g v.1.2) (l : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K l).coeff j ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F (g j) := by
  rw [MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (dep := exponent_vector 2 (m + 1)) (l := l) (Nat.lt_succ_of_le hj)]
  convert MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (R := K) u (MultivariatePolynomialTheory.relation_term_of_lt l j (Nat.lt_succ_of_le hj)) using 2
  exact (hu (MultivariatePolynomialTheory.relation_term_of_lt l j (Nat.lt_succ_of_le hj))).symm

private theorem relation_term_weight_formula [Fact p.Prime]
    (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (u : RelationTerm (exponent_vector 2 (m + 1)) → ℤ) (γ : ℤ)
    (hu : ∀ v : RelationTerm (exponent_vector 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) (v : RelationTerm (exponent_vector 2 (m + 1))) :
    (MultivariatePolynomial_2.arithmeticAction_1 B' (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F (u v) := by
  rw [hu v]
  exact MultivariatePolynomial_2.witt_coefficient_condition.arithmeticAction_1 (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 u c) B'
    (fun l j hj => coeff_mem_weighted_filtration (fun j => γ * (p : ℤ) ^ j) hu l hj) v.1.1 v.1.2
    (Nat.lt_succ_iff.mp v.2)

private theorem relation_term_weight_bound [Fact p.Prime] [CharP K p]
    (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (u : RelationTerm (exponent_vector 2 (m + 1)) → ℤ)
    (hu : ∀ v : RelationTerm (exponent_vector 2 (m + 1)), u v = v.1.2 * (p : ℤ) ^ v.1.2) (v : RelationTerm (exponent_vector 2 (m + 1))) :
    (MultivariatePolynomial_2.arithmeticAction_1 B' (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F (u v) := by
  have h := MultivariatePolynomial_2.wit_102.arithmeticAction_1 (S := Pol_101 K (exponent_vector 2 (m + 1))) (γ := 0) (MultivariatePolynomial_2.monotone_weight_filtration u)
    (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 u c) B'
    (fun l j hj => by simpa only [zero_add] using
      coeff_mem_weighted_filtration          (p := p) (fun j : ℕ => (j : ℤ) * (p : ℤ) ^ j) hu l hj) v.1.1 v.1.2
    (Nat.lt_succ_iff.mp v.2)
  rwa [zero_add, ← hu] at h

end

theorem witt_matrix_polynomial_system_condition : matrix_transform_support_weight_bound := by
  intro p _ K _ _ m B' a b hb
  have hle (u : RelationTerm (exponent_vector 2 (m + 1)) → ℤ) (γ : ℤ)
      (hu : ∀ v : RelationTerm (exponent_vector 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) :
      Finsupp.weight u b ≤ Finsupp.weight u a :=
    weighted_adjoint_span_bound (relation_term_weight_formula B' u γ hu) a b hb
  have height_linear_forms_le := hle (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) 1 fun v => by push_cast; ring
  have h_loc_3218 := hle (fun v => -1 * ((p ^ v.1.2 : ℕ) : ℤ)) (-1) fun v => by push_cast; ring
  rw [MultivariatePolynomial_2.weight_int_cast (w := fun v : RelationTerm (exponent_vector 2 (m + 1)) => p ^ v.1.2),
    MultivariatePolynomial_2.weight_int_cast (w := fun v : RelationTerm (exponent_vector 2 (m + 1)) => p ^ v.1.2)] at height_linear_forms_le
  rw [finsupp_weight_scale, finsupp_weight_scale] at h_loc_3218
  refine ⟨?_, ?_⟩
  · rw [weight_decomposition, weight_decomposition, PolynomialIdentities_1.wt, PolynomialIdentities_1.wt]
    omega
  · have hu (v : RelationTerm (exponent_vector 2 (m + 1))) :
        ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ) = v.1.2 * (p : ℤ) ^ v.1.2 := by push_cast; ring
    have h := weighted_adjoint_span_bound (relation_term_weight_bound B' _ hu) a b hb
    rwa [MultivariatePolynomial_2.weight_int_cast, MultivariatePolynomial_2.weight_int_cast, Nat.cast_le] at h

end w_arith.witt_lift_polynomial_condition
