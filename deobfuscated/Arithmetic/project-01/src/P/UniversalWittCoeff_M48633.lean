import P.ExistsChartForParameterFiber_M53904

open MvPolynomial

noncomputable section
namespace w_arith.witt_lift_polynomial_condition
open Ari_102.Pri_101.PolynomialElimination_2

section matrix_transform_support_weight_bound
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

omit [Fact p.Prime] in
private theorem universal_witt_coeff (l : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K l).coeff j = X ⟨(l, j), Nat.lt_succ_of_le hj⟩ := by
  simp [exists_universal_support_polynomial, exponent_vector, hj]

omit [Fact p.Prime] in
private theorem witt_condition_of_prime_power_weights (u : RelationTerm (exponent_vector 2 (m + 1)) → ℤ) (γ : ℤ)
    (hu : ∀ v : RelationTerm (exponent_vector 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) (l : Fin 2) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) γ m (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K l) := fun j hj => by
  rw [universal_witt_coeff p K m l hj]
  convert MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (R := K) u ⟨(l, j), Nat.lt_succ_of_le hj⟩ using 2
  exact (hu ⟨(l, j), Nat.lt_succ_of_le hj⟩).symm

omit [Fact p.Prime] in
private theorem support_polynomial_filtration (u : RelationTerm (exponent_vector 2 (m + 1)) → ℤ)
    (hu : ∀ v : RelationTerm (exponent_vector 2 (m + 1)), u v = v.1.2 * (p : ℤ) ^ v.1.2) (l : Fin 2) :
    MultivariatePolynomial_2.wit_102 (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u) 0 m (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K l) := fun j hj => by
  rw [universal_witt_coeff p K m l hj, zero_add]
  convert MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (R := K) u ⟨(l, j), Nat.lt_succ_of_le hj⟩ using 2
  exact (hu ⟨(l, j), Nat.lt_succ_of_le hj⟩).symm

private theorem coefficient_mem_weighted_filtration_1 (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (u : RelationTerm (exponent_vector 2 (m + 1)) → ℤ)
    (hu : ∀ v : RelationTerm (exponent_vector 2 (m + 1)),
      (MultivariatePolynomial_2.arithmeticAction_1 B' (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F (u v))
    (a : Mat_100 (exponent_vector 2 (m + 1))) :
    ∀ b ∈ (configuration_matrix_condition p K m B' (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight u a :=
  MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 (MultivariatePolynomial_2.Mri_100.eval_mem_complexity_filtration _ (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 u c) u _ _ _ (fun v _ => hu v)
    fun c hc => by rw [Finset.mem_singleton.1 (support_monomial_subset hc)])

private theorem witt_relation_term_bound_1 [CharP K p] (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (u : RelationTerm (exponent_vector 2 (m + 1)) → ℤ) (hu : ∀ v : RelationTerm (exponent_vector 2 (m + 1)), u v = v.1.2 * (p : ℤ) ^ v.1.2)
    (v : RelationTerm (exponent_vector 2 (m + 1))) :
    (MultivariatePolynomial_2.arithmeticAction_1 B' (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F (u v) := by
  have h := MultivariatePolynomial_2.wit_102.arithmeticAction_1 (S := Pol_101 K (exponent_vector 2 (m + 1))) (MultivariatePolynomial_2.monotone_weight_filtration u) (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 u c) B'
    (support_polynomial_filtration p K m u hu) v.1.1 v.1.2 (Nat.lt_succ_iff.mp v.2)
  rwa [zero_add, ← hu] at h

omit [Fact p.Prime] in
private theorem approximation_one_eq_weight (b : Mat_100 (exponent_vector 2 (m + 1))) :
    exists_ring_maps_with_nilpotent_images p b 0 + exists_ring_maps_with_nilpotent_images p b 1 = Finsupp.weight (fun v : RelationTerm (exponent_vector 2 (m + 1)) => p ^ v.1.2) b := by
  simp only [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rcases Fin.exists_fin_two.mp ⟨v.1.1, rfl⟩ with h | h <;> simp [h]

private theorem weight_neg_monomial_index {σ : Type*} (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← MultivariatePolynomial_2.weight_int_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

end matrix_transform_support_weight_bound

theorem witt_matrix_polynomial_system_condition : matrix_transform_support_weight_bound := by
  intro p _ K _ _ m B' a b hb
  have hle (u : RelationTerm (exponent_vector 2 (m + 1)) → ℤ) (γ : ℤ) (hu : ∀ v : RelationTerm (exponent_vector 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) :
      Finsupp.weight u b ≤ Finsupp.weight u a :=
    coefficient_mem_weighted_filtration_1 p K m B' u (fun v => by
      have h := MultivariatePolynomial_2.witt_coefficient_condition.arithmeticAction_1 (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 u c) B' (witt_condition_of_prime_power_weights p K m u γ hu) v.1.1 v.1.2
        (Nat.lt_succ_iff.mp v.2)
      rwa [← hu] at h) a b hb
  have height_linear_forms_le := hle (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) 1 fun v => by push_cast; ring
  have h_loc_3218 := hle (fun v => -((p ^ v.1.2 : ℕ) : ℤ)) (-1) fun v => by push_cast; ring
  rw [MultivariatePolynomial_2.weight_int_cast (w := fun v : RelationTerm (exponent_vector 2 (m + 1)) => p ^ v.1.2),
    MultivariatePolynomial_2.weight_int_cast (w := fun v : RelationTerm (exponent_vector 2 (m + 1)) => p ^ v.1.2)] at height_linear_forms_le
  rw [weight_neg_monomial_index, weight_neg_monomial_index] at h_loc_3218
  refine ⟨?_, ?_⟩
  · rw [approximation_one_eq_weight, approximation_one_eq_weight]
    omega
  · have hu (v : RelationTerm (exponent_vector 2 (m + 1))) :
        ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ) = v.1.2 * (p : ℤ) ^ v.1.2 := by push_cast; ring
    have h := coefficient_mem_weighted_filtration_1 p K m B' _ (witt_relation_term_bound_1 p K m B' _ hu) a b hb
    rw [MultivariatePolynomial_2.weight_int_cast, MultivariatePolynomial_2.weight_int_cast, Nat.cast_le] at h
    exact h

end w_arith.witt_lift_polynomial_condition
