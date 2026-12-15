import P.TotalDegreePderivLeOfLeSucc_M02608

noncomputable section

namespace ExplicitBounds_1.multivariate_polynomial_hypothesis_3

open MvPolynomial MultivariatePolynomial_2

variable (p : ℕ)

section Twist

variable {R : Type} [CommRing R] {s m : ℕ}

private theorem prod_powers_eq_prod_block_weights (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) :
    (b.prod fun v k => (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) ^ k) =
      ∏ i, ξ i ^ Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b := by
  classical
  simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul,
    ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1
      (fun i _ hi => by simp [IntegralPolynomialModel.relation_coefficient, Ne.symm hi]) (by simp)]
  simp [IntegralPolynomialModel.relation_coefficient, ← pow_mul, mul_comm]

private theorem bind_scaled_monomial (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) (r : R) :
    aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) (monomial b r) =
      monomial b (r * ∏ i, ξ i ^ Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b) := by
  rw [aeval_monomial, monomial_eq, algebraMap_eq, C_mul, mul_assoc, ← prod_powers_eq_prod_block_weights]
  simp only [mul_pow, Finsupp.prod, map_prod, map_pow, Finset.prod_mul_distrib]

private theorem coeff_bind_scaled_variables (ξ : Fin s → R) (Q : IntegralPolynomialModel.polynomial_coordinate_ring R s m)
    (b : Fin s × Fin m →₀ ℕ) :
    (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q).coeff b =
      Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b := by
  classical
  conv_lhs => rw [Q.as_sum]
  simp only [map_sum, coeff_sum, bind_scaled_monomial, coeff_monomial, Finset.sum_ite_eq',
    mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, zero_mul]

private theorem eval_scaled_of_vanishing_filtration {A : Type} [CommRing A] (ξ coordinate_values : Fin s → R)
    (hξ : ∀ i, ξ i * coordinate_values i = 1) (f : R →+* A) (x : Fin s × Fin m → A)
    (Q : IntegralPolynomialModel.polynomial_coordinate_ring R s m) :
    eval₂ f (fun v => x v * f (coordinate_values v.1) ^ p ^ ((v.2 : ℕ) + 1))
        (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q) =
      eval₂ f x Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, aeval_X, eval₂_mul, hP, eval₂_mul, eval₂_C, eval₂_X, mul_left_comm (f _), map_pow,
      ← mul_pow, ← map_mul, hξ, map_one, one_pow, mul_one, eval₂_mul, eval₂_X]

private theorem filtration_degree_comparison {K : Type} [Field K] [Algebra K R] {H : ℕ}
    (Φ : IntegralPolynomialModel.MultiplicativeAlgebraFiltration_1 K R s H) {ξ coordinate_values : R} (hξ : ξ * coordinate_values = 1) (h₁ : ξ ∈ Φ.space 1) (h₂ :
        coordinate_values ∈ Φ.space 1)
    {N d e : ℕ} (hle : d ≤ N + e) (has_independent_restrictions : N ≤ d + e) : coordinate_values ^ N * ξ ^ d ∈ Φ.space e := by
  rcases le_total N d with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm coordinate_values, hξ, one_pow, one_mul]
    exact Φ.mono (by omega) (pow_mem_growth_filtration Φ h₁ k)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, mul_right_comm, ← mul_pow, mul_comm coordinate_values, hξ, one_pow, one_mul]
    exact Φ.mono (by omega) (pow_mem_growth_filtration Φ h₂ k)

end Twist

variable [Fact p.Prime]

def polynomial_coordinate_transform_1 {R : Type} [CommRing R] {s m : ℕ} (ξ coordinate_values : Fin s → R) (N : ℕ)
    (Q : IntegralPolynomialModel.polynomial_coordinate_ring R s m) : IntegralPolynomialModel.polynomial_coordinate_ring R s m :=
  C ((∏ i, coordinate_values i) ^ N) * aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q

omit [Fact p.Prime] in
private theorem scaled_coeff_eq_weighted_product {R : Type} [CommRing R] {s m : ℕ} (ξ coordinate_values : Fin s → R) (N : ℕ)
    (Q : IntegralPolynomialModel.polynomial_coordinate_ring R s m) (b : Fin s × Fin m →₀ ℕ) :
    (polynomial_coordinate_transform_1 p ξ coordinate_values N Q).coeff b =
      (∏ i, coordinate_values i) ^ N * (Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b) := by
  rw [polynomial_coordinate_transform_1, coeff_C_mul, coeff_bind_scaled_variables]

variable {p} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem filtered_unit_coordinates_bound {s H m l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : IntegralPolynomialModel.MultiplicativeAlgebraFiltration_1 K R s H) (ξ coordinate_values : Fin s → R) (Q : IntegralPolynomialModel.polynomial_coordinate_ring R s m)
    (hξ : ∀ i, ξ i * coordinate_values i = 1 ∧ ξ i ∈ Φ.space 1 ∧ coordinate_values i ∈ Φ.space 1)
    (h_loc_20222 : ∀ b ∈ Q.support, admissible_bidegree p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) :
    weighted_polynomial_relation_1 (IntegralPolynomialModel.prime_local_pole_data p) w₀ (polynomial_coordinate_transform_1 p ξ coordinate_values (l * p ^ m) Q) ∧
      (∀ b, (polynomial_coordinate_transform_1 p ξ coordinate_values (l * p ^ m) Q).coeff b ∈ Φ.space (D + s * c * p ^ m)) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (x : Fin s × Fin m → A), eval₂ f x Q =
        f (∏ i, ξ i) ^ (l * p ^ m) *
          eval₂ f (fun v => x v * f (coordinate_values v.1) ^ p ^ ((v.2 : ℕ) + 1))
            (polynomial_coordinate_transform_1 p ξ coordinate_values (l * p ^ m) Q) := by
  refine ⟨fun b hb => ?_, fun b => ?_, fun A _ f x => ?_⟩
  · rw [mem_support_iff, scaled_coeff_eq_weighted_product] at hb
    exact (h_loc_20222 b (mem_support_iff.mpr fun h => hb (by rw [h, zero_mul, mul_zero]))).2.1
  · rw [scaled_coeff_eq_weighted_product]
    by_cases hb : b ∈ Q.support
    · rw [← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
      refine Φ.mono (le_of_eq (by simp [mul_assoc])) (Φ.mul_mem (hD b)
        (product_mem_graded_space Φ Finset.univ _ (fun _ => c * p ^ m) fun i _ => ?_))
      have hi := abs_le.mp ((h_loc_20222 b hb).1 i)
      exact filtration_degree_comparison Φ (hξ i).1 (hξ i).2.1 (hξ i).2.2 (by zify; linarith)
        (by zify; linarith)
    · rw [notMem_support_iff.mp hb, zero_mul, mul_zero]
      exact (Φ.space _).zero_mem
  · rw [polynomial_coordinate_transform_1, eval₂_mul, eval₂_C, eval_scaled_of_vanishing_filtration p ξ coordinate_values (fun i => (hξ i).1), ← mul_assoc,
      map_pow, ← mul_pow, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ => (hξ i).1, map_one, one_pow, one_mul]

end ExplicitBounds_1.multivariate_polynomial_hypothesis_3
