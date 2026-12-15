import P.PairedGeneratorFrames_M93603

noncomputable section

namespace ExplicitBounds_1.IntegralPolynomialModel

open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2

private def prime_exponent_vector (p : ℕ) {s m : ℕ} (v : Fin s × Fin m) : polynomial_index_type_4 s m →₀ ℕ :=
  Finsupp.single (Sum.inl (some v.1, v.2.succ)) 1 +
    Finsupp.single (Sum.inr v.1) (p ^ (v.2 + 1 : ℕ))

private def prime_monomial (p : ℕ) {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) :
    MvPolynomial (polynomial_index_type_4 s m) R :=
  X (Sum.inl (some v.1, v.2.succ)) * X (Sum.inr v.1) ^ p ^ (v.2 + 1 : ℕ)

private theorem relation_polynomial_eq_monomial (p : ℕ) {R : Type} [CommRing R] {s m : ℕ}
    (v : Fin s × Fin m) :
    (prime_monomial p v : MvPolynomial (polynomial_index_type_4 s m) R) =
      monomial (prime_exponent_vector p v) 1 := by
  simp [prime_monomial, prime_exponent_vector, X, monomial_pow, monomial_mul_monomial]

private theorem weight_relation_exponent (p : ℕ) {s m : ℕ} (v : Fin s × Fin m) :
    Finsupp.weight (indexed_monomial_value p) (prime_exponent_vector p v) = 2 * p ^ (v.2 + 1 : ℕ) := by
  simp [prime_exponent_vector, indexed_monomial_value, Finsupp.weight_single]
  ring

private theorem monomial_substitution_expansion (p : ℕ) {R : Type} [CommRing R] {s m : ℕ}
    (q : polynomial_coordinate_ring R s m) :
    bind₁ (prime_monomial p) q =
      ∑ b ∈ q.support, monomial (∑ v ∈ b.support, b v • prime_exponent_vector p v) (q.coeff b) := by
  conv_lhs => rw [q.as_sum]
  simp only [map_sum, bind₁_monomial, relation_polynomial_eq_monomial, monomial_pow, one_pow,
    ← monomial_sum_one, C_mul_monomial, mul_one]

theorem differential_exactness_criterion : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    matrix_action_of_polynomial_relation p K := by
  intro p _ K _ _ _ R _ _ s m W V q hq hW
  refine ⟨bind₁ (prime_monomial p) q, fun a => ?_, fun a ha => ?_, ?_⟩
  · rw [monomial_substitution_expansion, coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [coeff_monomial]
    split_ifs
    exacts [hq b, V.zero_mem]
  · rw [monomial_substitution_expansion] at ha
    obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
    rw [Finset.mem_singleton.mp (support_monomial_subset hab)]
    calc _ = ∑ v ∈ b.support, b v * (2 * p ^ (v.2 + 1 : ℕ)) := by
          simp [map_sum, map_nsmul, weight_relation_exponent]
      _ ≤ 2 * ∑ v ∈ b.support, b v * prime_local_pole_data p v := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v _ => ?_
          calc b v * (2 * p ^ (v.2 + 1 : ℕ)) = 2 * (b v * (1 * p ^ (v.2 + 1 : ℕ))) := by ring
            _ ≤ _ := by rw [prime_local_pole_data]; gcongr; omega
      _ ≤ 2 * W := by
          simpa [Finsupp.weight_apply, Finsupp.sum] using Nat.mul_le_mul_left 2 (hW b hb)
  · intro A _ _ f x u' u x' t hx' _ ht hxu
    have hcoeff : ∀ i, ∀ j ≤ m, (x i).coeff j = (u' i).coeff j := by simpa using hxu
    have hinv : ∀ i, x' i = t i := fun i => by
      have h := hx' i
      rw [hcoeff i 0 (Nat.zero_le m)] at h
      linear_combination t i * h - x' i * (by simpa using ht i : t i * (u' i).coeff 0 = 1)
    rw [pow_zero, one_mul, ← coe_eval₂Hom, ← coe_eval₂Hom, eval₂Hom_bind₁]
    congr 2
    funext v
    simp [prime_monomial, logValue_1, hinv, hcoeff v.1 (v.2 + 1) v.2.isLt]

end ExplicitBounds_1.IntegralPolynomialModel
