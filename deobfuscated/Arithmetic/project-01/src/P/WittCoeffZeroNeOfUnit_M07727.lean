import P.DistLeOfRareResidueError_M67198

noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module Polynomial

private lemma witt_vector_ring.witt_coeff_zero_ne_of_unit (P : Nat.Primes) {x : witt_vector_ring P} (hx : IsUnit x) :
    x.coeff 0 ≠ 0 := by
  have h := (WittVector.constantCoeff : witt_vector_ring P →+* _).isUnit_map hx
  rw [WittVector.constantCoeff_apply] at h
  exact h.ne_zero

theorem witt_vector_ring.mem_span_prime_iff (P : Nat.Primes) (x : witt_vector_ring P) :
    x ∈ Ideal.span {((P : ℕ) : witt_vector_ring P)} ↔ x.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply,
      WittVector.coeff_p_zero, zero_mul]
  · intro hx
    by_cases h0 : x = 0
    · rw [h0]
      exact dvd_zero _
    obtain ⟨m, b, rfl⟩ := WittVector.exists_eq_pow_p_mul' x h0
    rcases m with - | m
    · rw [pow_zero, one_mul] at hx
      exact absurd hx (witt_vector_ring.witt_coeff_zero_ne_of_unit P b.isUnit)
    · rw [pow_succ, mul_comm _ ((P : ℕ) : witt_vector_ring P), mul_assoc]
      exact dvd_mul_right _ _

theorem witt_vector_ring.is_unit_iff_coeff_zero_ne_zero (P : Nat.Primes) (x : witt_vector_ring P) : IsUnit x ↔ x.coeff 0 ≠ 0 :=
  ⟨witt_vector_ring.witt_coeff_zero_ne_of_unit P, WittVector.isUnit_of_coeff_zero_ne_zero x⟩

theorem witt_vector_ring.witt_eq_zero_of_all_prime_powers_dvd (P : Nat.Primes) (x : witt_vector_ring P) (h : ∀ k : ℕ, ((P : ℕ) : witt_vector_ring P) ^ k ∣ x) :
    x = 0 := by
  by_contra h0
  obtain ⟨m, b, hb⟩ := WittVector.exists_eq_pow_p_mul' x h0
  have hp0 : ((P : ℕ) : witt_vector_ring P) ≠ 0 := WittVector.p_nonzero _ _
  have hdvd : ((P : ℕ) : witt_vector_ring P) ∣ (b : witt_vector_ring P) := by
    have := h (m + 1)
    rw [hb, pow_succ] at this
    exact (mul_dvd_mul_iff_left (pow_ne_zero m hp0)).mp this
  exact (WittVector.irreducible (P : ℕ)).not_isUnit (isUnit_of_dvd_unit hdvd b.isUnit)

end w_arith.AllDegreesForm_1
