import P.WittCoeffZeroNeOfUnit_M07727

noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

omit [NumberField 𝔽] in
theorem prime_not_mem_ker_sq (P : Nat.Primes) (τ : 𝓞 𝔽 →+* witt_vector_ring P) :
    ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.exists_residue_specialization ⟨P, τ⟩) ^ 2 := by
  intro hP
  have is_unit_of_matrix_base_change : (RingHom.ker (Pair.exists_residue_specialization ⟨P, τ⟩)).map τ ≤ Ideal.span {((P : ℕ) : witt_vector_ring P)} := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, witt_vector_ring.mem_span_prime_iff]
    exact RingHom.mem_ker.mp hx
  have hsq : τ ((P : ℕ) : 𝓞 𝔽) ∈ Ideal.span {((P : ℕ) : witt_vector_ring P)} ^ 2 := by
    have h := Ideal.mem_map_of_mem τ hP
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono is_unit_of_matrix_base_change 2 h
  rw [map_natCast, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hsq
  obtain ⟨w, hw⟩ := hsq
  have hz : ((P : ℕ) : witt_vector_ring P).coeff 0 = 0 :=
    (witt_vector_ring.mem_span_prime_iff P _).mp (Ideal.mem_span_singleton_self _)
  have eva_108 : ((P : ℕ) : witt_vector_ring P) ≠ 0 :=
    WittVector.p_nonzero (P : ℕ) _
  have bounded_field_representation_one : ((P : ℕ) : witt_vector_ring P) * w = 1 := by
    refine (mul_left_cancel₀ eva_108 ?_).symm
    rw [mul_one, ← mul_assoc, ← sq]
    exact hw
  exact (witt_vector_ring.is_unit_iff_coeff_zero_ne_zero P _).mp (IsUnit.of_mul_eq_one _ bounded_field_representation_one) hz

end w_arith.AllDegreesForm_1
