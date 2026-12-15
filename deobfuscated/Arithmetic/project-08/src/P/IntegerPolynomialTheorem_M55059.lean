module
public import P.IntegerPolynomialBound_M99431

@[expose] public section

namespace Corollaries_1

open PowerSeries

private lemma factorial_multiple_pow_ne_zero (K : Type) [Field K] [CharZero K] (n : ℕ) :
    (((6 * (3 * n + 1).factorial : ℕ) : K) ^ (100 * n)) ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.mul_ne_zero (by norm_num) (Nat.factorial_ne_zero _)))

private lemma aeval_map_int_cast_rat (K : Type) [Field K] [CharZero K] (u : K) (Q : Polynomial ℤ) :
    Polynomial.aeval u (Q.map (Int.castRingHom ℚ)) = Polynomial.aeval u Q := by
  rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]

theorem integer_polynomial_theorem : integral_polynomial_property_2 := by
  intro hP hI j₀ hj
  obtain ⟨p, exists_weighted_homogeneous_monic_relation, hiff⟩ := hP j₀ hj
  have szp_100 : ∀ (K : Type) [Field K] [CharZero K] (u : K), u ≠ 0 →
      matrix_orbit_condition (j₀ : K) u (PowerSeries.mk fun n => Polynomial.aeval u (p n)) :=
    fun K _ _ u hu => (hiff K u _ hu).2 fun n => by rw [coeff_mk]
  choose Q hQ hQb using hI j₀ p hj exists_weighted_homogeneous_monic_relation szp_100
  refine ⟨Q, fun n => ⟨?_, hQb n⟩, ?_⟩
  · rw [← Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)),
      hQ n]
    exact (Polynomial.natDegree_smul_le _ _).trans (exists_weighted_homogeneous_monic_relation n)
  · intro K _ _ u φ hu
    rw [hiff K u φ hu]
    refine forall_congr' fun n => ?_
    rw [← aeval_map_int_cast_rat K u, hQ n, map_smul, Algebra.smul_def]
    simp only [map_pow, map_natCast]
    exact (mul_right_inj' (factorial_multiple_pow_ne_zero K n)).symm

end Corollaries_1
