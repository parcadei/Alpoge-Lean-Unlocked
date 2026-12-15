module
public import P.NumberFieldPolynomialBound_M22064

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Finset

private lemma prop_indicator_and (P Q : Prop) :
    prop_indicator (P ∧ Q) = prop_indicator P * prop_indicator Q := by
  unfold prop_indicator
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma filter_prime_pow_dvd_eq_map {p : ℕ} (hp : 1 ≤ p) {i M : ℕ} (h : i ≤ M) :
    {a ∈ range (p ^ M) | p ^ i ∣ a} =
      (range (p ^ (M - i))).map ⟨(p ^ i * ·), mul_right_injective₀ (pow_pos hp i).ne'⟩ := by
  have hpos : 0 < p ^ i := pow_pos hp i
  have hM : p ^ M = p ^ i * p ^ (M - i) := by rw [← pow_add, Nat.add_sub_cancel' h]
  ext a
  simp only [mem_filter, mem_range, mem_map, Function.Embedding.coeFn_mk, hM]
  constructor
  · rintro ⟨ha, c, rfl⟩
    exact ⟨c, (Nat.mul_lt_mul_left hpos).1 ha, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨(Nat.mul_lt_mul_left hpos).2 hc, dvd_mul_right _ _⟩

private lemma sum_indicator_prime_pow_dvd {p : ℕ} (hp : 1 ≤ p) {i M : ℕ} (h : i ≤ M) :
    ∑ a ∈ range (p ^ M), prop_indicator ((p : ℤ) ^ i ∣ (a : ℤ)) = (p : ℝ) ^ (M - i) := by
  classical
  simp only [prop_indicator, ← Nat.cast_pow, Int.natCast_dvd_natCast]
  rw [sum_boole, filter_prime_pow_dvd_eq_map hp h, card_map, card_range, Nat.cast_pow]

theorem prime_power_indicator_sum_formula : congruence_indicator_lattice_sum_formula := by
  intro p hp i j M hi hj
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [lattice_pair_sum, prime_pow_dvd_pair, prop_indicator_and]
  rw [← sum_mul_sum, sum_indicator_prime_pow_dvd hp hi, sum_indicator_prime_pow_dvd hp hj,
    Nat.cast_pow, div_eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hp0)) (pow_ne_zero _ hp0), one_mul,
    ← pow_add, ← pow_add, ← pow_mul]
  congr 1
  omega

end Corollaries_1.ConductorCount_1
