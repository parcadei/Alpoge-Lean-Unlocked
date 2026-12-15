import P.Value_M93817

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.MarkedSubalgebraFamily
open NumberField IsDedekindDomain

namespace NumberFieldLocalization

variable {L : Type} [Field L] [NumberField L]

theorem valuation_exponent_mul (w : IntegralPolynomialModel.number_field_prime_space L) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    IntegralPolynomialModel.submodule_exponent w (a * b) =
    IntegralPolynomialModel.submodule_exponent w a + IntegralPolynomialModel.submodule_exponent w b := by
  unfold IntegralPolynomialModel.submodule_exponent
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hb)]
  ring

theorem submodule_exponent_eq_zero_of_not_dvd {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hq : IntegralPolynomialModel.height_one_prime_extension_condition w q)
    {n : ℕ} (hn : ¬ q ∣ n) :
    IntegralPolynomialModel.submodule_exponent w (n : L) = 0 := by
  have hcop : IsCoprime (q : 𝓞 L) (n : 𝓞 L) := by
    have h := (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq.1).2 hn)).map
        (Int.castRingHom (𝓞 L))
    simpa using h
  have hmem : (n : 𝓞 L) ∉ w.asIdeal := by
    intro h
    obtain ⟨u, v, huv⟩ := hcop
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (huv ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left u hq.2) (w.asIdeal.mul_mem_left v h)))
  have com_102 : w.valuation L (n : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hmem
  simp [IntegralPolynomialModel.submodule_exponent, com_102]

theorem exponent_nat_cast {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hq : IntegralPolynomialModel.height_one_prime_extension_condition w q) {n : ℕ} (hn
    : n ≠ 0) :
    IntegralPolynomialModel.submodule_exponent w (n : L) = padicValNat q n * IntegralPolynomialModel.submodule_exponent w (q : L) := by
  have : Fact q.Prime := ⟨hq.1⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.1.ne_one
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero q)
  have tan_101 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have ten_101 : IntegralPolynomialModel.submodule_exponent w ((q : L) ^ k) = k * IntegralPolynomialModel.submodule_exponent w (q : L) := by
    unfold IntegralPolynomialModel.submodule_exponent
    rw [map_pow, WithZero.log_pow]
    simp
  rw [Nat.cast_mul, Nat.cast_pow, valuation_exponent_mul w (pow_ne_zero k tan_101) (Nat.cast_ne_zero.2 hm0), ten_101,
    submodule_exponent_eq_zero_of_not_dvd hq hm, padicValNat.mul (pow_ne_zero k hq.1.ne_zero) hm0,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm]
  simp

theorem submodule_exponent_rat_cast {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hq : IntegralPolynomialModel.height_one_prime_extension_condition w q) {r : ℚ} (hr
    : r ≠ 0) :
    IntegralPolynomialModel.submodule_exponent w (r : L) = padicValRat q r * IntegralPolynomialModel.submodule_exponent w (q : L) := by
  have hnum : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)
  have habs : IntegralPolynomialModel.submodule_exponent w (r.num : L) = IntegralPolynomialModel.submodule_exponent w (r.num.natAbs : L) := by
    unfold IntegralPolynomialModel.submodule_exponent
    rcases Int.natAbs_eq r.num with h | h
    · rw [h]; simp
    · rw [h]; simp [Valuation.map_neg]
  have height_ratio_le : IntegralPolynomialModel.submodule_exponent w (r : L) = IntegralPolynomialModel.submodule_exponent w (r.num : L) -
      IntegralPolynomialModel.submodule_exponent w (r.den : L) := by
    rw [Rat.cast_def]
    unfold IntegralPolynomialModel.submodule_exponent
    rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2
      (Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hr)))
      ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 r.den_nz))]
    ring
  rw [height_ratio_le, habs, exponent_nat_cast hq hnum, exponent_nat_cast hq r.den_nz, padicValRat, padicValInt]
  push_cast
  ring

variable [IsGalois ℚ L]

end NumberFieldLocalization

end ExplicitBounds_1.NumberFieldPolynomials_7.MarkedSubalgebraFamily
