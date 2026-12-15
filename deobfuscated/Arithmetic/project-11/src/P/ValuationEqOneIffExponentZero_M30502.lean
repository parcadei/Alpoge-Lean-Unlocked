import P.FramedExponentData_M59768
import P.IntegralPolynomialNormCondition_M86531

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.ideal_growth_bound.NumberFieldIdealDivisor
open NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

private theorem submodule_exponent_add (w : IntegralPolynomialModel.number_field_prime_space L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠
    0) :
    IntegralPolynomialModel.submodule_exponent w (y * y') = IntegralPolynomialModel.submodule_exponent w y + IntegralPolynomialModel.submodule_exponent w y' := by
  unfold IntegralPolynomialModel.submodule_exponent
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hy')]
  ring

private theorem submodule_exponent_difference (w : IntegralPolynomialModel.number_field_prime_space L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠
    0) :
    IntegralPolynomialModel.submodule_exponent w (y / y') = IntegralPolynomialModel.submodule_exponent w y - IntegralPolynomialModel.submodule_exponent w y' := by
  have h := submodule_exponent_add w (div_ne_zero hy hy') hy'
  rw [div_mul_cancel₀ y hy'] at h
  omega

private theorem valuation_exponent_pow_1 (w : IntegralPolynomialModel.number_field_prime_space L) (y : L) (n : ℕ) : IntegralPolynomialModel.submodule_exponent w (y
    ^ n) = n * IntegralPolynomialModel.submodule_exponent w y := by
  unfold IntegralPolynomialModel.submodule_exponent
  rw [map_pow, WithZero.log_pow]
  ring

private theorem valuation_exponent_neg (w : IntegralPolynomialModel.number_field_prime_space L) (y : L) : IntegralPolynomialModel.submodule_exponent w (-y) =
    IntegralPolynomialModel.submodule_exponent w y := by
  unfold IntegralPolynomialModel.submodule_exponent
  rw [Valuation.map_neg]

private theorem valuation_eq_one_iff_exponent_zero (w : IntegralPolynomialModel.number_field_prime_space L) {y : L} (hy : y ≠ 0) :
    (w.valuation L y ≤ 1 ↔ 0 ≤ IntegralPolynomialModel.submodule_exponent w y) ∧ (w.valuation L y = 1 ↔
        IntegralPolynomialModel.submodule_exponent w y = 0) := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold IntegralPolynomialModel.submodule_exponent
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_le_exp]
    constructor <;> intro h <;> omega
  · constructor
    · intro h1
      simp [h1]
    · intro h0
      rw [← he, show WithZero.log (w.valuation L y) = 0 by omega, WithZero.exp_zero]

private theorem submodule_exponent_pos {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q)
    : 0 < IntegralPolynomialModel.submodule_exponent w (q : L) := by
  have tan_101 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    have h : w.valuation L (algebraMap (𝓞 L) L (q : 𝓞 L)) < 1 :=
        (w.valuation_lt_one_iff_mem _).2 hw.2
    simpa using h
  have h := valuation_eq_one_iff_exponent_zero w tan_101
  have h1 := h.1.1 hlt.le
  have h2 : IntegralPolynomialModel.submodule_exponent w (q : L) ≠ 0 := fun h0 => hlt.ne (h.2.2 h0)
  omega

private theorem submodule_exponent_eq_zero_of_not_dvd {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw :
    IntegralPolynomialModel.height_one_prime_extension_condition w q) {m : ℕ} (hm : ¬ q ∣ m) :
    IntegralPolynomialModel.submodule_exponent w (m : L) = 0 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero q)
  have hmem : (m : 𝓞 L) ∉ w.asIdeal := by
    intro hmem
    obtain ⟨a, b, hab⟩ :=
      (Nat.isCoprime_iff_coprime.2 (hw.1.coprime_iff_not_dvd.2 hm)).map (Int.castRingHom (𝓞 L))
    simp only [eq_intCast, Int.cast_natCast] at hab
    apply w.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← hab]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ a hw.2) (Ideal.mul_mem_left _ b hmem)
  have h1 : w.valuation L (m : L) = 1 := by
    have hle : w.valuation L (algebraMap (𝓞 L) L (m : 𝓞 L)) ≤ 1 := w.valuation_le_one _
    have hnlt : ¬ w.valuation L (algebraMap (𝓞 L) L (m : 𝓞 L)) < 1 :=
      fun h => hmem ((w.valuation_lt_one_iff_mem _).1 h)
    simp only [map_natCast] at hle hnlt
    exact le_antisymm hle (not_lt.1 hnlt)
  exact (valuation_eq_one_iff_exponent_zero w (Nat.cast_ne_zero.2 hm0)).2.1 h1

private theorem prime_exponent_eq_ramification_index {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q)
    {n : ℕ} (hn : n ≠ 0) :
    IntegralPolynomialModel.submodule_exponent w (n : L) = padicValNat q n * IntegralPolynomialModel.submodule_exponent w (q : L) := by
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n q
  have h_loc_9963 : ¬ q ∣ n / q ^ n.factorization q :=
    hw.1.coprime_iff_not_dvd.1 (Nat.coprime_ordCompl hw.1 hn)
  have hm0 : ((n / q ^ n.factorization q : ℕ) : L) ≠ 0 := by
    refine Nat.cast_ne_zero.2 fun h => ?_
    rw [h] at h_loc_9963
    exact h_loc_9963 (dvd_zero q)
  have tan_101 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  conv_lhs => rw [← hsplit]
  rw [Nat.cast_mul, Nat.cast_pow, submodule_exponent_add w (pow_ne_zero _ tan_101) hm0, valuation_exponent_pow_1,
    submodule_exponent_eq_zero_of_not_dvd hw h_loc_9963, Nat.factorization_def n hw.1, add_zero]

private theorem prime_exponent_int_cast {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q)
    {m : ℤ} (hm : m ≠ 0) :
    IntegralPolynomialModel.submodule_exponent w (m : L) = padicValInt q m * IntegralPolynomialModel.submodule_exponent w (q : L) := by
  have key : IntegralPolynomialModel.submodule_exponent w (m : L) = IntegralPolynomialModel.submodule_exponent w (m.natAbs : L) := by
    rcases Int.natAbs_eq m with h | h
    · conv_lhs => rw [h]
      rw [Int.cast_natCast]
    · conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast, valuation_exponent_neg]
  rw [key, prime_exponent_eq_ramification_index hw (Int.natAbs_ne_zero.2 hm)]
  rfl

private theorem submodule_exponent_rational_cast {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q)
    {a : ℚ} (ha : a ≠ 0) :
    IntegralPolynomialModel.submodule_exponent w (a : L) = padicValRat q a * IntegralPolynomialModel.submodule_exponent w (q : L) := by
  have hnum : a.num ≠ 0 := Rat.num_ne_zero.2 ha
  rw [Rat.cast_def, submodule_exponent_difference w (Int.cast_ne_zero.2 hnum) (Nat.cast_ne_zero.2 a.den_nz),
    prime_exponent_int_cast hw hnum, prime_exponent_eq_ramification_index hw a.den_nz, padicValRat]
  ring

end ExplicitBounds_1.NumberFieldPolynomials_7.ideal_growth_bound.NumberFieldIdealDivisor

namespace ExplicitBounds_1.NumberFieldPolynomials_7.ideal_growth_bound
open NumberField IsDedekindDomain NumberFieldIdealDivisor

theorem differential_exactness_over_number_field : IntegralCoordinates_2.integral_height_condition_4 := by
  intro L _ _ w q hw
  have hq : (0 : ℝ) < IntegralPolynomialModel.submodule_exponent w (q : L) := Int.cast_pos.2 (submodule_exponent_pos hw)
  refine ⟨fun a ha => ?_, fun y y' hy hy' => ?_, fun y hy => ?_⟩
  · unfold IntegralPolynomialModel.local_valuation_weight
    rw [submodule_exponent_rational_cast hw ha, Int.cast_mul, mul_div_assoc, div_self hq.ne', mul_one]
  · unfold IntegralPolynomialModel.local_valuation_weight
    rw [submodule_exponent_add w hy hy', Int.cast_add, add_div]
  · obtain ⟨h1, h2⟩ := valuation_eq_one_iff_exponent_zero w hy
    unfold IntegralPolynomialModel.local_valuation_weight
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · rw [le_div_iff₀ hq, zero_mul]
      constructor <;> intro h <;> exact_mod_cast h
    · rw [div_eq_zero_iff, or_iff_left hq.ne']
      constructor <;> intro h <;> exact_mod_cast h

end ExplicitBounds_1.NumberFieldPolynomials_7.ideal_growth_bound
