import P.IntegralPolynomialNormCondition_M86531

section

noncomputable section

namespace ExplicitBounds_1.IntegralCoordinates_2

open NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

theorem submodule_exponent_add (w : IntegralPolynomialModel.number_field_prime_space L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    IntegralPolynomialModel.submodule_exponent w (y * y') = IntegralPolynomialModel.submodule_exponent w y + IntegralPolynomialModel.submodule_exponent w y' := by
  unfold IntegralPolynomialModel.submodule_exponent
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hy')]
  ring

theorem submodule_exponent_difference (w : IntegralPolynomialModel.number_field_prime_space L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    IntegralPolynomialModel.submodule_exponent w (y / y') = IntegralPolynomialModel.submodule_exponent w y - IntegralPolynomialModel.submodule_exponent w y' := by
  have h := submodule_exponent_add w (div_ne_zero hy hy') hy'
  rw [div_mul_cancel₀ y hy'] at h
  omega

theorem valuation_exponent_pow (w : IntegralPolynomialModel.number_field_prime_space L) (y : L) (n : ℕ) : IntegralPolynomialModel.submodule_exponent w (y ^ n) = n *
    IntegralPolynomialModel.submodule_exponent w y := by
  unfold IntegralPolynomialModel.submodule_exponent
  rw [map_pow, WithZero.log_pow]
  ring

theorem valuation_neg (w : IntegralPolynomialModel.number_field_prime_space L) (y : L) : IntegralPolynomialModel.submodule_exponent w (-y) =
    IntegralPolynomialModel.submodule_exponent w y := by
  unfold IntegralPolynomialModel.submodule_exponent
  rw [Valuation.map_neg]

theorem valuation_eq_one_iff_exponent_zero (w : IntegralPolynomialModel.number_field_prime_space L) {y : L} (hy : y ≠ 0) :
    (w.valuation L y ≤ 1 ↔ 0 ≤ IntegralPolynomialModel.submodule_exponent w y) ∧ (w.valuation L y = 1 ↔
        IntegralPolynomialModel.submodule_exponent w y = 0) := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold IntegralPolynomialModel.submodule_exponent
  refine ⟨?_, ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩⟩
  · conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · rw [← he, show WithZero.log (w.valuation L y) = 0 by omega, WithZero.exp_zero]

private theorem valuation_int_eq_one_of_not_dvd {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw :
    IntegralPolynomialModel.height_one_prime_extension_condition w q) {u : ℤ}
    (hu : ¬ (q : ℤ) ∣ u) : w.valuation L (u : L) = 1 := by
  rw [show (u : L) = algebraMap (𝓞 L) L (u : 𝓞 L) from (map_intCast _ _).symm,
    HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hw.1).coprime_iff_not_dvd.2 hu
  have h : ((a * q + b * u : ℤ) : 𝓞 L) ∈ w.asIdeal := by
    push_cast
    exact add_mem (Ideal.mul_mem_left _ _ hw.2) (Ideal.mul_mem_left _ _ hmem)
  rw [hab, Int.cast_one] at h
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

theorem submodule_exponent_pos {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q) : 0 <
    IntegralPolynomialModel.submodule_exponent w (q : L) := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [show (q : L) = algebraMap (𝓞 L) L (q : 𝓞 L) from (map_natCast _ _).symm,
      HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  obtain ⟨h1, h2⟩ := valuation_eq_one_iff_exponent_zero w (Nat.cast_ne_zero.2 hw.1.ne_zero)
  exact (h1.1 hlt.le).lt_of_ne fun h ↦ hlt.ne (h2.2 h.symm)

theorem submodule_exponent_eq_zero_of_not_dvd {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q)
    {m : ℕ} (hm : ¬ q ∣ m) :
    IntegralPolynomialModel.submodule_exponent w (m : L) = 0 := by
  have hm0 : (m : L) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm (dvd_zero q))
  refine (valuation_eq_one_iff_exponent_zero w hm0).2.1 ?_
  exact_mod_cast valuation_int_eq_one_of_not_dvd hw (u := m) (by exact_mod_cast hm)

theorem prime_exponent_eq_ramification_index {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q) {n : ℕ}
    (hn : n ≠ 0) :
    IntegralPolynomialModel.submodule_exponent w (n : L) = padicValNat q n * IntegralPolynomialModel.submodule_exponent w (q : L) := by
  have h_loc_9963 : ¬ q ∣ n / q ^ n.factorization q :=
    hw.1.coprime_iff_not_dvd.1 (Nat.coprime_ordCompl hw.1 hn)
  have hm0 : ((n / q ^ n.factorization q : ℕ) : L) ≠ 0 :=
    Nat.cast_ne_zero.2 fun h ↦ h_loc_9963 (h ▸ dvd_zero q)
  have tan_101 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n q]
  rw [Nat.cast_mul, Nat.cast_pow, submodule_exponent_add w (pow_ne_zero _ tan_101) hm0, valuation_exponent_pow,
    submodule_exponent_eq_zero_of_not_dvd hw h_loc_9963, Nat.factorization_def n hw.1, add_zero]

theorem prime_exponent_int_cast {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q) {m : ℤ}
    (hm : m ≠ 0) :
    IntegralPolynomialModel.submodule_exponent w (m : L) = padicValInt q m * IntegralPolynomialModel.submodule_exponent w (q : L) := by
  have key : IntegralPolynomialModel.submodule_exponent w (m : L) = IntegralPolynomialModel.submodule_exponent w (m.natAbs : L) := by
    rcases Int.natAbs_eq m with h | h <;> conv_lhs => rw [h]
    · rw [Int.cast_natCast]
    · rw [Int.cast_neg, Int.cast_natCast, valuation_neg]
  rw [key, prime_exponent_eq_ramification_index hw (Int.natAbs_ne_zero.2 hm)]
  rfl

theorem submodule_exponent_rational_cast {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q) {a : ℚ}
    (ha : a ≠ 0) :
    IntegralPolynomialModel.submodule_exponent w (a : L) = padicValRat q a * IntegralPolynomialModel.submodule_exponent w (q : L) := by
  have hnum : a.num ≠ 0 := Rat.num_ne_zero.2 ha
  rw [Rat.cast_def, submodule_exponent_difference w (Int.cast_ne_zero.2 hnum) (Nat.cast_ne_zero.2 a.den_nz),
    prime_exponent_int_cast hw hnum, prime_exponent_eq_ramification_index hw a.den_nz, padicValRat]
  ring

theorem valuation_le_one_of_is_integral_of_bounded (w : IntegralPolynomialModel.number_field_prime_space L) {x : L} (hx : IsIntegral ℤ x) :
    w.valuation L x ≤ 1 :=
  w.valuation_le_one (⟨x, hx⟩ : 𝓞 L)

theorem number_field_rational_criterion : integral_height_condition_4 := by
  intro L _ _ w q hw
  have hq : (0 : ℝ) < IntegralPolynomialModel.submodule_exponent w (q : L) := Int.cast_pos.2 (submodule_exponent_pos hw)
  refine ⟨fun a ha ↦ ?_, fun y y' hy hy' ↦ ?_, fun y hy ↦ ?_⟩
  · rw [IntegralPolynomialModel.local_valuation_weight, submodule_exponent_rational_cast hw ha, Int.cast_mul, mul_div_assoc, div_self
      hq.ne', mul_one]
  · rw [IntegralPolynomialModel.local_valuation_weight, IntegralPolynomialModel.local_valuation_weight, IntegralPolynomialModel.local_valuation_weight,
      submodule_exponent_add w hy hy', Int.cast_add, add_div]
  · obtain ⟨h1, h2⟩ := valuation_eq_one_iff_exponent_zero w hy
    rw [h1, h2, IntegralPolynomialModel.local_valuation_weight, le_div_iff₀ hq, zero_mul, div_eq_zero_iff, or_iff_left
        hq.ne']
    constructor <;> norm_cast

theorem integral_number_field_estimate_2 : integral_number_field_condition_4 := by
  intro L _ _ w q v y y' hw wed_100 hyy' hy hy'
  have height_cons_one_le_sum : (v : L) ≠ 0 := Int.cast_ne_zero.2 wed_100
  have hy0 := left_ne_zero_of_mul_eq_one hyy'
  have h_ne_zero_1007 := right_ne_zero_of_mul_eq_one hyy'
  have hint : ∀ z : L, z ≠ 0 → IsIntegral ℤ ((v : L) * z) → 0 ≤ IntegralPolynomialModel.submodule_exponent w (v : L) +
      IntegralPolynomialModel.submodule_exponent w z :=
    fun z hz h ↦ submodule_exponent_add w height_cons_one_le_sum hz ▸
      (valuation_eq_one_iff_exponent_zero w (mul_ne_zero height_cons_one_le_sum hz)).1.1
        (valuation_le_one_of_is_integral_of_bounded w h)
  have h1 := hint y hy0 hy
  have h2 := hint y' h_ne_zero_1007 hy'
  have h3 : IntegralPolynomialModel.submodule_exponent w y + IntegralPolynomialModel.submodule_exponent w y' = 0 := by
    rw [← submodule_exponent_add w hy0 h_ne_zero_1007, hyy']
    simp [IntegralPolynomialModel.submodule_exponent]
  rw [prime_exponent_int_cast hw wed_100] at h1 h2
  have int_109 : |IntegralPolynomialModel.submodule_exponent w y| ≤ (padicValInt q v : ℤ) * IntegralPolynomialModel.submodule_exponent w (q : L) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have hq : (0 : ℝ) < IntegralPolynomialModel.submodule_exponent w (q : L) := Int.cast_pos.2 (submodule_exponent_pos hw)
  rw [IntegralPolynomialModel.local_valuation_weight, abs_div, abs_of_pos hq, div_le_iff₀ hq]
  exact_mod_cast int_109

end ExplicitBounds_1.IntegralCoordinates_2
