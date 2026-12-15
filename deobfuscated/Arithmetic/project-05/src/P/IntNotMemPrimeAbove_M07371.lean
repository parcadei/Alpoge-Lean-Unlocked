module
public import P.ExistsInvariantLeftIdentity_M93393

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness

open NumberField IsDedekindDomain w_arith.exists_symplectic_action_with_shift.Core

variable {L : Type} [Field L] [NumberField L]

theorem int_not_mem_prime_above {w : IntegralFieldRealization L} {q : ℕ} (hw : Over w q) {u : ℤ}
    (hu : ¬ (q : ℤ) ∣ u) : (u : 𝓞 L) ∉ w.asIdeal := by
  intro hmem
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hw.1).coprime_iff_not_dvd.2 hu
  have h : ((a * q + b * u : ℤ) : 𝓞 L) ∈ w.asIdeal := by
    push_cast
    exact add_mem (Ideal.mul_mem_left _ _ hw.2) (Ideal.mul_mem_left _ _ hmem)
  rw [hab, Int.cast_one] at h
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

theorem valuation_int_eq_one_of_not_dvd {w : IntegralFieldRealization L} {q : ℕ} (hw : Over w q) {u : ℤ}
    (hu : ¬ (q : ℤ) ∣ u) : w.valuation L (u : L) = 1 := by
  rw [show (u : L) = algebraMap (𝓞 L) L (u : 𝓞 L) from (map_intCast _ _).symm,
    HeightOneSpectrum.valuation_eq_one_iff_notMem]
  exact int_not_mem_prime_above hw hu

theorem valuation_norm_prime_lt_one {w : IntegralFieldRealization L} {q : ℕ} (hw : Over w q) : w.valuation L (q : L) < 1 := by
  rw [show (q : L) = algebraMap (𝓞 L) L (q : 𝓞 L) from (map_natCast _ _).symm,
    HeightOneSpectrum.valuation_lt_one_iff_mem]
  exact hw.2

theorem valuation_le_one_of_is_integral_of_bounded (w : IntegralFieldRealization L) {x : L} (hx : IsIntegral ℤ x) :
    w.valuation L x ≤ 1 := by
  rw [show x = algebraMap (𝓞 L) L ⟨x, hx⟩ from rfl]
  exact w.valuation_le_one _

theorem exists_bounded_valuation_exponent {w : IntegralFieldRealization L} {q : ℕ} {v : ℤ} {y y' : L} (hw : Over w q) (wed_100 : v ≠ 0)
    (hyy' : y * y' = 1) (hy : IsIntegral ℤ ((v : L) * y)) (hy' : IsIntegral ℤ ((v : L) * y')) :
    0 < valuation_pow_degree_le_of_total_degree_le w (q : L) ∧ |valuation_pow_degree_le_of_total_degree_le w y| ≤ (padicValInt q v : ℤ) * valuation_pow_degree_le_of_total_degree_le w (q : L) := by
  haveI : Fact q.Prime := ⟨hw.1⟩
  obtain ⟨u, hu⟩ := padicValInt_dvd (p := q) v
  have h_loc_10071 : ¬ (q : ℤ) ∣ u := by
    rintro ⟨c, rfl⟩
    have hdvd : (q : ℤ) ^ (padicValInt q v + 1) ∣ v := ⟨c, hu.trans (by ring)⟩
    rcases (padicValInt_dvd_iff (padicValInt q v + 1) v).1 hdvd with h | h
    · exact wed_100 h
    · omega
  have h_loc_6697 : (v : L) = (q : L) ^ padicValInt q v * (u : L) := by
    have h := congrArg (fun t : ℤ => (t : L)) hu
    push_cast at h
    exact h
  have tan_101 : w.valuation L (q : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hw.1.ne_zero)
  have hy0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 (left_ne_zero_of_mul_eq_one hyy')
  have h_ne_zero_1007 : w.valuation L y' ≠ 0 := (Valuation.ne_zero_iff _).2 (right_ne_zero_of_mul_eq_one hyy')
  have h_le_8593 : w.valuation L (q : L) ^ padicValInt q v ≠ 0 := pow_ne_zero _ tan_101
  have h_loc_914 : w.valuation L (v : L) = w.valuation L (q : L) ^ padicValInt q v := by
    rw [h_loc_6697, map_mul, map_pow, valuation_int_eq_one_of_not_dvd hw h_loc_10071, mul_one]
  have hb : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [← WithZero.log_one, WithZero.log_lt_log tan_101 one_ne_zero]
    exact valuation_norm_prime_lt_one hw
  have key : ∀ z : L, w.valuation L z ≠ 0 → IsIntegral ℤ ((v : L) * z) →
      (padicValInt q v : ℤ) * WithZero.log (w.valuation L (q : L)) + WithZero.log (w.valuation L z) ≤ 0 := by
    intro z hz hint
    have h1 := valuation_le_one_of_is_integral_of_bounded w hint
    rw [map_mul, h_loc_914] at h1
    rw [← WithZero.log_le_log (mul_ne_zero h_le_8593 hz) one_ne_zero, WithZero.log_one,
      WithZero.log_mul h_le_8593 hz, WithZero.log_pow, nsmul_eq_mul] at h1
    exact h1
  have h1 := key y hy0 hy
  have h2 := key y' h_ne_zero_1007 hy'
  have h3 : WithZero.log (w.valuation L y) + WithZero.log (w.valuation L y') = 0 := by
    rw [← WithZero.log_mul hy0 h_ne_zero_1007, ← map_mul, hyy', map_one, WithZero.log_one]
  unfold valuation_pow_degree_le_of_total_degree_le
  refine ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem measure_scale_4 : valuation_bound_of_integral_scaled_inverses := by
  intro L _ _ w q v y y' hw wed_100 hyy' hy hy'
  obtain ⟨hq, hle⟩ := exists_bounded_valuation_exponent hw wed_100 hyy' hy hy'
  have h_monic_15 : (0 : ℝ) < (valuation_pow_degree_le_of_total_degree_le w (q : L) : ℝ) := by exact_mod_cast hq
  unfold exists_invariant_of_bounded_degree
  rw [abs_div, abs_of_pos h_monic_15, div_le_iff₀ h_monic_15]
  exact_mod_cast hle

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness
