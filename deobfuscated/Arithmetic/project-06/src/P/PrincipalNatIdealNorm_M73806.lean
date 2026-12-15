module
public import P.ShortWeierstrassForm_M43139

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain NumberField WeierstrassCurve Module

private theorem principal_nat_ideal_norm {F : Type} [Field F] [NumberField F] (p : ℕ) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 F)) p, Algebra.norm_algebraMap,
    RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]

private theorem prime_ideal_pow_succ_not_dvd {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime) (h_loc_17970 : (p : 𝓞 F) ∈ v.asIdeal) :
    ¬ v.asIdeal ^ (finrank ℚ F + 1) ∣ Ideal.span {(p : 𝓞 F)} := by
  intro hdvd
  have h1 : Ideal.absNorm v.asIdeal ∣ p ^ finrank ℚ F := by
    rw [← principal_nat_ideal_norm]
    exact map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr h_loc_17970)
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp h1
  have matrix_comparison_of_local_data : k ≠ 0 := by
    rintro rfl
    exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa using hk))
  have h2 := map_dvd Ideal.absNorm hdvd
  rw [map_pow, principal_nat_ideal_norm, hk, ← pow_mul, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h2
  have : finrank ℚ F + 1 ≤ k * (finrank ℚ F + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero matrix_comparison_of_local_data)
  omega

theorem finite_place_order_prime_bounds {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime) (h_loc_17970 : (p : 𝓞 F) ∈ v.asIdeal) :
    1 ≤ finite_place_order v (p : F) ∧ finite_place_order v (p : F) ≤ finrank ℚ F := by
  have hp0 : (p : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have com_102 : v.valuation F (p : F) = v.intValuation (p : 𝓞 F) := by
    rw [← v.valuation_of_algebraMap (K := F)]
    simp
  have eva_108 : v.intValuation (p : 𝓞 F) ≠ 0 := v.intValuation_ne_zero _ hp0
  have ha : WithZero.exp (WithZero.log (v.intValuation (p : 𝓞 F))) = v.intValuation (p : 𝓞 F) :=
    WithZero.exp_log eva_108
  have h_loc_11950 : finite_place_order v (p : F) = -WithZero.log (v.intValuation (p : 𝓞 F)) := by
    rw [finite_place_order, com_102]
  rw [h_loc_11950]
  have hle : WithZero.log (v.intValuation (p : 𝓞 F)) ≤ -1 := by
    have h := (v.intValuation_le_pow_iff_mem (p : 𝓞 F) 1).mpr (by simpa using h_loc_17970)
    rw [← ha, Nat.cast_one, WithZero.exp_le_exp] at h
    exact h
  have has_independent_restrictions : -(finrank ℚ F : ℤ) ≤ WithZero.log (v.intValuation (p : 𝓞 F)) := by
    by_contra hlt
    refine prime_ideal_pow_succ_not_dvd v hp h_loc_17970 ((v.intValuation_le_pow_iff_dvd _ _).mp ?_)
    rw [← ha, WithZero.exp_le_exp]
    push_cast
    omega
  constructor <;> omega

end Corollaries_1
