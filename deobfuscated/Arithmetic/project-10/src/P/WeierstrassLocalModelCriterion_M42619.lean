module
public import P.IsEtalePolynomialPresentation_M20256

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 PowerSeries

private lemma not_dvd_den_of_not_dvd {p n : ℕ} (z : ℤ) (hpn : ¬ p ∣ n) :
    ¬ p ∣ ((z : ℚ) / n).den := by
  intro h
  apply hpn
  have hd : (((z : ℚ) / n).den : ℤ) ∣ (n : ℤ) := by
    rw [show ((z : ℚ) / n) = Rat.divInt z n by rw [Rat.divInt_eq_div]; push_cast; rfl]
    exact Rat.den_dvd z n
  exact Int.natCast_dvd_natCast.mp ((Int.natCast_dvd_natCast.mpr h).trans hd)

private lemma frobenius_coefficient_recurrence (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) (ha : weierstrass_coefficient_condition_1 W a)
    {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p * ((a (p * m) : ℚ) / ((p * m : ℕ) : ℚ)) -
        (if p ∣ p * m then frobenius_trace W p * ((a (p * m / p) : ℚ) / ((p * m / p : ℕ) : ℚ)) else 0) +
        (if p ^ 2 ∣ p * m then
          frobenius_trace_1 W p * ((a (p * m / p ^ 2) : ℚ) / ((p * m / p ^ 2 : ℕ) : ℚ))
        else 0)) = 0 := by
  have hp0 : 0 < p := hp.pos
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have height_ratio_le : p * m / p = m := Nat.mul_div_cancel_left m hp0
  have hsq : p ^ 2 ∣ p * m ↔ p ∣ m := by
    rw [pow_two]; exact Nat.mul_dvd_mul_iff_left hp0
  have h_loc_13223 : p * m / p ^ 2 = m / p := by
    rw [pow_two, Nat.mul_div_mul_left m p hp0]
  rw [ite_eq_left (dvd_mul_right p m), height_ratio_le, h_loc_13223]
  have hrel := ha.2.2 p m hp
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have parabolic_lie_automorphism_iff_real : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  by_cases projection_intertwines_matrix : p ∣ m
  · obtain ⟨k, rfl⟩ := projection_intertwines_matrix
    have hk : k ≠ 0 := by rintro rfl; simp at hm
    have h_le_5788 : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    rw [ite_eq_left (hsq.mpr (dvd_mul_right p k)), Nat.mul_div_cancel_left k hp0]
    rw [ite_eq_left (dvd_mul_right p k), Nat.mul_div_cancel_left k hp0] at hrel
    have hq : (a (p * (p * k)) : ℚ) =
        frobenius_trace W p * a (p * k) - frobenius_trace_1 W p * p * a k := by exact_mod_cast hrel
    push_cast
    rw [hq]
    field_simp
    ring
  · rw [ite_eq_right (fun h => projection_intertwines_matrix (hsq.mp h))]
    rw [ite_eq_right projection_intertwines_matrix] at hrel
    have hq : (a (p * m) : ℚ) = frobenius_trace W p * a m := by
      rw [sub_zero] at hrel; exact_mod_cast hrel
    push_cast
    rw [hq]
    field_simp
    ring

theorem weierstrass_local_model_criterion : weierstrass_polynomial_compatibility := by
  intro W a ha p n hp
  simp only [coeff_mk]
  by_cases hpn : p ∣ n
  · obtain ⟨m, rfl⟩ := hpn
    rw [frobenius_coefficient_recurrence W a ha hp m, zero_div, Rat.den_zero]
    exact hp.not_dvd_one
  · have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hsq : ¬ p ^ 2 ∣ n := fun h => hpn ((dvd_pow_self p two_ne_zero).trans h)
    rw [ite_eq_right hpn, ite_eq_right hsq, sub_zero, add_zero, mul_div_cancel_left₀ _ hpq]
    exact not_dvd_den_of_not_dvd                 (a n) hpn

end Corollaries_1
