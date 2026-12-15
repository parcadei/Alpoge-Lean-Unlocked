module

public import P.SomeMemNonsingularPointsIff_M46548

@[expose] public section

namespace Corollaries_1

private theorem x_loc_12.prime_dvd_of_dvd_mul_add {R : Type*} [CommRing R] {q y c : R} (hq : Prime q)
    (hc : q ∣ c) (hyc : q ∣ y * (y + c)) : q ∣ y :=
  (hq.dvd_or_dvd hyc).elim id fun h => (dvd_add_left hc).1 h

theorem prime_integer_property : padic_dvd_of_dvd_shifted_product := by
  intro p _ y c k hc hyc
  have hp : Prime (p : ℤ_[p]) := PadicInt.prime_p
  induction k generalizing y c with
  | zero =>
    rw [zero_add, pow_one] at hc ⊢
    rw [mul_zero, zero_add, pow_one] at hyc
    exact x_loc_12.prime_dvd_of_dvd_mul_add hp hc hyc
  | succ k ih =>
    obtain ⟨c', rfl⟩ := (dvd_pow_self _ (by omega)).trans hc
    obtain ⟨y', rfl⟩ := x_loc_12.prime_dvd_of_dvd_mul_add hp (dvd_mul_right _ _)
      ((dvd_pow_self _ (by omega)).trans hyc)
    have hp0 : (p : ℤ_[p]) ≠ 0 := hp.ne_zero
    rw [pow_succ', mul_dvd_mul_iff_left hp0] at hc ⊢
    have h_loc_18765 : (p : ℤ_[p]) ^ 2 * p ^ (2 * k + 1) ∣ p ^ 2 * (y' * (y' + c')) := by
      convert hyc using 1 <;> ring
    exact ih y' c' hc ((mul_dvd_mul_iff_left (pow_ne_zero 2 hp0)).1 h_loc_18765)

end Corollaries_1
