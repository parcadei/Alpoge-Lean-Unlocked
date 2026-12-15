module
public import P.LocalLogBounds_M04352

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.LogarithmicPolynomialBound

namespace period_lattice_avoidance_1

lemma den_half_add_div_ne_one {p : ℕ} (hp : p % 2 = 1) (v : ℕ) :
    ((1 / 2 + v / p : ℚ)).den ≠ 1 := by
  intro h
  have hp0 : (p : ℚ) ≠ 0 := by
    have : p ≠ 0 := by omega
    exact_mod_cast this
  have e := Rat.coe_int_num_of_den_eq_one h
  set n := (1 / 2 + v / p : ℚ).num
  have e2 : (2 * p * n : ℚ) = p + 2 * v := by
    rw [e]; field_simp
  have spe_100 : (2 * p * n : ℤ) = p + 2 * v := by exact_mod_cast e2
  have finite_prime_condition_of_max_valuation_diff : 2 * ((p : ℤ) * n) = p + 2 * v := by rw [← spe_100]; ring
  generalize (p : ℤ) * n = k at finite_prime_condition_of_max_valuation_diff
  omega

end period_lattice_avoidance_1

open period_lattice_avoidance_1 in
theorem period_lattice_avoidance : period_lattice_avoidance_1 := by
  intro p hprime Λ a hp3
  have hp : p % 2 = 1 := by
    rcases hprime.out.eq_two_or_odd with h | h
    · omega
    · exact h
  have hp0 : (p : ℂ) ≠ 0 := by
    have : p ≠ 0 := by omega
    exact_mod_cast this
  constructor
  · intro hmem
    have e : torsion_period_value Λ ![1, 0] a =
        (((1 / 2 + (a 0).val / p : ℚ)) : ℂ) * Λ.ω₁ + (((a 1).val / p : ℚ) : ℂ) * Λ.ω₂ := by
      simp only [torsion_period_value, scaled_period_vector]
      push_cast
      simp [ZMod.val_one]
      field_simp
      ring
    rw [e, PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice] at hmem
    exact den_half_add_div_ne_one hp _ hmem.1
  · intro hmem
    have e : torsion_period_value Λ ![0, 1] a =
        ((((a 0).val / p : ℚ)) : ℂ) * Λ.ω₁ + ((1 / 2 + (a 1).val / p : ℚ) : ℂ) * Λ.ω₂ := by
      simp only [torsion_period_value, scaled_period_vector]
      push_cast
      simp [ZMod.val_one]
      field_simp
      ring
    rw [e, PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice] at hmem
    exact den_half_add_div_ne_one hp _ hmem.2

end Corollaries_1.zilber_pink_conjecture_1.LogarithmicPolynomialBound
