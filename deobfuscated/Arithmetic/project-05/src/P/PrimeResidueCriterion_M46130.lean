module
public import P.PrimeResidueCondition_M73343
import Mathlib.NumberTheory.LegendreSymbol.Basic

@[expose] public section

namespace w_arith.FiniteIndexFilters

namespace prime_residue_of_fibonacci_and_five_pow

private lemma prime_cast_ne_zero_1 {p n : ℕ} (hp : p.Prime) (hn : n.Prime) (hpn : p ≠ n) :
    (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact hpn ((Nat.prime_dvd_prime_iff_eq hp hn).mp h)

end prime_residue_of_fibonacci_and_five_pow

open prime_residue_of_fibonacci_and_five_pow in
theorem prime_residue_criterion_2 : prime_residue_of_fibonacci_and_five_pow := by
  intro h_loc_24305 h_le_2751 p hp h2 h5
  have := Fact.mk hp
  obtain ⟨hF, dimension_eq⟩ := h_loc_24305 p hp h2
  have h_loc_9568 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast prime_cast_ne_zero_1 hp Nat.prime_two h2
  have h_loc_6703 : (5 : ZMod p) ≠ 0 := by
    exact_mod_cast prime_cast_ne_zero_1 hp Nat.prime_five h5
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hlo_133 : Nat.fib (p + 1) = Nat.fib (p - 1) + Nat.fib p := by
    have h := Nat.fib_add_two (n := p - 1)
    rwa [show p - 1 + 2 = p + 1 by omega, show p - 1 + 1 = p by omega] at h
  rcases ZMod.pow_div_two_eq_neg_one_or_one p h_loc_6703 with hu | hu
  · have orbit_height : p % 5 = 1 ∨ p % 5 = 4 := (h_le_2751 p hp h2 h5).mp hu
    have hidx : prime_cutoff p = p - 1 := by simp [prime_cutoff, orbit_height]
    rw [hidx, ← ZMod.natCast_eq_zero_iff]
    rw [hu] at hF dimension_eq
    have h_loc_7286 : (Nat.fib (p + 1) : ZMod p) = 1 := by
      have h : (2 : ZMod p) * Nat.fib (p + 1) = 2 * 1 := by rw [dimension_eq]; ring
      exact mul_left_cancel₀ h_loc_9568 h
    rw [hlo_133, Nat.cast_add, hF] at h_loc_7286
    simpa using h_loc_7286
  · have eva_108 : (5 : ZMod p) ^ (p / 2) ≠ 1 := by
      rw [hu]
      intro h
      apply h_loc_9568
      have : (2 : ZMod p) = 1 - (-1) := by ring
      rw [this, h, sub_self]
    have orbit_height : ¬ (p % 5 = 1 ∨ p % 5 = 4) := fun h => eva_108 ((h_le_2751 p hp h2 h5).mpr h)
    have hidx : prime_cutoff p = p + 1 := by simp [prime_cutoff, orbit_height]
    rw [hidx, ← ZMod.natCast_eq_zero_iff]
    rw [hu, add_neg_cancel] at dimension_eq
    exact (mul_eq_zero.mp dimension_eq).resolve_left h_loc_9568

end w_arith.FiniteIndexFilters
