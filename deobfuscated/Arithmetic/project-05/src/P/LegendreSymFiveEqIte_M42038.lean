module
public import P.PrimeResidueCondition_M73343
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace w_arith.FiniteIndexFilters

namespace five_pow_half_eq_one_iff

private instance prime_five_1 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem legendre_sym_five_eq_ite (p : ℕ) (hp : p % 5 ≠ 0) :
    legendreSym 5 p = if p % 5 = 1 ∨ p % 5 = 4 then 1 else -1 := by
  rw [legendreSym.mod]
  have hcast : ((p : ℤ) % ((5 : ℕ) : ℤ)) = ((p % 5 : ℕ) : ℤ) := by push_cast; rfl
  have hlt : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
  rw [hcast]
  generalize p % 5 = r at hp hlt ⊢
  interval_cases r <;> first | exact absurd rfl hp | decide

end five_pow_half_eq_one_iff

public theorem five_pow_half_residue_criterion : five_pow_half_eq_one_iff := by
  intro p hp hp2 five_le_prime_1
  have := Fact.mk hp
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le (Ne.symm hp2)⟩
  have ten_101 : ((legendreSym p 5 : ℤ) : ZMod p) = (5 : ZMod p) ^ (p / 2) := by
    simpa using legendreSym.eq_pow p 5
  have hrec : legendreSym p 5 = legendreSym 5 p := by
    simpa using legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by norm_num) hp2
  have orbit_height : p % 5 ≠ 0 := by
    intro h
    exact five_le_prime_1 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 (Nat.dvd_of_mod_eq_zero h)).symm
  rw [← ten_101, hrec, five_pow_half_eq_one_iff.legendre_sym_five_eq_ite p orbit_height]
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]
    push_cast
    exact ZMod.neg_one_ne_one

end w_arith.FiniteIndexFilters
