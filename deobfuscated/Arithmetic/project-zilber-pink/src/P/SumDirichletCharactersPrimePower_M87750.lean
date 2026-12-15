import Mathlib

namespace Deduction_1

namespace SchemeSetting_1

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem sum_dirichlet_characters_prime_power {N : ℕ} [NeZero N] {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) :
    ∑ χ : DirichletCharacter ℂ N, χ ((p ^ k : ℕ) : ZMod N) =
      if ¬ p ∣ N ∧ orderOf (p : ZMod N) ∣ k then (N.totient : ℂ) else 0 := by
  rw [Nat.cast_pow, DirichletCharacter.sum_characters_eq]
  by_cases h_loc_6042 : p ∣ N
  · have eva_108 : ¬ ((p : ZMod N) ^ k = 1) := by
      intro h
      have hu : IsUnit (p : ZMod N) := IsUnit.of_pow_eq_one h (by omega)
      rw [ZMod.isUnit_iff_coprime] at hu
      exact (Nat.Prime.coprime_iff_not_dvd hp).1 hu h_loc_6042
    simp [eva_108, h_loc_6042]
  · have hiff : (p : ZMod N) ^ k = 1 ↔ orderOf (p : ZMod N) ∣ k := orderOf_dvd_iff_pow_eq_one.symm
    by_cases h : orderOf (p : ZMod N) ∣ k
    · simp [hiff.2 h, h_loc_6042, h]
    · have h' : ¬ ((p : ZMod N) ^ k = 1) := fun e => h (hiff.1 e)
      simp [h', h_loc_6042, h]

end SchemeSetting_1

end Deduction_1
