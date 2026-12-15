module
public import P.PrimeResidueCondition_M73343

@[expose] public section

namespace w_arith.FiniteIndexFilters

private theorem prime_bound_pos_not_dvd {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    0 < prime_cutoff p ∧ ¬ p ∣ prime_cutoff p := by
  have h3 : 3 ≤ p := by
    rcases hp.eq_two_or_odd' with h | h
    · exact absurd h h2
    · have := hp.two_le
      rcases h with ⟨m, rfl⟩
      omega
  unfold prime_cutoff
  split_ifs
  · refine ⟨by omega, fun h => ?_⟩
    have := Nat.le_of_dvd (by omega) h
    omega
  · refine ⟨by omega, fun h => ?_⟩
    have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp h
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

theorem natural_prime_condition : prime_residue_hypothesis_6 := by
  intro hdvd hlift p n h2 h5 ⟨hp, hpn, hsq, hprim⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (by simp) hsq
    · exact h
  obtain ⟨h_lt_314, hpI⟩ := prime_bound_pos_not_dvd hp h2
  have hpg : p ∣ Nat.fib (Nat.gcd n (prime_cutoff p)) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hpn (hdvd p hp h2 h5)
  have hg : Nat.gcd n (prime_cutoff p) = n := by
    have hle := Nat.gcd_le_left (prime_cutoff p) hn
    have hpos := Nat.gcd_pos_of_pos_right n h_lt_314
    by_contra eva_108
    exact hprim _ hpos (lt_of_le_of_ne hle eva_108) hpg
  obtain ⟨k, hk⟩ : n ∣ prime_cutoff p := Nat.gcd_eq_left_iff_dvd.mp hg
  have hpk : ¬ p ∣ k := fun h => hpI (hk ▸ dvd_mul_of_dvd_right h n)
  rw [hk]
  exact hlift p n k hp hpn hsq hpk

end w_arith.FiniteIndexFilters
