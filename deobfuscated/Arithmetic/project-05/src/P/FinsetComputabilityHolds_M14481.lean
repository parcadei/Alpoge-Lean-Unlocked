module
public import P.ComputableCardinalityBound_M46566

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

theorem finset_computability_holds : finite_search_condition_1 := by
  intro N x y z hN hx hy h
  obtain ⟨g, X, Y, hg, hXY, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left y hx)
  have lie_103 : N ≠ 0 := by omega
  have hdvd : g ∣ z := by
    rw [← Nat.pow_dvd_pow_iff lie_103, ← h, mul_pow, mul_pow]
    exact Dvd.dvd.add (Dvd.intro_left _ rfl) (Dvd.intro_left _ rfl)
  obtain ⟨Z, rfl⟩ := hdvd
  refine ⟨X, Y, Z, Nat.pos_of_mul_pos_right hx, Nat.pos_of_mul_pos_right hy, hXY, ?_⟩
  have h_loc_11898 : 0 < g ^ N := pow_pos hg N
  rw [mul_pow, mul_pow, mul_pow, mul_comm (X ^ N), mul_comm (Y ^ N), ← mul_add] at h
  exact Nat.eq_of_mul_eq_mul_left h_loc_11898 h

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
