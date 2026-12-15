module
public import P.SkolemZerosPeriodic_M75280

@[expose] public section

namespace w_arith.Roth_1.Subspace_1

private theorem exists_bounded_zero_of_periodic {f : ℕ → ℤ} {L B : ℕ} (hL : 0 < L)
    (hf : ZerosPeriodicFrom_1 f L B) {k : ℕ} (hk : f k = 0) : ∃ k' ≤ B + L, f k' = 0 := by
  by_cases hkle : k ≤ B + L
  · exact ⟨k, hkle, hk⟩
  · have orbit_height := Nat.mod_lt (k - (B + 1)) hL
    refine ⟨B + 1 + (k - (B + 1)) % L, by omega, ?_⟩
    refine (hf _ _ (by omega) (by omega) ?_).2 hk
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (by omega : B + 1 ≤ k)]

theorem skolem_zero_condition_holds : skolem_bound_of_periodic_zeros := by
  intro P B hper N M c u0 hc hu ⟨k, hk⟩
  obtain ⟨hP, int_109⟩ := hper N M c u0 hc hu
  exact exists_bounded_zero_of_periodic hP int_109 hk

end w_arith.Roth_1.Subspace_1
