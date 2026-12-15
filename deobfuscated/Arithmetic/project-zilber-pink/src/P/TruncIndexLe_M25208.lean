module
public import P.AuxiliarySizeBounds_M63914

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

namespace com_125

variable {g : FiniteSetWithZeroAndFinset} {Lp : ℕ}

theorem Tow_100.exists_truncation_increment_interval (t : Tow_100 g Lp) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ t.n) :
    ∃ l : ℕ, (∀ i, l ≤ i → i < l + Lp → (t.trunc r).f i = (t.trunc (r - 1)).f i + 1) ∧
      ∀ i, (i < l ∨ l + Lp ≤ i) → (t.trunc r).f i = (t.trunc (r - 1)).f i := by
  classical
  have hex : ∃ i, t.exists_common_period_mod_ideal i < r := ⟨g.K, by rw [t.zero g.K le_rfl]; omega⟩
  have hlt : ∀ i, i < Nat.find hex → r ≤ t.exists_common_period_mod_ideal i := fun i hi => not_lt.mp (Nat.find_min hex hi)
  have has_independent_restrictions : ∀ i, Nat.find hex ≤ i → t.exists_common_period_mod_ideal i < r := fun i hi =>
    lt_of_le_of_lt (t.anti hi) (Nat.find_spec hex)
  have hn : t.n = t.exists_common_period_mod_ideal 0 := rfl
  have hLp : Lp ≤ Nat.find hex := by
    by_contra h
    push_neg at h
    have h1 := has_independent_restrictions (Nat.find hex) le_rfl
    have h2 := t.flat (Nat.find hex) h
    omega
  refine ⟨Nat.find hex - Lp, fun i h1 h2 => ?_, fun i h => ?_⟩
  · have a1 := hlt i (by omega)
    have a2 := has_independent_restrictions (i + Lp) (by omega)
    simp only [Tow_100.trunc, Nat.min_def]
    split_ifs <;> omega
  · rcases h with h | h
    · have a1 := hlt i (by omega)
      have a2 := hlt (i + Lp) (by omega)
      simp only [Tow_100.trunc, Nat.min_def]
      split_ifs <;> omega
    · have a1 := has_independent_restrictions i (by omega)
      have a2 : t.exists_common_period_mod_ideal (i + Lp) ≤ t.exists_common_period_mod_ideal i := t.anti (by omega)
      simp only [Tow_100.trunc, Nat.min_def]
      split_ifs <;> omega

theorem Tow_100.trunc_index_le (t : Tow_100 g Lp) (r i : ℕ) : (t.trunc r).f i ≤ r := by
  simp only [Tow_100.trunc]
  omega

theorem Tow_100.trunc_zero_apply (t : Tow_100 g Lp) (i : ℕ) : (t.trunc 0).f i = 0 := by
  simp only [Tow_100.trunc]
  omega

end com_125
