module
public import P.PrimeCutoff_M60889

@[expose] public section

namespace w_arith.FiniteIndexFilters

open Finset

theorem finite_index_condition_20 : exists_subset_prod_fourth_pow_le := by
  intro s k
  induction k generalizing s with
  | zero =>
    intro _ hs
    exact ⟨∅, empty_subset _, rfl, by simpa using Finset.one_le_prod hs⟩
  | succ k ih =>
    intro hcard hs
    have eva_108 : s.Nonempty := card_pos.1 (by omega)
    have ha : s.min' eva_108 ∈ s := min'_mem s eva_108
    have hle : ∀ p ∈ s, s.min' eva_108 ≤ p := fun p hp => min'_le s p hp
    obtain ⟨t, polynomial_criterion_of_level_bounds, htc⟩ := exists_subset_card_eq (s := s.erase (s.min' eva_108)) (n := 3)
      (by rw [card_erase_of_mem ha]; omega)
    obtain ⟨v, hvs, hvc, hvp⟩ := ih ((s.erase (s.min' eva_108)) \ t)
      (by rw [card_sdiff_of_subset polynomial_criterion_of_level_bounds, card_erase_of_mem ha]; omega)
      (fun p hp => hs p (mem_of_mem_erase (mem_sdiff.1 hp).1))
    have hav : s.min' eva_108 ∉ v := fun h => by simpa using (mem_sdiff.1 (hvs h)).1
    refine ⟨insert (s.min' eva_108) v, insert_subset ha
      (hvs.trans (sdiff_subset.trans (erase_subset _ _))), by rw [card_insert_of_notMem hav, hvc], ?_⟩
    have h3 : s.min' eva_108 ^ 3 ≤ ∏ p ∈ t, p := by
      calc s.min' eva_108 ^ 3 = ∏ _p ∈ t, s.min' eva_108 := by simp [htc]
        _ ≤ ∏ p ∈ t, p := prod_le_prod fun p hp => hle p (mem_of_mem_erase (polynomial_criterion_of_level_bounds hp))
    rw [prod_insert hav, mul_pow, ← mul_prod_erase s _ ha, ← prod_sdiff polynomial_criterion_of_level_bounds]
    calc s.min' eva_108 ^ 4 * (∏ p ∈ v, p) ^ 4
        ≤ s.min' eva_108 * (s.min' eva_108 ^ 3 * ∏ p ∈ (s.erase (s.min' eva_108)) \ t, p) := by
          rw [← mul_assoc, ← pow_succ']; exact Nat.mul_le_mul_left _ hvp
      _ ≤ s.min' eva_108 * ((∏ p ∈ (s.erase (s.min' eva_108)) \ t, p) * ∏ p ∈ t, p) := by
          rw [mul_comm (∏ p ∈ (s.erase (s.min' eva_108)) \ t, p)]; gcongr

end w_arith.FiniteIndexFilters
