module

public import P.IdealHeightCondition_M68782

@[expose] public section

noncomputable section

namespace Corollaries_1

open Polynomial Finset

open scoped Classical in
private lemma truncated_count_le_finite_card {f : ℤ[X]} {k : ℕ}
    (hfin : {m : ℤ | integer_degree_condition_1 k (f.eval m)}.Finite) (N H : ℕ) :
    count_interval_polynomial_values f k N H ≤ hfin.toFinset.card := by
  unfold count_interval_polynomial_values
  apply Finset.card_le_card
  intro m hm
  rw [Finset.mem_filter] at hm
  simpa using hm.2

theorem polynomial_counting_condition : polynomial_support_condition_25 := by
  intro h_loc_24452 hpos f hf k hk hloc
  have hc : 0 < polynomial_density f k := (hpos f hf k hk).2 hloc
  by_contra hinf
  have hfin : {m : ℤ | integer_degree_condition_1 k (f.eval m)}.Finite := Set.not_infinite.mp hinf
  obtain ⟨N₀, hN₀⟩ := h_loc_24452 f hf k hk 1 one_pos (polynomial_density f k / 2) (half_pos hc)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (hfin.toFinset.card : ℝ) / polynomial_density f k)
  set N := max N₀ M with hN
  have hbound := hN₀ N N (le_max_left _ _) (by rw [Real.rpow_one]) le_rfl
  have h_loc_18314 : (count_interval_polynomial_values f k N N : ℝ) ≤ hfin.toFinset.card := by
    exact_mod_cast truncated_count_le_finite_card hfin N N
  have hMN : (M : ℝ) ≤ N := by exact_mod_cast le_max_right N₀ M
  have hei_109 := (abs_le.mp hbound).1
  rw [div_lt_iff₀ hc] at hM
  nlinarith

end Corollaries_1
