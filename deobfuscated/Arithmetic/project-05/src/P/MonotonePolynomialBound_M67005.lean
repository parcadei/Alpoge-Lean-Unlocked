module
public import P.MonotonePolynomialThreshold_M10450
public import P.FactorialDivHalfFactorialSqPos_M51508
public import P.IndexLtSixtyFourOfSmallBound_M60184

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Polynomial

def max_cutoff_weight_and_sixty_four (c : ℕ) : ℕ := max (polynomial_cutoff_1 c) (max max_small_polynomial_log_bounds 64)

theorem monotone_polynomial_bound : Monotone max_cutoff_weight_and_sixty_four :=
  fun _ _ hab => max_le_max (monotone_polynomial_threshold hab) le_rfl

theorem primrec_polynomial_bound_4 : Primrec max_cutoff_weight_and_sixty_four :=
  Primrec.nat_max.comp primrec_polynomial_threshold_1 (Primrec.const _)

theorem index_lt_polynomial_bound {K : ℕ → ℕ → ℕ → ℕ} (hK : joint_polynomial_bound_condition K) {n d k y l : ℕ}
    (h : admissible_counting_parameters n d k y l) : k < max_cutoff_weight_and_sixty_four (K 30 (600 ^ 30) 1) := by
  by_contra hk
  rw [not_lt] at hk
  have hH := combinatorial_bound_sq_lt_cube hK h (le_trans (le_max_left _ _) hk)
  obtain ⟨hn, hd, hnd, hl, hy⟩ := h
  rcases Nat.lt_or_ge l 3 with h_loc_12444 | h_loc_12444
  · obtain rfl : l = 2 := by omega
    have h2 := progression_length_lt_of_sq_lt_cube        hn hd hnd hy hH
    have : max_small_polynomial_log_bounds ≤          k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    omega
  · have h3 := index_lt_sixty_four_of_small_bound ⟨hn, hd, hnd, hl, hy⟩ h_loc_12444 hH
    have : 64 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    omega

end Corollaries_1
