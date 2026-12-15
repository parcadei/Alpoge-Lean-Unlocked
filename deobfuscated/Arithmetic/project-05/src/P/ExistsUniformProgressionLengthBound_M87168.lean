module
public import P.EventuallyCombinatorialBoundSqLtCube_M81852
public import P.BoundedIndexOfSmallCombinatorialBound_M76717
public import P.FactorialDivHalfFactorialSqPos_M09254

@[expose] public section

namespace Corollaries_1

theorem exists_uniform_progression_length_bound (hF : separable_polynomial_radical_lower_bound) :
    ∃ k₀ : ℕ, ∀ n d k y l : ℕ, admissible_counting_parameters n d k y l → k < k₀ := by
  obtain ⟨k₁, h₁⟩ := eventually_combinatorial_bound_sq_lt_cube hF
  obtain ⟨K₃, h₃⟩ := bounded_index_of_small_combinatorial_bound
  obtain ⟨K₂, h₂⟩ := exists_length_bound_of_square_product
  refine ⟨max k₁ (max K₂ K₃), fun n d k y l h => ?_⟩
  by_contra hk
  rw [not_lt] at hk
  have hH := h₁ n d k y l h (le_trans (le_max_left _ _) hk)
  obtain ⟨hn, hd, hnd, hl, hy⟩ := h
  rcases Nat.lt_or_ge l 3 with h_loc_12444 | h_loc_12444
  · obtain rfl : l = 2 := by omega
    have h2 := h₂ n d k y hn hd hnd hy hH
    have : K₂ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    omega
  · have h3 := h₃ n d k y l ⟨hn, hd, hnd, hl, hy⟩ h_loc_12444 hH
    have : K₃ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    omega

end Corollaries_1
