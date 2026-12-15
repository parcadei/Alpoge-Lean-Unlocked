import P.RegularityHypothesis_M42059

namespace w_arith.AbelianHeights_1

private theorem twice_ack_five_le_ack_seven (n : ℕ) : 2 * ack 5 n ≤ ack 7 n := by
  have h : ack 2 (ack 5 n) < ack (max 2 5 + 2) n := ack_ack_lt_ack_max_add_two 2 5 n
  rw [ack_two] at h
  have : max 2 5 + 2 = 7 := rfl
  rw [this] at h
  omega

theorem natural_growth_bound_2 : regularity_hypothesis_1 := by
  intro g
  have h_loc_11894 : NumberFieldEmbeddings_1.core_dimension_bound g ≤ ack 5 (g + 5) := (NumberFieldEmbeddings_1.exists_ackermann_bounds le_rfl).1 g
  change 2 * NumberFieldEmbeddings_1.core_dimension_bound g ≤ ack 10 (g + 5)
  calc 2 * NumberFieldEmbeddings_1.core_dimension_bound g ≤ 2 * ack 5 (g + 5) := Nat.mul_le_mul_left 2 h_loc_11894
    _ ≤ ack 7 (g + 5) := twice_ack_five_le_ack_seven _
    _ ≤ ack 10 (g + 5) := ack_mono_left _ (by decide)

end w_arith.AbelianHeights_1
