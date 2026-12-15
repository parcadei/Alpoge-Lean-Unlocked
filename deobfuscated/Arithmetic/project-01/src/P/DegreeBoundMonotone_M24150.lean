import P.RecursiveBoundWithFourfoldIterate_M63639

namespace w_arith.FixedDegree_1

namespace iterated_height_le_exp_recursive_degree

theorem degree_bound_monotone (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    recursive_bound_with_fourfold_iterate d n L ≤ recursive_bound_with_fourfold_iterate d n L' := by
  unfold recursive_bound_with_fourfold_iterate hei_104
  gcongr

end iterated_height_le_exp_recursive_degree

theorem polynomial_family_degree : iterated_height_le_exp_recursive_degree := by
  intro d n s
  induction s with
  | zero => intro L; simp [iterated_height_bound]
  | succ s ih =>
    intro L
    have hL : L + log_height_bound_1 d + s * log_height_bound_1 d = L + (s + 1) * log_height_bound_1 d := by ring
    refine max_le ?_ ?_
    · exact Nat.pow_le_pow_right (by norm_num)
        (iterated_height_le_exp_recursive_degree.degree_bound_monotone d n (by omega))
    · simpa [hL] using ih (L + log_height_bound_1 d)

end w_arith.FixedDegree_1
