module
public import P.EffectivePrimeSquareSelection_M32268
public import P.MemSquarefreeGapIff_M35949

@[expose] public section

noncomputable section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open squarefree_gap_count_bound_1

namespace effective_gap_count_bound

theorem one_le_prime_parameter (c : ℕ → ℕ → ℕ) (k : ℕ) : 1 ≤ prime_family_step c k := by
  unfold prime_family_step
  omega

theorem ten_le_prime_cutoff (k : ℕ) : 10 ≤ prime_degree_bound k := by
  unfold prime_degree_bound
  omega

theorem scaled_pow_le_prime_bound (k : ℕ) : 5 * (20 * (60 * k : ℝ)) ^ k ≤ (prime_index_bound k : ℝ) := by
  have h : (20 * (60 * k : ℝ)) = 1200 * k := by ring
  have hpos : (0 : ℝ) ≤ 2 * (prime_degree_bound k : ℝ) ^ k := by positivity
  unfold prime_index_bound
  push_cast
  rw [h]
  linarith

theorem twice_cutoff_pow_le_prime_bound (k : ℕ) : 2 * (prime_degree_bound k : ℝ) ^ k ≤ (prime_index_bound k : ℝ) := by
  have hpos : (0 : ℝ) ≤ 5 * (1200 * k : ℝ) ^ k := by positivity
  unfold prime_index_bound
  push_cast
  linarith

end effective_gap_count_bound

open effective_gap_count_bound in
theorem effective_gap_count_estimate : effective_gap_count_bound := by
  intro c hB h_loc_20917 h_loc_9780 hInv k hk x t hx ht
  have hx1 : 1 ≤ x := (one_le_prime_parameter c k).trans hx
  rw [squarefree_cutoff_count_eq]
  have h_lt_269 : (0 : ℝ) < (t : ℝ) ^ k := by
    have : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    positivity
  have h_loc_23052 : (0 : ℝ) ≤ x := by positivity
  by_cases h_loc_16547 : prime_degree_bound k ≤ t
  · calc _ ≤ 5 * (20 * (60 * k : ℝ)) ^ k * x / (t : ℝ) ^ k :=
          exists_configuration_of_squarefree_gap h_loc_20917 h_loc_9780 hInv k (prime_family_step c k) (prime_degree_bound k) (hB k hk) x t hx hx1
            h_loc_16547 ((ten_le_prime_cutoff k).trans h_loc_16547)
      _ ≤ _ := by gcongr; exact scaled_pow_le_prime_bound k
  · have hc : ((prime_window_3 x t).card : ℝ) ≤ 2 * x := by
      exact_mod_cast card_window_le_twice x t hx1
    have exists_spanning_coordinates : (t : ℝ) ^ k ≤ (prime_degree_bound k : ℝ) ^ k := by
      gcongr
      exact_mod_cast (by omega : t ≤ prime_degree_bound k)
    calc _ ≤ (2 * x : ℝ) := hc
      _ ≤ 2 * (prime_degree_bound k : ℝ) ^ k * x / (t : ℝ) ^ k := by
          rw [le_div_iff₀ h_lt_269]
          nlinarith
      _ ≤ _ := by gcongr; exact twice_cutoff_pow_le_prime_bound k

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
