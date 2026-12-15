module
public import P.FilteredFinsetCondition_M01028

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

namespace squarefree_gap_tail_decomposition

theorem squarefree_cutoff_count_eq (N g : ℕ) :
    ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ prime_cutoff_1 m = g}.ncard) =
      ((Finset.Icc 1 N).filter (fun m => Squarefree m ∧ prime_cutoff_1 m = g)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext m
  simp [and_assoc]

theorem sum_group_by_prime_cutoff (hB : filtered_finset_condition) (A : ℝ) (G N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N with Squarefree m ∧ prime_cutoff_1 m ≤ G, (prime_cutoff_1 m : ℝ) ^ A =
      ∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A *
        ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ prime_cutoff_1 m = g}.ncard : ℝ) := by
  set s := (Finset.Icc 1 N).filter (fun m => Squarefree m ∧ prime_cutoff_1 m ≤ G)
  have hmaps : ∀ m ∈ s, prime_cutoff_1 m ∈ Finset.Icc 1 G := by
    intro m hm
    obtain ⟨hm1, -, thr_100⟩ : m ∈ Finset.Icc 1 N ∧ Squarefree m ∧ prime_cutoff_1 m ≤ G := by
      simpa [s] using hm
    exact Finset.mem_Icc.2 ⟨(hB m (Finset.mem_Icc.1 hm1).1).1, thr_100⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun g hg => ?_
  have h_le_7478 : g ≤ G := (Finset.mem_Icc.1 hg).2
  rw [Finset.sum_congr rfl (g := fun _ => (g : ℝ) ^ A) (fun m hm => by
    rw [(Finset.mem_filter.1 hm).2]), Finset.sum_const, nsmul_eq_mul, mul_comm, squarefree_cutoff_count_eq]
  congr 3
  ext m
  simp only [s, Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, h2, -⟩, h4⟩
    exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩
    exact ⟨⟨h1, h2, h4 ▸ h_le_7478⟩, h4⟩

end squarefree_gap_tail_decomposition

open squarefree_gap_tail_decomposition in
theorem squarefree_gap_tail_decomposition_1 : squarefree_gap_tail_decomposition := by
  intro h_loc_5482 hB A G N
  rw [h_loc_5482, ← sum_group_by_prime_cutoff hB, ← add_div]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 1 N).filter (fun m => Squarefree m)) (fun m => prime_cutoff_1 m ≤ G)]
  simp only [Finset.filter_filter, not_le]

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
