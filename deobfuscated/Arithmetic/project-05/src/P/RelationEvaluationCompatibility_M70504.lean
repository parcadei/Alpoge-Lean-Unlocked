module
public import P.ScaledPowLtFactorial_M65462

public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open scoped Nat

namespace count_threshold_of_uniform_bound

theorem relation_evaluation_compatibility (m : ℕ) (s : Finset ℕ) (hs : 2 ≤ s.card)
    (h_loc_8553 : ∀ a ∈ s, ∀ b ∈ s, b ≤ a + m) :
    ∃ D : Finset ℕ, D ⊆ Finset.range (m + 1) ∧ D.card = s.card ∧
      ∃ x ∈ s, ∏ d ∈ D, (x + d) = ∏ a ∈ s, a := by
  have eva_108 : s.Nonempty := Finset.card_pos.1 (by omega)
  have stable_subspace_of_commuting_span : ∀ a ∈ s, s.min' eva_108 ≤ a := fun a ha => s.min'_le a ha
  have hinj : Set.InjOn (fun a => a - s.min' eva_108) (s : Set ℕ) := by
    intro a ha b hb hab
    have := stable_subspace_of_commuting_span a ha
    have := stable_subspace_of_commuting_span b hb
    simp only at hab
    omega
  refine ⟨s.image (fun a => a - s.min' eva_108), ?_, Finset.card_image_of_injOn hinj,
    s.min' eva_108, s.min'_mem eva_108, ?_⟩
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hd
    have := h_loc_8553 _ (s.min'_mem eva_108) a ha
    rw [Finset.mem_range]
    omega
  · rw [Finset.prod_image hinj]
    exact Finset.prod_congr rfl fun a ha => Nat.add_sub_cancel' (stable_subspace_of_commuting_span a ha)

theorem one_le_of_mem_factorial_product (s : Finset ℕ) (n : ℕ) (height_bound_prod : ∏ a ∈ s, a = n !) {x : ℕ}
    (hx : x ∈ s) : 1 ≤ x := by
  by_contra h0
  have house_zero_2 : ∏ a ∈ s, a = 0 := Finset.prod_eq_zero (i := x) hx (by omega)
  rw [height_bound_prod] at house_zero_2
  exact (Nat.factorial_pos n).ne' house_zero_2

end count_threshold_of_uniform_bound

open count_threshold_of_uniform_bound in
theorem count_threshold_of_bound : count_threshold_of_uniform_bound := by
  intro K hK m n hn s hs height_bound_prod
  by_contra h_le_8549
  push Not at h_le_8549
  obtain ⟨D, hsub, hcard, x, hx, hD⟩ := relation_evaluation_compatibility m s hs fun a ha b hb => h_le_8549 a ha b hb
  have hle := hK m s.card hs D hsub hcard x n (one_le_of_mem_factorial_product s n height_bound_prod hx) (hD.trans height_bound_prod)
  have hlt : s.card < m + 2 := by
    have := Finset.card_le_card hsub
    rw [Finset.card_range, hcard] at this
    omega
  have hsum := Finset.single_le_sum (f := fun k => logarithmic_card_bound m k (K (k - 1)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hlt)
  unfold iterated_size_bound_1 at hn
  omega

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
