module
public import P.FiniteMeasureCondition_M74365

@[expose] public section

namespace Corollaries_1.PrimeWeights_3

private lemma finite_of_card_le {α : Type*} {s : Set α} (B : ℝ)
    (h : ∀ t : Finset α, (t : Set α) ⊆ s → (t.card : ℝ) ≤ B) : s.Finite := by
  by_contra hs
  obtain ⟨t, polynomial_criterion_of_level_bounds, htc⟩ := Set.Infinite.exists_subset_card_eq hs (⌈B⌉₊ + 1)
  have hB := h t polynomial_criterion_of_level_bounds
  rw [htc] at hB
  push_cast at hB
  linarith [Nat.le_ceil B]

theorem finite_set_measure_bound_1 : finite_measure_condition_4 := by
  intro C h_loc_1609 h_loc_13026 filtered_interpolant h_loc_2340 σ hσ n X hX
  set P : Set (ℤ × ℤ) := {q | szpiro_pair_condition q.1 q.2 ∧ 0 < σ * weierstrass_invariant q.1 q.2 ∧
    ((σ * weierstrass_invariant q.1 q.2 : ℤ) : ℝ) ≤ X}
  set T₁ : Set (ℤ × ℤ) := {q | q ∈ integer_pair_region σ X (X ^ 2) ∧ szpiro_pair_condition q.1 q.2}
  set T₂ : Set (ℤ × ℤ) := {q | q ∈ P ∧ X ^ 2 < ((|q.1| ^ 3 : ℤ) : ℝ)}
  have hT₁ : T₁.Finite := (filtered_interpolant σ X (X ^ 2)).subset fun q hq => hq.1
  have hbound : ∀ t : Finset (ℤ × ℤ), (t : Set (ℤ × ℤ)) ⊆ T₂ →
      (t.card : ℝ) ≤ C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := fun t ht =>
    h_loc_2340 σ hσ n X hX t fun q hq => ⟨(ht hq).1.1, (ht hq).1.2.1, (ht hq).1.2.2, (ht hq).2⟩
  have hT₂ : T₂.Finite := finite_of_card_le _ hbound
  have hsplit : P = T₁ ∪ T₂ := by
    ext q
    simp only [P, T₁, T₂, integer_pair_region, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h_loc_10644, hpos, hle⟩
      rcases le_or_gt ((|q.1| ^ 3 : ℤ) : ℝ) (X ^ 2) with h | h
      · exact Or.inl ⟨⟨hpos, hle, h⟩, h_loc_10644⟩
      · exact Or.inr ⟨⟨h_loc_10644, hpos, hle⟩, h⟩
    · rintro (⟨⟨hpos, hle, -⟩, h_loc_10644⟩ | ⟨hP, -⟩)
      · exact ⟨h_loc_10644, hpos, hle⟩
      · exact hP
  have hdisj : Disjoint T₁ T₂ :=
    Set.disjoint_left.mpr fun q h₁ h₂ => (not_lt.mpr h₁.1.2.2) h₂.2
  have hP : P.Finite := hsplit ▸ hT₁.union hT₂
  refine ⟨hP.toFinset, fun q => hP.mem_toFinset, ?_⟩
  have hcard : (hP.toFinset.card : ℝ) = T₁.ncard + T₂.ncard := by
    rw [← Set.ncard_eq_toFinset_card P hP, hsplit, Set.ncard_union_eq hdisj hT₁ hT₂]
    push_cast
    rfl
  have h_loc_8619 : (T₂.ncard : ℝ) ≤ C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := by
    rw [Set.ncard_eq_toFinset_card T₂ hT₂]
    exact hbound _ (by simp)
  have hc : real_weight_of_int σ ≤ 1 := (h_loc_13026 σ hσ).2.2.1
  have ten_101 : X ^ ((2 : ℝ) / 3) ≤ X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hX (le_add_of_nonneg_right (by positivity))
  have h_le_2078 : 0 ≤ X ^ ((2 : ℝ) / 3) := by positivity
  have hreg := h_loc_1609 σ hσ X hX
  rw [hcard, derived_measure_bound]
  push_cast
  calc |(T₁.ncard : ℝ) + T₂.ncard - real_weight_of_int σ / prime_measure_scale_1 * X ^ ((5 : ℝ) / 6)|
      ≤ |(T₁.ncard : ℝ) - real_weight_of_int σ / prime_measure_scale_1 * X ^ ((5 : ℝ) / 6)| + T₂.ncard := by
        rw [add_sub_right_comm]
        refine (abs_add_le _ _).trans ?_
        rw [Nat.abs_cast]
    _ ≤ (512 * real_weight_of_int σ + 20) * X ^ ((2 : ℝ) / 3) +
        C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := add_le_add hreg h_loc_8619
    _ ≤ (1044 + C n) * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := by
        nlinarith

end Corollaries_1.PrimeWeights_3
