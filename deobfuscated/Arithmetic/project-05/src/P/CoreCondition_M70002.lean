module

public import P.UniformIntegerCondition_M02737

@[expose] public section

namespace Corollaries_1

private lemma exists_sequence_initial_square {M : ℕ}
    (hM : ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, integer_sequence_condition_2 M x u ∧ u 0 = y) (x : ℤ) :
    ∃ u : ℕ → ℤ, integer_sequence_condition_2 M x u ∧ u 0 = x ^ 2 :=
  (hM x (x ^ 2)).1 rfl

private lemma initial_term_eq_square {M : ℕ}
    (hM : ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, integer_sequence_condition_2 M x u ∧ u 0 = y) {x : ℤ}
    {u : ℕ → ℤ} (hu : integer_sequence_condition_2 M x u) : u 0 = x ^ 2 :=
  (hM x (u 0)).2 ⟨u, hu, rfl⟩

theorem core_condition_26 : effective_bound_condition_3 := by
  intro M₀ h_loc_3537
  have hM := h_loc_3537 M₀ le_rfl
  intro x y z
  constructor
  · rintro rfl
    obtain ⟨u, hu, hu0⟩ := exists_sequence_initial_square hM (x + y)
    obtain ⟨v, wed_100, height_cons_one_le_sum⟩ := exists_sequence_initial_square hM x
    obtain ⟨w, hw, hw0⟩ := exists_sequence_initial_square hM y
    exact ⟨u, v, w, hu, wed_100, hw, by rw [hu0, height_cons_one_le_sum, hw0]; ring⟩
  · rintro ⟨u, v, w, hu, wed_100, hw, h⟩
    rw [initial_term_eq_square hM hu,
      initial_term_eq_square hM wed_100,
      initial_term_eq_square hM hw] at h
    have h2 : 2 * (x * y) = 2 * z := by linear_combination h
    exact mul_left_cancel₀ two_ne_zero h2

end Corollaries_1
