module
public import P.AffineRatioCover_M61271
public import P.Jump_M35996

@[expose] public section

namespace w_arith.number_field_absolute_value_condition_33
open w_arith.V.EffectiveForm_1

variable {G : ℕ → ℕ}

theorem cubic_le_fourth_iterate (h : Num_100 G) (b : ℕ) : 10 * (b + 1) ^ 3 ≤ G^[4] b := by
  have h₁ : b + 1 ≤ G^[2] b := h.up (i := 1) (by simpa using h.weight_lt_of_boundary_bound b) (by norm_num)
  have h₂ : 3 ≤ G^[2] b := le_trans (by norm_num) (h.thousand_le_majorant b)
  have h₃ : 10 ≤ G^[3] b := h.up (le_trans (by norm_num) (h.thousand_le_majorant b)) (by norm_num)
  exact h.mat_101 h₃ (h.pow_le_span_bounded_monomials h₁ h₂)

theorem degree_bound_le_iterate (h : Num_100 G) (n g : ℕ) : degreeBound_1 n g ≤ G^[5 * n] g := by
  induction n generalizing g with
  | zero => simp [degreeBound_1]
  | succ n ih =>
    have hs : degreeBound_1 n (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3 ≤ G^[5 * n + 1] (10 * (g + 1) ^ 3) :=
      h.lev_100 (ih _) (h.le_iterate_of_growth _ _)
    exact h.up (hs.trans (h.iterate_le_iterate_add_1 (5 * n + 1) (cubic_le_fourth_iterate h g))) (by omega)

theorem polynomial_support_condition_holds_3 : polynomial_support_condition_20 := by
  intro G G' blo_104 n g hn
  have h := blo_104.1
  have h₅ : 5 * g ≤ G^[99] g :=
    h.up (h.mat_101 (i := 2) (le_trans (by norm_num) (h.thousand_le_majorant g)) (h.le_iterate_of_growth 2 g)) (by norm_num)
  calc degreeBound_1 n g ≤ G^[5 * n] g := degree_bound_le_iterate h n g
    _ ≤ G^[5 * g] g := h.iterate_le_size_add_mul (by omega) le_rfl
    _ ≤ jump_1 G g := h.iterate_le_jump_2 h₅
    _ ≤ G' g := by simpa using blo_104.2 g

end w_arith.number_field_absolute_value_condition_33
