import P.PolynomialLogHeightBound_M33156

namespace w_arith.FieldPointFunctor.ArithmeticDegree
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error

private theorem recursive_complexity_bound_mono (special_linear : number_field_extension_condition_5) (F : Type) [Field F] [NumberField F] {B B' : ℕ}
    (h : B ≤ B') : recursive_complexity_bound B F ≤ recursive_complexity_bound B' F := by
  obtain ⟨-, hL⟩ := special_linear F
  obtain ⟨h1, hB, hm⟩ := hL B
  obtain ⟨-, hB', -⟩ := hL B'
  rw [hB, hB']
  exact mul_le_mul (by exact_mod_cast h) (hm B' h) (by linarith) (Nat.cast_nonneg _)

private theorem le_recursive_complexity_bound (special_linear : number_field_extension_condition_5) (F : Type) [Field F] [NumberField F] (B : ℕ) :
    (B : ℝ) ≤ recursive_complexity_bound B F := by
  obtain ⟨-, hL⟩ := special_linear F
  obtain ⟨h1, hB, -⟩ := hL B
  rw [hB]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1

private theorem mul_recursive_complexity_le (special_linear : number_field_extension_condition_5) (F : Type) [Field F] [NumberField F] (B c : ℕ) :
    (c : ℝ) * recursive_complexity_bound B F ≤ recursive_complexity_bound (c * B) F := by
  obtain ⟨-, hL⟩ := special_linear F
  obtain ⟨-, hB, hm⟩ := hL B
  obtain ⟨-, h_loc_13642, -⟩ := hL (c * B)
  rw [hB, h_loc_13642, ← mul_assoc]
  push_cast
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    simp
  · exact mul_le_mul_of_nonneg_left (hm _ (Nat.le_mul_of_pos_left B hc)) (by positivity)

theorem recursive_complexity_step (special_linear : number_field_extension_condition_5) (F : Type) [Field F] [NumberField F] {m R a b : ℕ}
    (h : 2 * (m * a + (m + 2) * R) ≤ b) : (m : ℝ) * recursive_complexity_bound a F + (m + 2) * R ≤ recursive_complexity_bound b F := by
  set s := m * a + (m + 2) * R
  have h1 : (m : ℝ) * recursive_complexity_bound a F ≤ recursive_complexity_bound s F :=
    (mul_recursive_complexity_le special_linear F a m).trans (recursive_complexity_bound_mono special_linear F (Nat.le_add_right _ _))
  have h2 : ((m : ℝ) + 2) * R ≤ recursive_complexity_bound s F := by
    have := le_recursive_complexity_bound special_linear F ((m + 2) * R)
    push_cast at this
    exact this.trans (recursive_complexity_bound_mono special_linear F (Nat.le_add_left _ (m * a)))
  have h3 : ((2 : ℕ) : ℝ) * recursive_complexity_bound s F ≤ recursive_complexity_bound b F :=
    (mul_recursive_complexity_le special_linear F s 2).trans (recursive_complexity_bound_mono special_linear F h)
  push_cast at h3
  linarith

theorem recursive_complexity_nonneg (special_linear : number_field_extension_condition_5) (F : Type) [Field F] [NumberField F] (B : ℕ) : 0 ≤ recursive_complexity_bound B F :=
  (Nat.cast_nonneg B).trans (le_recursive_complexity_bound special_linear F B)

end w_arith.FieldPointFunctor.ArithmeticDegree
