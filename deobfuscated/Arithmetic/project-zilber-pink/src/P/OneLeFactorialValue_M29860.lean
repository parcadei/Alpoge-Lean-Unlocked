module
public import P.AbsoluteValueConditionZero_M41261
public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.Topology.Algebra.Ring.Basic

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests

namespace inv_factorial_bound_mono

variable {L : Type} [Field L] [CharZero L] (w : AbsoluteValue L ℝ)

theorem factorial_abs_pos (m : ℕ) : 0 < w (m.factorial : L) :=
  w.pos (Nat.cast_ne_zero.mpr m.factorial_ne_zero)

omit [CharZero L] in
theorem factorial_abs_antitone (h : ∀ n : ℕ, w (n : L) ≤ 1) {m d : ℕ} (h_le_3771 : m ≤ d) :
    w (d.factorial : L) ≤ w (m.factorial : L) := by
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial h_le_3771
  rw [hk, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.nonneg _) (h k)

theorem one_le_nat_abs_of_archimedean (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) {n : ℕ} (hn : 0 < n) : 1 ≤ w (n : L) := by
  rcases Nat.lt_or_ge 1 n with hn1 | hn1
  · have hq : ¬ ∀ k : ℕ, (w.comp (Rat.castHom L).injective) (k : ℚ) ≤ 1 := by
      simpa using h
    simpa using (Rat.AbsoluteValue.one_lt_of_not_bounded hq hn1).le
  · obtain rfl : n = 1 := by omega
    simp

theorem one_le_factorial_value (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) (m : ℕ) :
    1 ≤ w (m.factorial : L) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, map_mul]
    exact one_le_mul_of_one_le_of_one_le (one_le_nat_abs_of_archimedean w h k.succ_pos) ih

end inv_factorial_bound_mono

open inv_factorial_bound_mono in
theorem inverse_factorial_bound_mono : inv_factorial_bound_mono := by
  intro L _ _ w m d h_le_3771
  by_cases h : ∀ n : ℕ, w (n : L) ≤ 1
  · exact max_le_max le_rfl
      (inv_anti₀ (factorial_abs_pos w d) (factorial_abs_antitone w h h_le_3771))
  · rw [max_eq_left (inv_le_one_of_one_le₀ (one_le_factorial_value w h m)),
      max_eq_left (inv_le_one_of_one_le₀ (one_le_factorial_value w h d))]

end w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests
