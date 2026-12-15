import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsAevalCompatibleSpecialization_M00242

namespace Deduction_1

namespace graded_family_bound_2

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma complex_phase_mul (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    complex_phase_2 (a * b) = complex_phase_2 a * complex_phase_2 b := by
  unfold complex_phase_2
  rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne hb with h' | h'
  · have hab : 0 < a * b := mul_pos_of_neg_of_neg h h'
    simp [hab, not_lt.mpr h.le, not_lt.mpr h'.le]
  · have hab : a * b < 0 := mul_neg_of_neg_of_pos h h'
    simp [not_lt.mpr hab.le, not_lt.mpr h.le, h']
  · have hab : a * b < 0 := mul_neg_of_pos_of_neg h h'
    simp [not_lt.mpr hab.le, not_lt.mpr h'.le, h]
  · have hab : 0 < a * b := mul_pos h h'
    simp [hab, h, h']

private lemma phase_mul_self (r : ℝ) : complex_phase_2 r * complex_phase_2 r = 1 := by
  unfold complex_phase_2
  split_ifs <;> norm_num

private lemma norm_complex_phase_2 (r : ℝ) : ‖complex_phase_2 r‖ = 1 := by
  unfold complex_phase_2
  split_ifs <;> simp

theorem real_place_product_mul (A : Finset {v : InfinitePlace K // v.IsReal}) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) : real_place_product A (x * y) = real_place_product A x * real_place_product A y := by
  unfold real_place_product
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [map_mul]
  exact complex_phase_mul _ _ ((map_ne_zero _).mpr hx) ((map_ne_zero _).mpr hy)

theorem real_place_product_mul_self (A : Finset {v : InfinitePlace K // v.IsReal}) {x : K} (hx : x ≠ 0) :
    real_place_product A x * real_place_product A x = 1 := by
  unfold real_place_product
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ => phase_mul_self _

theorem norm_real_place_product (A : Finset {v : InfinitePlace K // v.IsReal}) {x : K} (hx : x ≠ 0) :
    ‖real_place_product A x‖ = 1 := by
  unfold real_place_product
  rw [norm_prod]
  exact Finset.prod_eq_one fun v _ => norm_complex_phase_2 _

theorem real_place_product_eq_one (x : K) : real_place_product (∅ : Finset {v : InfinitePlace K // v.IsReal}) x = 1 := by
  simp [real_place_product]

end graded_family_bound_2

end Deduction_1
