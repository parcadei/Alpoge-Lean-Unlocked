import P.PrimitiveElementConstant_M44652

section

open scoped BigOperators
noncomputable section
namespace w_arith
namespace NumberFieldMvPolynomial_2
open Ari_102 MvPolynomial NumberField

section House
variable {F : Type} [Field F] [NumberField F]

theorem mul_comp_group_hom (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem house_nonneg_1 (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _

theorem sum_mul_pow_eq_pow_mul_sum {α : Type} (s : Finset α) (f : α → F) : house (∑ a ∈ s, f a) ≤ ∑ a ∈ s,
    house (f a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _

theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp

theorem bounded_field_representation_one : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this

theorem ten_101 (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using bounded_field_representation_one
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (mul_comp_group_hom _ _).trans (mul_le_mul_of_nonneg_right ih (house_nonneg_1 _))

end House

end NumberFieldMvPolynomial_2

end w_arith
