module
public import P.DerivationComplementOfBracket_M55143

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

theorem zmod_two_by_two_matrix_condition.commuting_matrix_eq_linear_combination (blo_104 : zmod_two_by_two_matrix_condition J) {α : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : α * J = J * α) :
    ∃ x y : ZMod p, α = x • 1 + y • J := by
  have hb : J 0 1 ≠ 0 := left_ne_zero_of_mul (zmod_two_by_two_matrix_condition.off_diagonal_product_ne_zero blo_104)
  have hd : J 1 1 = -J 0 0 := by
    have := blo_104.1
    rw [trace_fin_two] at this
    linear_combination this
  have symplectic_entry_eq_dot_product := congrFun (congrFun h 0) 0
  have h_loc_17818 := congrFun (congrFun h 0) 1
  simp only [mul_apply, Fin.sum_univ_two, hd] at symplectic_entry_eq_dot_product h_loc_17818
  refine ⟨α 0 0 - J 0 0 * α 0 1 / J 0 1, α 0 1 / J 0 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hd] <;> field_simp
  · ring
  · linear_combination -symplectic_entry_eq_dot_product
  · linear_combination -h_loc_17818

theorem zmod_two_by_two_matrix_condition.traces_zero_of_anticommute (blo_104 : zmod_two_by_two_matrix_condition J) {α : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : α * J = -(J * α)) : α.trace = 0 ∧ (α * J).trace = 0 := by
  have hb : J 0 1 ≠ 0 := left_ne_zero_of_mul (zmod_two_by_two_matrix_condition.off_diagonal_product_ne_zero blo_104)
  have hd : J 1 1 = -J 0 0 := by
    have := blo_104.1
    rw [trace_fin_two] at this
    linear_combination this
  have h' : α * J + J * α = 0 := by rw [h, neg_add_cancel]
  have symplectic_entry_eq_dot_product := congrFun (congrFun h' 0) 0
  have h_loc_17818 := congrFun (congrFun h' 0) 1
  simp only [Matrix.add_apply, Matrix.zero_apply, mul_apply, Fin.sum_univ_two, hd] at symplectic_entry_eq_dot_product h_loc_17818
  have ht : α 0 0 + α 1 1 = 0 := by
    have : J 0 1 * (α 0 0 + α 1 1) = 0 := by linear_combination h_loc_17818
    exact (mul_eq_zero.mp this).resolve_left hb
  refine ⟨by rw [trace_fin_two]; exact ht, ?_⟩
  rw [trace_fin_two]
  simp only [mul_apply, Fin.sum_univ_two, hd]
  linear_combination symplectic_entry_eq_dot_product - J 0 0 * ht

end Corollaries_1.SubspaceDegree
