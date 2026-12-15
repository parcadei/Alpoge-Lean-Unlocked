module
public import P.UniformPolynomialBoundOfGrowth_M76072

@[expose] public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

open Polynomial Module Corollaries_1.Curves_1

private theorem squarefree_ne_square_of_pos_degree {f g : ℚ[X]} (hf : Squarefree f) (hd : 0 < f.natDegree) :
    g ^ 2 ≠ f := by
  rintro rfl
  rw [natDegree_pow, natDegree_eq_zero_of_isUnit (hf g (sq g).symm.dvd)] at hd
  exact hd.false

private theorem irreducible_quadratic_of_squarefree {f : ℚ[X]} (hf : Squarefree f) (hd : 0 < f.natDegree) :
    Irreducible (X ^ 2 - C f : ℚ[X][X]) := by
  have hm : (X ^ 2 - C f : ℚ[X][X]).Monic := monic_X_pow_sub_C f two_ne_zero
  have h2 : (X ^ 2 - C f : ℚ[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three h2.ge (by rw [h2]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun g hg => ?_
  rw [mem_roots hm.ne_zero, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hg
  exact squarefree_ne_square_of_pos_degree hf hd hg

private theorem sextic_quadratic_degree_bound {f : ℚ[X]} (hf : f.natDegree = 6) :
    DegreeLe_1 (X ^ 2 - C f : ℚ[X][X]) 6 := by
  refine ⟨by rw [natDegree_X_pow_sub_C]; norm_num, fun i => ?_⟩
  rw [coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> simp_all

private theorem quadratic_zero_set_eq (f : ℚ[X]) :
    {p : ℚ × ℚ | (X ^ 2 - C f : ℚ[X][X]).evalEval p.1 p.2 = 0} = polynomial_solution_set 2 f := by
  ext p
  simp [polynomial_solution_set, sub_eq_zero, evalEval_C]

theorem polynomial_field_condition_holds_2 : uniform_polynomial_bound_of_growth := by
  intro h_arg_12706 h_arg_991 G h_arg_12104 f hf hsq
  have hd : 0 < f.natDegree := by omega
  obtain ⟨K, _, _, t, y, hm⟩ := h_arg_12706 ℚ (X ^ 2 - C f) (irreducible_quadratic_of_squarefree hsq hd)
    (by rw [natDegree_X_pow_sub_C]; norm_num)
  obtain ⟨hc, hg⟩ := h_arg_991 ℚ K f t y hsq hf hm
  have h := h_arg_12104 6 ℚ K (X ^ 2 - C f) t y hc hg hm (sextic_quadratic_degree_bound hf)
    (monic_X_pow_sub_C f two_ne_zero).isPrimitive
  rwa [quadratic_zero_set_eq, finrank_self] at h

end Corollaries_1.ArithmeticHeights_1
