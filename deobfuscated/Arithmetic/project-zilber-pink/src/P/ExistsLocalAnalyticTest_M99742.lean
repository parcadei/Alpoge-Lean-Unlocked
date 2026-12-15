import P.ExistsMultipleOfEigenvalueMem_M33426

set_option autoImplicit false
set_option synthInstance.maxSize 4000
namespace finite_scale_index.bounded_affine_hypersurface_realization.T
open Matrix Finset finite_scale_index.LT.R CartanMatrix

def exists_local_analytic_test (n : ℕ) (L : List (List ℤ)) (h : (L.map (aeval_mem_span_of_quotient_span n)).Nodup := by decide +kernel) : Finset (coefficient_family_condition_1 n) := ⟨L.map (aeval_mem_span_of_quotient_span n), h⟩
def dominates_ackermann_of_graded_generators := exists_local_analytic_test 6
  [[0,0,0,0,0,0],[0,0,0,0,0,1],[0,0,0,0,1,1],[0,0,0,1,1,1],[0,1,0,1,1,1],[0,0,1,1,1,1],[0,1,1,1,1,1],[1,0,1,1,1,1],
   [1,1,1,1,1,1],[0,1,1,2,1,1],[1,1,1,2,1,1],[0,1,1,2,2,1],[1,1,2,2,1,1],[1,1,1,2,2,1],[0,1,1,2,2,2],[1,1,2,2,2,1],
   [1,1,1,2,2,2],[1,1,2,3,2,1],[1,1,2,2,2,2],[1,2,2,3,2,1],[1,1,2,3,2,2],[1,2,2,3,2,2],[1,1,2,3,3,2],[1,2,2,3,3,2],
   [1,2,2,4,3,2],[1,2,3,4,3,2],[2,2,3,4,3,2]]
def inv_seven_mem_valuation_subring := exists_local_analytic_test 7
  [[0,0,0,0,0,0,0],[0,0,0,0,0,0,1],[0,0,0,0,0,1,1],[0,0,0,0,1,1,1],[0,0,0,1,1,1,1],[0,1,0,1,1,1,1],[0,0,1,1,1,1,1],
   [0,1,1,1,1,1,1],[1,0,1,1,1,1,1],[1,1,1,1,1,1,1],[0,1,1,2,1,1,1],[1,1,1,2,1,1,1],[0,1,1,2,2,1,1],[1,1,2,2,1,1,1],
   [1,1,1,2,2,1,1],[0,1,1,2,2,2,1],[1,1,2,2,2,1,1],[1,1,1,2,2,2,1],[0,1,1,2,2,2,2],[1,1,2,3,2,1,1],[1,1,2,2,2,2,1],
   [1,1,1,2,2,2,2],[1,2,2,3,2,1,1],[1,1,2,3,2,2,1],[1,1,2,2,2,2,2],[1,2,2,3,2,2,1],[1,1,2,3,3,2,1],[1,1,2,3,2,2,2],
   [1,2,2,3,3,2,1],[1,2,2,3,2,2,2],[1,1,2,3,3,2,2],[1,2,2,4,3,2,1],[1,2,2,3,3,2,2],[1,1,2,3,3,3,2],[1,2,3,4,3,2,1],
   [1,2,2,4,3,2,2],[1,2,2,3,3,3,2],[2,2,3,4,3,2,1],[1,2,3,4,3,2,2],[1,2,2,4,3,3,2],[2,2,3,4,3,2,2],[1,2,3,4,3,3,2],
   [1,2,2,4,4,3,2],[2,2,3,4,3,3,2],[1,2,3,4,4,3,2],[2,2,3,4,4,3,2],[1,2,3,5,4,3,2],[2,2,3,5,4,3,2],[1,3,3,5,4,3,2],
   [2,3,3,5,4,3,2],[2,2,4,5,4,3,2],[2,3,4,5,4,3,2],[2,3,4,6,4,3,2],[2,3,4,6,5,3,2],[2,3,4,6,5,4,2],[2,3,4,6,5,4,3]]
theorem matrix_family_of_nonzero_e_six {𝓜 : Set (coefficient_family_condition_1 6)} (h : AnalyticParametrization E₆) (m : ∀ μ ∈ 𝓜, LabelledRowArray E₆ μ) (z : ∃ x ∈ 𝓜, x ≠ 0) : integer_matrix_family_condition E₆ 𝓜 := by
  have a : E₆ *ᵥ ![2, 0, 4, 3, 2, 1] = (3 : ℤ) • ![0, -1, 1, 0, 0, 0] := by decide +kernel
  refine scale_upper_bound _ (fun x _ => exists_multiple_of_eigenvalue_mem (.inr rfl) a (b := ![-1, 0, 1, 0, -1, 1])
    (V := !![2, 1, 1, 2, 2, 0; 1, 2, 2, 3, 2, 1; 3, 2, 2, 4, 4, 0; 3, 3, 3, 6, 5, 1; 2, 2, 2, 4, 4, 1; 1, 1, 1, 2, 2, 1]) (by decide +kernel) x) fun 𝓝 l c => ?_
  have e : univ.image ![5, 4, 3, 2, 0] = univ.erase (1 : Fin 6) := by decide +kernel
  exact h.labelled_row_relation (j := 1) (ϖ := Pi.single 5 1) (θ := ![1, 2, 2, 3, 2, 1]) (s := dominates_ackermann_of_graded_generators) (col := {0, 3, 5}) (g := ![5, 4, 3, 2, 0]) (k := 0)
    (β := exists_local_analytic_test 6 [[1,1,1,1,0,0],[0,1,1,1,1,0],[0,1,1,2,1,1],[1,1,1,2,2,1]]) (by unfold type_a_weight_parity_condition Std; decide +kernel)
    (by unfold matrix_index_condition ArithmeticProjectorData; decide +kernel) (h.m768693 three_pos a (by decide +kernel)) l (h.eval_ne_zero_iff_eventually m z c)
    (by rw [← e]; exact h.triv (value_direct_sum_ge_log_card (by decide +kernel) (by decide)) (exists_nonzero_coordinate_of_signed_set (j := 2) l (h.eval_ne_zero_iff_eventually m z c) (by decide +kernel)))
theorem matrix_family_of_nonzero_e_seven {𝓜 : Set (coefficient_family_condition_1 7)} (h : AnalyticParametrization E₇) (m : ∀ μ ∈ 𝓜, LabelledRowArray E₇ μ) (z : ∃ x ∈ 𝓜, x ≠ 0) : integer_matrix_family_condition E₇ 𝓜 := by
  have a : E₇ *ᵥ ![0, 1, 0, 2, 3, 2, 1] = (2 : ℤ) • ![0, 0, -1, 0, 1, 0, 0] := by decide +kernel
  refine scale_upper_bound _ (fun x _ => exists_multiple_of_eigenvalue_mem (.inl rfl) a (b := ![0, 1, 0, 0, 1, 0, 1])
    (V := !![2, 2, 3, 4, 3, 2, 1; 2, 3, 4, 6, 4, 3, 1; 3, 4, 6, 8, 6, 4, 2; 4, 5, 8, 12, 8, 6, 2;
      3, 3, 6, 9, 6, 5, 1; 2, 2, 4, 6, 4, 4, 1; 1, 1, 2, 3, 2, 2, 1]) (by decide +kernel) x) fun 𝓝 l c => ?_
  have e : univ.image ![6, 5, 4, 3, 1] = (univ.erase (0 : Fin 7)).erase 2 := by decide +kernel
  exact h.labelled_row_relation (j := 0) (ϖ := Pi.single 6 1) (θ := ![2, 2, 3, 4, 3, 2, 1]) (s := inv_seven_mem_valuation_subring) (col := {0, 3, 5}) (g := ![6, 5, 4, 3, 1]) (k := 0)
    (β := exists_local_analytic_test 7 [[1,0,0,0,0,0,0],[1,1,2,2,2,1,0],[1,1,2,3,2,1,1],[1,2,2,3,2,2,1]]) (by unfold type_a_weight_parity_condition Std; decide +kernel)
    (by unfold matrix_index_condition ArithmeticProjectorData; decide +kernel) (h.m768693 two_pos a (by decide +kernel)) l (h.eval_ne_zero_iff_eventually m z c)
    (by rw [e]; exact h.integral_factor_of_commuting_transform (θ := 0) (β := exists_local_analytic_test 7 [[0,0,1,1,1,0,0],[0,1,1,1,1,1,0],[0,1,1,2,1,1,1]]) (by unfold matrix_index_condition ArithmeticProjectorData; decide +kernel) l (h.eval_ne_zero_iff_eventually m z c))
theorem range_subset_slice_closure {x y : coefficient_family_condition_1 4} : SubspaceDivisorData (D 4) x y ↔ (x 0 + x 2) % 2 = (y 0 + y 2) % 2 ∧ (x 0 + x 3) % 2 = (y 0 + y 3) % 2 := by
  have : D 4 = !![2, -1, 0, 0; -1, 2, -1, -1; 0, -1, 2, 0; 0, -1, 0, 2] := by decide
  simp only [SubspaceDivisorData, this, funext_iff, Fin.forall_fin_succ, mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨fun ⟨v, e⟩ => ?_, fun e => let d := x - y; ⟨![d 0 + d 1 + (d 2 + d 3) / 2, d 0 + 2 * d 1 + d 2 + d 3,
    d 1 + d 2 + (d 0 + d 3) / 2, d 1 + d 3 + (d 0 + d 2) / 2], ?_⟩⟩
  · simp at e; omega
  simp [d]; omega
theorem type_d_four_family_of_even_parity {𝓜 : Set (coefficient_family_condition_1 4)} (h : AnalyticParametrization (D 4)) (m : ∀ μ ∈ 𝓜, LabelledRowArray (D 4) μ) (z : ∃ x ∈ 𝓜, x ≠ 0) (o : ∀ x ∈ 𝓜, (x 0 + x 2) % 2 = 0) :
    integer_matrix_family_condition (D 4) 𝓜 := by
  refine scale_upper_bound {0, ![1, -1, 1, 0], -![1, -1, 1, 0]} (fun x a => ?_) fun 𝓝 l c => ?_
  · have := o x a
    simp [range_subset_slice_closure]; omega
  have e : univ.image ![0, 1, 2] = univ.erase (3 : Fin 4) := by decide +kernel
  exact h.labelled_row_relation (j := 3) (ϖ := Pi.single 0 1) (θ := 0) (s := exists_local_analytic_test 4 [[0,0,0,0],[1,0,0,0],[1,1,0,0],[1,1,1,0],[1,1,0,1],[1,1,1,1],[1,2,1,1],[2,2,1,1]])
    (col := {1}) (g := ![0, 1, 2]) (k := 0) (β := exists_local_analytic_test 4 [[0,0,0,1],[1,2,1,1]]) (by unfold type_a_weight_parity_condition Std; decide +kernel)
    (by unfold matrix_index_condition ArithmeticProjectorData; decide +kernel) (h.m768693 (v := ![1, 0, 1, 0]) two_pos (by decide +kernel) (by decide +kernel)) l (h.eval_ne_zero_iff_eventually m z c)
    (by rw [← e]; exact h.triv (value_direct_sum_ge_log_card (by decide +kernel) (by decide)) (exists_nonzero_coordinate_of_signed_set (j := 0) l (h.eval_ne_zero_iff_eventually m z c) (by decide +kernel)))

end finite_scale_index.bounded_affine_hypersurface_realization.T
