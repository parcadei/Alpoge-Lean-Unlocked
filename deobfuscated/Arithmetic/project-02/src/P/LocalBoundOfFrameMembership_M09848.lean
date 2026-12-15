import P.GradedCoefficientSystem_M40050

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical

namespace FinsuppSupport_1

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem local_bound_of_frame_membership (hC : Bou_101) (X : Frame k F) (P : Place_1 k F) {q : F} (hq : q ∈ X.R 2 0) :
    P.finrank_le_sum_local_contributions (0 - 2 * X.K P) q := by
  have h := (hC.algebraic_extension_condition_1 k F _ q).1 hq P
  simpa [Finsupp.add_apply, Finsupp.smul_apply] using h

end FinsuppSupport_1

open FinsuppSupport_1 in
theorem finite_integral_matrix_condition : integral_matrix_condition_of_interpolation := by
  intro hC h_arg_7081 h_arg_9178 k F _ _ _ _ X d a D z N hl hp q hq
  have hM := hC.intermediate_field_polynomial_condition_holds_6
  unfold translated_coordinate_estimate
  rw [finsum_eq_sum_of_support_subset _ (s := D) ?_]
  · refine Finset.sum_congr rfl fun P hP => ?_
    have hz := (hp.1 P hP).1
    obtain ⟨log_height_add_le_of_finrank_le, -, -, -, has_independent_restrictions, -, -, -, hK, hres⟩ := h_arg_7081 k F X P (z P) hz
    have to_homogeneous_elimination_data := P.rec_101 hC.algebraic_extension_condition_3
    have hdiff := ((h_arg_9178 k F X d a hl).2 P (z P) hz).2.2.1 P.exists_bounded_homogeneous_reduction to_homogeneous_elimination_data
    have rat_norm_inv_two_le_one := local_bound_of_frame_membership hC X P hq
    have height_bound_prod : P.finrank_le_sum_local_contributions (0 - 1 * X.K P) (q * (a P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction - a (z P) / X.D (z P))) := by
      have := P.place_bound_const_mul hM rat_norm_inv_two_le_one hdiff
      convert this using 1; ring
    have hreg := (hK 1 0 _).1 height_bound_prod
    have house_zero_2 := (has_independent_restrictions 0 _).1 (by simpa using hreg) (-1) (by norm_num)
    rw [hres]
    have key : q * a P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction / X.D (z P) = q / X.D (z P) ^ 2 * a (z P) +
        q * (a P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction - a (z P) / X.D (z P)) / X.D (z P) := by
      ring
    rw [key, log_height_add_le_of_finrank_le, house_zero_2, add_zero]
  · intro P hP
    by_contra h_loc_22298
    apply hP
    have to_homogeneous_elimination_data := P.rec_101 hC.algebraic_extension_condition_3
    obtain ⟨-, -, -, -, -, -, -, -, hK, -⟩ := h_arg_7081 k F X P P.exists_bounded_homogeneous_reduction to_homogeneous_elimination_data
    have rat_norm_inv_two_le_one := (hK 2 0 q).1 (local_bound_of_frame_membership hC X P hq)
    have h1 : P.finrank_le_sum_local_contributions 0 (q / X.D P.exists_bounded_homogeneous_reduction ^ (2 : ℤ) * a P.exists_bounded_homogeneous_reduction) := by
      simpa using P.place_bound_const_mul hM rat_norm_inv_two_le_one (hp.2 P h_loc_22298)
    have h2 : P.finrank_le_sum_local_contributions (0 - 1 * X.K P) (q * a P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) := by
      refine (hK 1 0 _).2 ?_
      convert h1 using 1; simp only [zpow_one, zpow_two]; ring
    exact hC.polynomial_algebra_condition_6 k F X P _ (by simpa using h2)

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
