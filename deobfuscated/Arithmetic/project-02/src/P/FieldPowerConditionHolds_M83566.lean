import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

theorem field_power_condition_holds : field_power_condition := by
  intro hFG h_loc_16342 h_loc_12429 hR F _ _ C
  have h_mem_1663 : IsFunctionField_1 F C.field := ⟨(h_loc_16342 F C).1, h_loc_12429 F C⟩
  have h_loc_17562 : C.filtered_piece_le_homogeneous_image = joint_arithmetic_bounds F C.field := by
    obtain ⟨e, he⟩ := (h_loc_16342 F C).2
    have hx : ∀ x : C.X,
        formsOn_1 F (localRing_1 x : Set C.field) = formsOn_1 F ((e x).1 : Set C.field) := by
      intro x
      rw [← (he x).1]
      rfl
    simp only [filtered_piece_le_homogeneous_image, joint_arithmetic_bounds, hx]
    rw [e.iInf_comp
      (g := fun W : {W : ValuationSubring C.field // Over F W} => formsOn_1 F (W.1 : Set C.field))]
    rw [iInf_subtype']
  refine ⟨h_mem_1663, h_loc_17562, ?_, hR F C⟩
  exact ((hFG F C.field).1 C.prime_matrix_condition_of_siegel_geometry).2 ⟨h_mem_1663, by rw [prime_matrix_condition_of_siegel_geometry, h_loc_17562]⟩

end w_arith.SmoothCurve_1
