import P.ValuationFieldAssumptionHolds_M88854

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem arithmetic_elimination_holds : arithmetic_elimination_condition_1 := by
  intro transformed_chart_value chart_linear_comp_eq_transition k K _ _ _ _ X s b hb L w M Q r f hw hf hQ hm transcendence_basis_scaled_option
  obtain ⟨p1, p2, -⟩ := chart_linear_comp_eq_transition k K X s b hb L w M Q r f hw hf hQ hm
  refine ⟨?_, fun σ f' h1 h2 => ?_⟩
  · obtain ⟨σ, hσ⟩ := (transformed_chart_value k _ r _).1.mp (p1 transcendence_basis_scaled_option.1)
    refine ⟨σ, _, Dua_100.mul transcendence_basis_scaled_option (c := ((derivation_bound_of_polynomial_system Q f).submatrix id σ)⁻¹) ?_, ?_⟩
    · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero hσ
    · rw [(p2 r _).1]
      exact Matrix.nonsing_inv_mul _ hσ.isUnit
  · choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun k).mp (transcendence_basis_scaled_option.2 ▸ Dua_100.pow_mul_mem_of_span_mul_le h1 i)
    have h3 : derivation_bound_of_polynomial_system Q f' = Matrix.of g * derivation_bound_of_polynomial_system Q f := by
      rw [← (p2 r _).1]
      exact congrArg _ (funext fun i => (hg i).symm)
    have h4 : Matrix.of g * (derivation_bound_of_polynomial_system Q f).submatrix id σ = 1 := by
      rw [← h2, h3]
      rfl
    have h5 := mul_eq_one_comm.mp h4
    have abv_100 := (Matrix.isUnit_det_of_left_inverse h4).ne_zero
    refine ⟨abv_100, by rw [h3, ← Matrix.mul_assoc, h5, Matrix.one_mul], fun T hT i j => ?_⟩
    let A : Matrix (Fin r) (Fin r) T := .of fun i j => ⟨derivation_bound_of_polynomial_system Q f i (σ j), hT _ _⟩
    have hA : T.subtype.mapMatrix A = (derivation_bound_of_polynomial_system Q f).submatrix id σ := rfl
    have h7 : A.det ≠ 0 := fun h => abv_100 (by rw [← hA, ← RingHom.map_det, h, map_zero])
    have h_loc_9582 : Matrix.of g = T.subtype.mapMatrix A⁻¹ := by
      rw [← mul_one (T.subtype.mapMatrix A⁻¹), ← h5, ← mul_assoc, ← hA, ← map_mul, Matrix.nonsing_inv_mul _ h7.isUnit,
        map_one, one_mul]
    rw [h3, h_loc_9582, Matrix.mul_apply]
    exact sum_mem fun l _ => mul_mem (A⁻¹ i l).2 (hT _ _)

end w_arith.ValuedFieldExtensions_5.Data_1
