import P.ValuativeRankOneBounds_M26280
import P.ModularScaleParameters_M94511

namespace w_arith.FixedDegree_1
open NumberField Matrix

theorem absolute_value_bound_of_integral_basis (hD : uniform_denominator) (hF : finite_place_matrix_reduction)
    (hE : integral_field_of_number_field_integrality) (hI : archimedean_matrix_bound) (hM : monotone_column_height_of_compatible_matrix)
    (hA : arithmetic_integrality_condition_1) (hP : has_integral_basis_1) : uniform_absolute_value_bound_3 := by
  intro hB F ι _ _ _ _ s V Φ S hV hΦ
  have hst : ModularScaleParameters V Φ S := ⟨hV, hΦ⟩
  obtain ⟨C, hC⟩ := hE (hF hD) F ι s V Φ S hst
  have hpos : ∀ k, 0 < matrix_vector_height V (fun i => C i k) := fun k =>
    (hI F ι s V _).2 hV fun h => hC.1 (Matrix.det_eq_zero_of_column_eq_zero k fun i =>
      congrFun h i)
  refine ⟨C, fun k => Real.log (matrix_vector_height V (fun i => C i k)), hC.1, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Real.log_le_log (hpos a) (hM F ι s V Φ C hC hab)
  · intro l k
    refine ⟨fun w => ?_, fun w => ?_⟩
    · have h := (hC.2 k).1 w l
      rw [← Matrix.mul_assoc]
      exact h
    · rw [Real.exp_log (hpos k)]
      exact (hI F ι s V (fun i => C i k)).1 w l
  · intro k
    rw [Real.log_le_iff_le_exp (hpos k)]
    exact hA hB F ι s V Φ S hst C hC k
  · intro j T o o' h₁ h₂
    exact hP F ι s V Φ S hst C hC j T o o' h₁ h₂

end w_arith.FixedDegree_1
