import P.ExistsNonzeroMinorAndLargerVanish_M81994
import P.IteratedIdealBounds_M34439
import P.NaturalMatrixEmbedding_M08219

set_option autoImplicit false
namespace ArithmeticMatrix.matrix_analytic_at.OrthogonalMatrixSplitting
open Matrix Complex

theorem analytic_curve_condition_holds : analytic_curve_condition := fun _ _ => symmetric_matrix_dimension
theorem number_field_evaluation_estimate : eval_zero_set_volume_zero := fun g M => by
  obtain ⟨C, c0, h⟩ := is_admissible_matrix.holds_for_admissible_forms.intermediate_field_property_2.norm_complex_series_le g
  refine ⟨C ^ g, g, fun τ t => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_⟩
  have := h τ (1 + ∑ i, ∑ j, |SiegelGeometry.complex_of_rooted_direction_system τ i j|) (fun i => (((c i : ℕ) : ℚ) / M : ℚ)) (le_add_of_nonneg_right (by positivity))
    (exists_hermitian_quadratic_potential t.2 (by positivity) (by
      rw [Fintype.sum_sum_type]
      refine le_add_of_nonneg_of_le zero_le_one (le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum fun i _ => ?_))
      rw [Fintype.sum_sum_type]
      exact le_add_of_le_of_nonneg le_rfl (by positivity)))
  rw [← mul_pow]
  simpa only [is_admissible_matrix.complex_series_value, SiegelGeometry.number_field_evaluation_estimate, SiegelGeometry.exists_rational_intertwiner_of_weight_vanishing, ofReal_ratCast] using this

end ArithmeticMatrix.matrix_analytic_at.OrthogonalMatrixSplitting
