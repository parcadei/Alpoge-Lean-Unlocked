import P.CoreHypotheses_M83913
import P.LaurentConditionOfNotMem_M61021
import P.TorusApproximationOfLinearMaps_M81413
import P.IdealHeightBoundOfExtension_M34668

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization

theorem auxiliary_compatibility : base_change_condition := by
  intro intermediate_field_matrix_2 R _ g C hC
  refine ⟨FinsuppSpan_2.mem_prime_valuation_subring_iff hC, fun j hj => FinsuppSpan_2.laurent_condition_of_not_mem hC hj,
    fun C' hC' hg hr => FinsuppSpan_2.normalized_gap_basis_ext hC hC' hg hr, FinsuppSpan_2.ring_eq_adjoin_initial_gap_basis hC,
    fun μ => ?_, fun R' _ ρ => ⟨BaseChange.normalized_gap_basis_map ρ hC, BaseChange.map_section_derivative_matrix ρ C, BaseChange.related_matrix_images_map ρ,
      fun y hy => BaseChange.map_mem_decomposition_ring ρ hy, fun C' μ Φ Φ' _ h h_analytic_55 hcomm => BaseChange.ordered_family_iso_map ρ h h_analytic_55 hcomm⟩,
    fun R₀ _ ρ hρ hc => BaseChange.exists_gap_basis_descent ρ hρ hC (FinsuppSpan_2.mem_prime_valuation_subring_iff hC) hc⟩
  obtain ⟨Φ, hΦ, co_mul_vec_eq_map_of_real_mul_vec⟩ := ((intermediate_field_matrix_2 R).2 μ).1
  obtain ⟨C', h1, h2, h3, h4, h5, abv_100⟩ := GradedScalingLift.exists_weight_filtration_lift hC hΦ co_mul_vec_eq_map_of_real_mul_vec
  exact ⟨C', Φ, h1, h2, h3, co_mul_vec_eq_map_of_real_mul_vec, h4, h5, abv_100⟩

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
