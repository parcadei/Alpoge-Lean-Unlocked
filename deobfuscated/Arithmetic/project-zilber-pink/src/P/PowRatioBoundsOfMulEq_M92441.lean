import P.AdjointConjugateBracketCoordinates_M62222
import P.ExistsScaledProjection_M25717
import P.RegularFunctionFieldEstimate_M68931
import P.ThetaRelationTransfer_M28108
import P.CompositeComplexityBound_M62102
import P.TransportNormBound_M08370
import P.ExistsUniformPolynomialExponent_M73280

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.H.G
open finite_scale_index finite_scale_index.H finite_scale_index.lie_matrix_subgroup PolynomialMethods.K Int_100 Ab
theorem pow_ratio_bounds_of_mul_eq : finite_index_condition_17 := fun ch weighted_projectors_mul_inverse lv count_le_succ_height_mul_pi polynomial_continuity_2 lie_normalizer_reduction_1 scaled_matrix_product_expansion transfer_invariant_valuation_predicate D R c₀ h l => by
  have z := adjoint_conjugate_bracket_coordinates h
  have b := NumberFieldPolynomials_5.exi_138 h.exi_138 (j := 6)
  have le : ∀ {P : ℕ → Prop} {c}, P c → c ≤ (coordinate_row_pairing b).arithmetic_function_family_of_intertwining 99 → Le R 120 P := fun p q => ⟨_, q.trans (NumberFieldPolynomials_5.iterate_bound_add.le.trans (NumberFieldPolynomials_5.level_bound_mono (by decide))), p⟩
  have := z.o153732
  have := z.dt
  have : ScaleDominates (coordinate_row_pairing b) c₀ 0 := ⟨NumberFieldPolynomials_5.polynomial_sum_range_bound (j := 6) l⟩
  obtain ⟨g, g1, g2⟩ := determinant_equations_of_extension (transfer_invariant_valuation_predicate (Fin D.n × Fin D.n) _ (NumberFieldPolynomials_5.exi_138 b (j := 1)) (o097893 (coordinate_row_pairing b) _ 1))
  have : ScaleDominates (coordinate_row_pairing b) g 9 := ⟨g1.trans (NumberFieldPolynomials_5.iterate_bound_add.le.trans (NumberFieldPolynomials_5.level_bound_mono (by decide)))⟩
  have : ScaleDominates (coordinate_row_pairing b) (Module.finrank ℝ (transform_compatible D.n ℝ) + 2 * (Fintype.card (Fin D.n) + 2)) 9 := ⟨by
    rw [Module.finrank_matrix, Module.finrank_self]; exact o097893 _ _ _⟩
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := z.us
  have : ScaleDominates (coordinate_row_pairing b) u 0 := ⟨u1⟩
  obtain ⟨e, _, e2⟩ := determinant_product_of_solution z
  obtain ⟨p, _, p2⟩ := exists_scaled_projection lv z
  obtain ⟨t, _, t2⟩ := determinant_product_equations_of_matrix z
  obtain ⟨n, _, power_growth_estimate_of_le_pow⟩ := determinant_equations_of_bounds (s := coordinate_row_pairing b) lv (exists_dimension_bound D) g2
  obtain ⟨k, _, mul_106⟩ := scale_bound_of_trace_nondegeneracy (s := coordinate_row_pairing b) (c₀ := c₀) count_le_succ_height_mul_pi scaled_matrix_product_expansion e2 (finite_matrix_condition_of_bound mem_subfield_of_algebraic_sequence) p2 (transport_norm_bound ch weighted_projectors_mul_inverse z) power_growth_estimate_of_le_pow
  exact ⟨le e2 (o097893 _ _ _), le (exists_dimension_bound D) (o097893 _ _ _), le (theta_relation_transfer_1 g2) (o097893 _ _ _), le (composite_complexity_bound lv valuation_aeval_eq_one_map finite_matrix_of_differential_bound (exists_dimension_bound D) t2) (o097893 _ _ _),
    le (arithmetic_polynomial_of_submodule_condition lv polynomial_continuity_2 lie_normalizer_reduction_1 (CoefficientSpace.matrix_norm_bound_of_determinant D)) (o097893 _ _ _), le (finite_matrix_condition_of_bound mem_subfield_of_algebraic_sequence) (o097893 _ _ _), le mul_106 (o097893 _ _ _)⟩
end PolynomialMethods.H.G
