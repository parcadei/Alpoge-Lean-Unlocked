import P.FactorialEmbeddingBound_M30714
import P.RegularityHypothesis_M42059
import P.SelfLtTwoPow_M82240
import P.GenusBoundLeArithmeticGrowth_M81393
import P.NaturalGrowthBound_M71465
import P.TowerConstantsAddSmall_M93961
import P.CoreArithmeticEstimate_M80335

namespace w_arith.AbelianHeights_1

open RealPolynomialCoordinates in
private theorem arithmetic_growth_mono {r r' : ℕ} (h : r ≤ r') (x : ℕ) : ack_add_five r x ≤ ack_add_five r' x :=
  ack_mono_left (x + 5) h

open RealPolynomialCoordinates in
theorem exists_bounded_dedekind_extension (hD : regularity_hypothesis_1) (hR : comparison_hypothesis_11)
    (hP : compatibility_hypothesis_6) :
    (uniform_log_discriminant_norm_bound fun g n d => ack 40 (g + n + d + 5)) ∧ dedekind_extension_condition_9 ∧
      dedekind_ring_condition_3 := by
  have hN := arithmetic_spec
  have h_loc_24748 := (NumberFieldEmbeddings_1.computable_uniform_bounds).2.2 5 le_rfl
  have h_le_2347 : ∀ g, 4 * NumberFieldEmbeddings_1.matrix_dimension_bound_1 g ≤ ack_add_five 4 g := hN.2.2.2.1
  have h_loc_4113 : ∀ g, NumberFieldEmbeddings_1.genus_bound_3 g ≤ ack_add_five 10 g := fun g =>
    (h_le_2347 g).trans (arithmetic_growth_mono (by norm_num) g)
  refine ⟨real_bound_of_positive_radius number_field_real_estimate_1 (r := 25)
    w_arith.NatBounds.FiniteEnumeration_12.explicit_number_field_matrix_bound
    (uniform_parameter_reduction NumberFieldEmbeddings_1.computable_uniform_bounds.1.1 NumberFieldEmbeddings_1.computable_uniform_bounds.1.2.1
      (B := complex_matrix_dimension) complex_matrix_result
      coordinate_condition_four
      (matrix_group_condition_twelve exists_period_shift_of_theta_data_equivalent CoordinateMap.differentiability_holds)
      NumberFieldEmbeddings_1.computable_uniform_bounds.1.2.2)
    factorial_embedding_bound polynomial_dimension_bound_pos (fun _ _ hM hd => polynomial_bound_of_dimension_dvd hM hd)
    NumberFieldEmbeddings_1.dedekind_coordinate_spec NumberFieldEmbeddings_1.number_field_extension_criterion
    NumberFieldEmbeddings_1.number_field_intermediate_property_1 NumberFieldEmbeddings_1.geometric_differential_condition_holds (by norm_num)
    (fun g n => ComputableBounds_1.genus_bound_le_arithmetic_growth (by norm_num) g n)
    (fun g n M d => ComputableBounds_1.parameter_bound_le_arithmetic_growth (by norm_num) g n M d)
    (fun g => hN.2.2.2.2.2 10 _ _ _ _ (by norm_num) hD hR h_loc_4113 g)
    (fun g => (h_le_2347 g).trans (arithmetic_growth_mono (by norm_num) g))
    (fun g => (hR g).trans (arithmetic_growth_mono (by norm_num) g))
    (fun g M => (h_loc_24748.2.2.2 g M).trans (ack_mono_left _ (by norm_num)))
    (fun g M => (hP g M).trans (arithmetic_growth_mono (by norm_num) _))
    (fun g M => (hN.2.2.2.2.1 g M).trans ?_), dedekind_extension_condition_holds_12, dedekind_ring_condition_holds⟩
  gcongr
  exact_mod_cast arithmetic_growth_mono (by norm_num) _

theorem ackermann_bound_and_dedekind_conditions :
    (RealPolynomialCoordinates.uniform_log_discriminant_norm_bound fun g n d => ack 40 (g + n + d + 5)) ∧ dedekind_extension_condition_9 ∧
      dedekind_ring_condition_3 :=
  exists_bounded_dedekind_extension natural_growth_bound_2 tower_constants_comparison_with_ack core_arithmetic_estimate

end w_arith.AbelianHeights_1
