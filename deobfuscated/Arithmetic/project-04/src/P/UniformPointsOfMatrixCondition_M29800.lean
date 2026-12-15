import P.ScaleDominates_M61470
import P.MemLevelThreeOfRelated_M08380
import P.AlgebraicRelationOfCofiniteSpecializat_M81389
set_option autoImplicit false

namespace UniformPoints_1.FieldArithmetic_1.C
open IntermediateField UniformBounds_1 UniformBounds_1.AlgebraicSubextensions
theorem uniform_points_of_matrix_condition (linear_independence_field_intersection : UniformPoints_1.C.period_growth_of_subspace_bound) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exists_unique_power_series_lift : UniformBounds_1.intermediate_field_ideal_condition_2) (exists_uniform_section_bound : UniformBounds_1.intermediate_ideal_condition_1) (even_theta_relation_estimate : UniformBounds_1.ExtendedRiemannHypothesis_1) (ord : UniformBounds_1.even_theta_compatibility) (field_tower_derivation_property_of_uniformity : UniformBounds_1.power_series_subspace_bound_transfer) (exists_algebraic_theta_stabilizer : UniformBounds_1.bounded_signed_level_realization) (cn : UniformBounds_1.intermediate_field_ideal_condition) : UniformPoints_1.C.period_growth_and_box_induction := by
  intro k K _ _ _ _ f exists_iterate_stable_prime_subset n total_degree_aeval_le_sq n0 U fU h_loc_10033
  obtain ⟨n', t, ht, e⟩ := definable_weighted_column_data f
  obtain rfl : n' = n := Nat.cast_injective (e.symm.trans total_degree_aeval_le_sq)
  obtain ⟨D, hD, -⟩ := (exists_homogeneous_of_bounded_polynomial k K f _ t ht).1
  obtain ⟨τ, ty⟩ := (exists_unique_power_series_lift.1 k K f _ t D hD).1
  have hb := exists_rescaled_parameter_bounds fU h_loc_10033 fun a => (ht.isEmpty_iff_isAlgebraic.2 a).false ⟨0, n0⟩
  have number_field_pair_height : U ≠ ⊥ := fun z => by
    rw [z, _root_.finrank_bot] at hb
    exact Nat.not_lt_zero _ hb
  obtain ⟨j, eventually_eq_of_equal_invariants, a, ha, cp, hs⟩ := (ord k K exists_iterate_stable_prime_subset _ t D τ _ ty fU).2.2 1 one_pos (2 ^ n') (by positivity) ((ord k K exists_iterate_stable_prime_subset _ t D τ U ty fU).1 1 ((one_pow _).trans_lt hb))
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos one_pos eventually_eq_of_equal_invariants).trans_le ha)
  obtain ⟨F, h_loc_20774, pol_113, hF⟩ := field_tower_derivation_property_of_uniformity k K exists_iterate_stable_prime_subset _ t D τ _ ty (fU.pow j) a a0 hs
  have arithmetic_parameter_bound_3 : extension_valuation_condition k F := fg_top_iff.2 (essFiniteType_iff.2 (GT.AdjoinTower.fg_of_le le_top f))
  obtain ⟨q, t', ht', e'⟩ := definable_weighted_column_data arithmetic_parameter_bound_3
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := q) (by
    rintro rfl
    exact h_loc_20774 (bot_unique fun x m => exists_iterate_stable_prime_subset x ((ht'.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic (⟨x, m⟩ : F)).algebraMap))
  obtain ⟨D', hD', -⟩ := (exists_homogeneous_of_bounded_polynomial k F arithmetic_parameter_bound_3 _ t' ht').1
  obtain ⟨τ', ty'⟩ := (exists_unique_power_series_lift.1 k F arithmetic_parameter_bound_3 _ t' D' hD').1
  have ad : Algebra.trdeg k F + Algebra.trdeg F K ≤ n' := ((trdeg_add_eq k F).trans total_degree_aeval_le_sq).le
  obtain ⟨j', p', N, uniform_arithmetic_bounds, l⟩ := low exists_uniform_section_bound even_theta_relation_estimate exists_algebraic_theta_stabilizer cn f exists_iterate_stable_prime_subset ty' le_rfl (Nat.cast_le.1 (e'.ge.trans (le_self_add.trans ad))) (le_add_self.trans ad) (fU.pow j) (pow_ne_zero j number_field_pair_height)
    (ideal_set_condition_pow number_field_pair_height h_loc_10033 eventually_eq_of_equal_invariants) a0 (hF _ t' D' τ' ty').1 ((hF _ t' D' τ' ty').2 _ cp)
  refine ⟨F, h_loc_20774, pol_113, j, eventually_eq_of_equal_invariants, 2 * 2 ^ n' * a, by positivity, j', p', N, linear_independence_field_intersection k K exists_iterate_stable_prime_subset _ t D τ _ ty (fU.pow j) _ cp, by rwa [pow_mul], ?_⟩
  exact (mul_assoc _ _ _).trans_le ((Nat.mul_le_mul_left _ l).trans ((mul_assoc _ _ _).ge.trans (Nat.mul_le_mul_right _ (exists_exponential_counting_parameters n'))))
end UniformPoints_1.FieldArithmetic_1.C
