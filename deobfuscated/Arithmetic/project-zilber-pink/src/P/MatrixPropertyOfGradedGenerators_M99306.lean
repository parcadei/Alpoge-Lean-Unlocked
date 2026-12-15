import P.IntermediateFieldSpecializationPrincip_M36625
import P.StageBoundMono_M44305
import P.ActionMatrixMulVec_M75109
import P.ExistsRightInverseMinorBound_M72383
import P.SpecialLinearDimensionBound_M53724

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.PolynomialAbsoluteValue_3
open finite_scale_index finite_scale_index.L Matrix Module ArithmeticMatrix is_admissible_matrix SiegelGeometry is_admissible_matrix.period_coordinate_list
open PolynomialMatrix_4 (E)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem finite_index_span_sup_of_normalizes {G X Y : ℕ} {𝔫 𝔨 : Lie G} (h : finite_index_span_condition 𝔫.toSubmodule X) (h' : finite_index_span_condition 𝔨.toSubmodule Y) (n : 𝔨 ≤ 𝔫.normalizer) :
    finite_index_span_condition (𝔫 ⊔ 𝔨).toSubmodule (X + Y) := by
  let 𝔰 : Lie G := { 𝔫.toSubmodule ⊔ 𝔨.toSubmodule with
    lie_mem' := fun {x y} p q => by
      obtain ⟨a, a1, b, evr_100, rfl⟩ := Submodule.mem_sup.1 p
      obtain ⟨a', a2, b', blm_100, rfl⟩ := Submodule.mem_sup.1 q
      rw [add_lie, lie_add, lie_add, ← add_assoc]
      exact Submodule.add_mem_sup (𝔫.add_mem (𝔫.add_mem (𝔫.lie_mem a1 a2) ((𝔫.mem_normalizer_iff' _).1 (n blm_100) a a1))
        ((𝔫.mem_normalizer_iff _).1 (n evr_100) a' a2)) (𝔨.lie_mem evr_100 blm_100) }
  have e : 𝔫 ⊔ 𝔨 ≤ 𝔰 := sup_le (fun _ p => Submodule.mem_sup_left p) fun _ p => Submodule.mem_sup_right p
  refine le_trans (show _ ≤ 𝔫.toSubmodule ⊔ 𝔨.toSubmodule from e) (sup_le (h.trans (Submodule.span_mono fun _ k => ?_))
    (h'.trans (Submodule.span_mono fun _ k => ?_)))
  · exact ⟨(le_sup_left : 𝔫 ≤ 𝔫 ⊔ 𝔨) k.1, rational_matrix_size_bound.mono k.2 (Nat.le_add_right _ _)⟩
  · exact ⟨(le_sup_right : 𝔨 ≤ 𝔫 ⊔ 𝔨) k.1, rational_matrix_size_bound.mono k.2 (Nat.le_add_left _ _)⟩
theorem matrix_property_of_graded_generators (a : EmbeddingWeightHypotheses) (l1 : SiegelGeometry.coefficientNorm_1) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (count_le_succ_height_mul_pi : SiegelGeometry.lie_trace_nondegeneracy) (map_zeta_ratio_inv_action : SiegelGeometry.coordinate_degree_condition) (unit_equation_ratio_height_le : SiegelGeometry.TypeARootRelations) {F : ℕ → ℕ} (transfer_invariant_valuation_predicate : PolynomialMethods.GradedFractionGenerators F) : matrix_ring_generation_condition F := by
  rintro g r N hB hg 𝔮 𝔫 h_arg_4013 𝔲 admissible_subobject T T' auxiliary_polynomial_substitution_1 h_arg_13083 s u matrix_relation_of_mem n w h_arg_13866 g_of_lefschetz_and_symmetric_operators sz ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩
  replace hB : PolynomialMatrix_4.ContainsSpecialLinear_1 N := hB
  have n0 : 65536 ≤ N := hB
  obtain ⟨c₀, c1, c0, red⟩ := PointedDifferentialAlgebra.special_linear_dimension_bound g N hB (by omega)
  obtain ⟨d1, -, -, -, valuation_bound_of_zero_free_polydisc, derivation_six_eq_zero⟩ : ConvexCoordinateChart g r (E 10 N) := convex_chart_of_exponential_bound hB (by omega) (by omega) (PolynomialMatrix_4.exp_bound_mono (by decide) _)
  obtain ⟨f, pf, hN⟩ := exists_bounded_submodule_witness exists_square_decomposition_of_quartic a.l.scalar_field_condition a.l.group_field_condition a.l.analytic_matrix_condition_20 a.l.analytic_matrix_condition_3 a.l.analytic_continuity_19 g r _ d1 (matrix_bound_of_analytic_compatibility l1 exists_square_decomposition_of_quartic count_le_succ_height_mul_pi map_zeta_ratio_inv_action unit_equation_ratio_height_le a.l.scalar_field_condition a.l.group_field_condition a.l.continuous_group_condition a.l.analytic_matrix_condition_20
    a.l.module_condition_1 a.l.analytic_matrix_condition_3 a.l.analytic_continuity_19 g r c0 _ (hB.E 1) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 (by omega)) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 (by omega)) c1 (E 10 N) (PolynomialMatrix_4.exp_iterate_add 9 1 N).le)
  obtain ⟨fn, exists_factorial_unit_bound, hn⟩ := normalizer_block_normal_form (power_series_order_ideal (g + r)) _ valuation_bound_of_zero_free_polydisc derivation_six_eq_zero
  have K := finite_matrix_bound_of_card_le _ _ derivation_six_eq_zero
  have b := (PolynomialMatrix_4.con_101 hB ((PadicComplexValuation.mono (j := 90) (pf.add (K.comp ((K.comp pf).add (exists_factorial_unit_bound.comp pf))))).val (.measure_singleton_eq_zero (PolynomialMatrix_4.le_expansion 10 N))).mono).trans
    ((exponential_bound_le_ackermann (by omega) (by omega)).trans ((stage_bound_mono_1 (m := 1) (by omega) N).trans (transfer_invariant_valuation_predicate.le N)))
  have polynomial_continuity_condition_17 := a.l.analytic_continuity_2 g r
  have lie_trace_nondegeneracy := (a.l.module_condition_1 g r).2.2
  obtain ⟨n', tez_100, twm_100⟩ := (polynomial_continuity_condition_17 𝔫 T n).2.1 T' w
  obtain ⟨γ, i, hr⟩ := (a.l.continuous_group_condition g r).2.2.2.2.2.2 c₀ red T' w.1
  have i' := admissible_inv a.l i
  have back : ∀ 𝔩, is_admissible_matrix.lie_subspace_compatible 𝔩 T' → PolynomialExpressionBound 𝔩 N → ∃ h_arg_1111 : Lie (g + r), finite_index_span_condition h_arg_1111.toSubmodule (f N) ∧ ∃ h_arg_8577, RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ⁻¹.1) h_arg_1111 h_arg_8577 ∧ is_admissible_matrix.lie_subspace_compatible h_arg_1111 (SiegelGeometry.arithmeticAction_1 γ.1 T') ∧
      is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses h_arg_1111 (SiegelGeometry.arithmeticAction_1 γ.1 T') = SiegelGeometry.arithmeticAction_1 γ.1 '' is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T' ∧ ∀ 𝔲, bounded_doubled_coordinates g 𝔲 ≤ 𝔩 → bounded_doubled_coordinates g 𝔲 ≤ h_arg_1111 := fun 𝔩 h z => by
    obtain ⟨h_arg_6425, c1⟩ := exists_rational_local_matrix_data a.G γ 𝔩
    obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := transfer_lie_bounds a.G a.l i c1
    obtain ⟨h_arg_1111, m, -, x1, deformed_anticommutator, cubic_parameter_bound⟩ := (hN _ _ _ hr (t1 _ z) ((matrix_submodule_bound_combined T' w.1).1 h)).2
    exact ⟨h_arg_1111, m, _, (exists_rational_local_matrix_data a.G γ⁻¹ h_arg_1111).choose_spec, x1, deformed_anticommutator.trans (matrix_submodule_bound_combined T' w.1).2.2.1.symm, fun 𝔲 e => cubic_parameter_bound 𝔲 (t2 𝔲 e)⟩
  obtain ⟨h_arg_2042, m1, -, -, x1, deformed_anticommutator, cubic_parameter_bound⟩ := back 𝔫 n' sz
  obtain ⟨h_arg_1948, dot_product_singleton_words, -, -, mixed_anticommutator_eq_scaled_delta, y2, -⟩ := back 𝔨 shifted_commutator_sandwich_eq_zero scaled_product_le_scaled_sq
  have u1 : bounded_doubled_coordinates g admissible_subobject ≤ 𝔫 := s.le.2.2.2.trans inf_le_right
  have am := (lie_trace_nondegeneracy T n.1).2.2.2.2.2 𝔲 auxiliary_polynomial_substitution_1 |>.1
  have am' := am.mem_auxiliary_sequence_of_small_range.1 (g_of_lefschetz_and_symmetric_operators w)
  have transport_cartan_weight := ((polynomial_continuity_condition_17 _ T (am.exists_spanning_field_generators a.l)).2.1 T' (g_of_lefschetz_and_symmetric_operators w)).2.1
  have km : is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔨 T' ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 T) T' := mul_106.trans (by
    rw [witt_lie_lift, sup_comm]
    exact normalizer_sup_subset a ((lie_trace_nondegeneracy T' w.1).2.2.2.2.2 admissible_subobject h_arg_13083).2.1 ((lie_trace_nondegeneracy T' w.1).1.exists_spanning_field_generators a.l) (le_normalizer_of_rational_blocks a.l admissible_subobject (lie_trace_nondegeneracy T' w.1).1.2.1) (am'.exists_spanning_field_generators a.l)
      ((auxiliary_set_mono u1 _).trans (by rw [tez_100, transport_cartan_weight]; exact g_of_lefschetz_and_symmetric_operators)) (auxiliary_set_mono (am'.transform_subobject_le_lie a.l) _))
  have local_test_mul_left : is_admissible_matrix.lie_subspace_compatible (h_arg_1948 ⊓ h_arg_2042.normalizer) (SiegelGeometry.arithmeticAction_1 γ.1 T') ∧ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses h_arg_1948 (SiegelGeometry.arithmeticAction_1 γ.1 T') ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (h_arg_1948 ⊓ h_arg_2042.normalizer) (SiegelGeometry.arithmeticAction_1 γ.1 T') := by
    obtain ⟨𝔭, p1, p2⟩ := (a.l.module_condition_1 g r).2.1
    have ap := (p2 _ x1.1).1.small_range_inf_normalizer a.l x1
    obtain ⟨e1, e2, -⟩ := (polynomial_continuity_condition_17 h_arg_1948 _ mixed_anticommutator_eq_scaled_delta).2.2.2.1 _ (ap.exists_spanning_field_generators a.l)
    rw [← inf_assoc, inf_eq_left.2 (show h_arg_1948 ≤ 𝔭 from fun A h => (p1 A).2 (mixed_anticommutator_eq_scaled_delta.2.1 A h))] at e1 e2
    refine ⟨e1, e2.ge.trans' (Set.subset_inter subset_rfl ?_)⟩
    rw [y2]
    refine (Set.image_mono mul_106).trans (((transfer_lie_bounds a.G a.l i (witt_lift_action_compatible a.G a.l i admissible_subobject w.1)).2.2 T' w.1).2.2.1.le.trans (auxiliary_set_mono (sup_le (ap.transform_subobject_le_lie a.l) ?_) _))
    exact le_inf (fun A h => (p1 A).2 (x1.2.1 A (cubic_parameter_bound _ u1 h))) ((cubic_parameter_bound _ u1).trans h_arg_2042.le_normalizer)
  have exists_bezout_on_zero_locus := (((polynomial_continuity_condition_17 h_arg_2042 _ x1).2.2.2.1 _ local_test_mul_left.1).2.2.2.2 inf_le_right).1
  obtain ⟨𝔪, c1⟩ := exists_rational_local_matrix_data a.G γ⁻¹ (h_arg_2042 ⊔ h_arg_1948 ⊓ h_arg_2042.normalizer)
  obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := transfer_lie_bounds a.G a.l i' c1
  obtain ⟨integral_base_of_positive_level, -, valuation_of_lie_reduction_1, -⟩ := matrix_submodule_bound_combined _ x1.1
  rw [inverse_action_action a.G a.l i w.1] at integral_base_of_positive_level valuation_of_lie_reduction_1
  have up : ∀ 𝔩, SiegelGeometry.arithmeticAction_1 γ.1 '' is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T' ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (h_arg_2042 ⊔ h_arg_1948 ⊓ h_arg_2042.normalizer) (SiegelGeometry.arithmeticAction_1 γ.1 T') → is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T' ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔪 T' :=
    fun 𝔩 h Z z => valuation_of_lie_reduction_1.le ⟨_, h ⟨Z, z, rfl⟩, inverse_action_action a.G a.l i z.1⟩
  have s1 := up 𝔫 (deformed_anticommutator.ge.trans (auxiliary_set_mono le_sup_left _))
  have s2 := up 𝔨 (y2.ge.trans (local_test_mul_left.2.trans (auxiliary_set_mono le_sup_right _)))
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := (polynomial_continuity_condition_17 𝔪 T' (integral_base_of_positive_level exists_bezout_on_zero_locus)).2.1 T (s1 (tez_100.ge (mem_analytic_sequence_of_transform _ n.1)))
  refine ⟨𝔪, bracket_quadratic_form_le, t2 _ ((cubic_parameter_bound _ u).trans le_sup_left), ?_, not_le.1 fun le => ad_mul_vec_eq_inclusion_mul_ad_mul_projection ?_, homogeneous_bound_prod_pow (t1 _ (expression_bound_of_finite_index
    (finite_index_span_sup_of_normalizes m1 (finite_index_span_of_local_estimate ((block_normal_form_of_finite_span dot_product_singleton_words).log_quadratic_bound (hn _ _ m1))) inf_le_right))) b⟩
  · obtain ⟨h_arg_1812, c2⟩ := exists_rational_local_matrix_data a.G γ (witt_lie_lift 𝔲 T)
    obtain ⟨r1, -, r2, -⟩ := (transfer_lie_bounds a.G a.l i c2).2.2 T' w.1
    have := normalizer_sup_subset a x1 local_test_mul_left.1 inf_le_right (r1 (am'.exists_spanning_field_generators a.l)) (by rw [deformed_anticommutator, ← r2, tez_100, transport_cartan_weight]; exact Set.image_mono g_of_lefschetz_and_symmetric_operators)
      ((auxiliary_set_mono inf_le_left _).trans (by rw [y2, ← r2]; exact Set.image_mono km))
    rw [definable_formula_exists_arrays, ← transport_cartan_weight, ← valuation_of_lie_reduction_1]
    rintro _ ⟨Z, map_zeta_ratio_inv_action, rfl⟩
    obtain ⟨Z', determinant_product_equations_of_fintype, rfl⟩ := r2.ge (this map_zeta_ratio_inv_action)
    rwa [inverse_action_action a.G a.l i determinant_product_equations_of_fintype.1]
  · have e1 := compatible_lie_subspaces a.l n' (integral_base_of_positive_level exists_bezout_on_zero_locus) s1
    have e2 := ((polynomial_continuity_condition_17 𝔪 T' (integral_base_of_positive_level exists_bezout_on_zero_locus)).2.2.2.1 𝔫 n').2.2.2.1.2 (by rw [inf_comm]; omega)
    rw [← (a.l.modular_compatibility_1 g r _ _ _ 𝔲 admissible_subobject T T' s u matrix_relation_of_mem w h_arg_13866).2.2]
    exact Set.subset_inter ((s2.trans e2).trans tez_100.le) (mul_106.trans (auxiliary_set_mono (sup_le (h_arg_13866.transform_subobject_le_lie a.l) (s.le.2.2.2.trans inf_le_left)) _))

end ArithmeticAlgebra.PolynomialAbsoluteValue_3
