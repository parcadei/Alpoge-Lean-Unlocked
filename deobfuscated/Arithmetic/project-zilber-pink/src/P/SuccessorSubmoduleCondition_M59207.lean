import P.CoreOfExplicitBounds_M48986
import P.ExistsRationalIntertwinerOfWeightVanis_M17339
import P.DistLeOfRareResidueError_M46042
import P.ExistsUniformPolynomialExponent_M50633
import P.NumberFieldPrime_M86318

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.number_field_polynomial_bound
open finite_scale_index NumberFieldPolynomials_5 ArithmeticLinearRelations Matrix
open J (id_le_prime_power_window)
section
variable (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance)
def bounded_degree_rational_coordinate_formula : Prop := ∀ D D' R, prime_finset_condition_6.has_valuation_pullback_bounds R D → prime_finset_condition_6.has_valuation_pullback_bounds R D' → ∃ n ≤ F R, ∀ j R', R ≤ R' → j ≤ R' → general_linear_norm_condition (F R') (indexed_matrix_family D D' n j)
def matrix_norm_bound_of_hypersurface_root : Prop := ∀ D U R, prime_finset_condition_6.hypersurface_root_condition R D U → general_linear_norm_condition (F R) (algebraic_matroid_rank_union_adjoin S D U)
def invariant_submodule_condition_1 : Prop := ∀ D D' U U' f R, prime_finset_condition_6.has_valuation_pullback_bounds R D → prime_finset_condition_6.hypersurface_root_condition R D U → prime_finset_condition_6.hypersurface_root_condition R D' U' → f ≤ R → general_linear_norm_condition (F R) (finite_prime_parameters S D D' U U' f)
def paired_hypersurface_matrix_norm_bound : Prop := ∀ D D' U U' R, prime_finset_condition_6.has_valuation_pullback_bounds R D → prime_finset_condition_6.has_valuation_pullback_bounds R D' → prime_finset_condition_6.hypersurface_root_condition R D U → prime_finset_condition_6.hypersurface_root_condition R D' U' → general_linear_norm_condition (F R) (modular_divisibility_specialization S D D' U U')
end
variable {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} {D : IsHypersurfacePresentation} {R : ℕ}
theorem valuation_le_of_power_ratio_mem {U} (h : prime_finset_condition_6.hypersurface_root_condition R D U) : HeightGrowthBounds D R := let ⟨_, _, _, a, _⟩ := h; a.1
theorem matrix_submodule_succ_of_generators (norm_bound_operator_action : X.saturation_equivalence_for_tripotent_data) (h : intermediate_bound_of_dyadic_complexity S) (g : GradedFractionGenerators F) (i : X.theta_growth_condition F S) : matrix_norm_bound_of_hypersurface_root (mem_succ_of_bounded_iteration F) S := fun D U R s =>
  general_linear_norm_condition.optional_place_transition g 1 99 (h D U _ (norm_bound_operator_action _ ((valuation_le_of_power_ratio_mem s).1.trans (id_le_prime_power_window g R))) (i D U R s))
theorem matrix_submodule_succ_of_continuity (norm_bound_operator_action : X.saturation_equivalence_for_tripotent_data) (h : bounded_prime_parameters_of_dyadic_bounds S) (g : GradedFractionGenerators F) (i : X.theta_growth_condition F S) (derivation_eq_on_transcendence_basis : differential_and_entire_of_lift F) : invariant_submodule_condition_1 (mem_succ_of_bounded_iteration F) S := fun D D' U U' f R c s s' l => by
  obtain ⟨d, -, e⟩ := derivation_eq_on_transcendence_basis D R _ (complex_of_rooted_direction_system c) le_rfl
  obtain ⟨c₀, PP, ⟨-, pow_100⟩, -, separating_coordinates_smul⟩ := d.red
  exact general_linear_norm_condition.optional_place_transition g 1 99 (h D D' U U' f _ (norm_bound_operator_action _ d.exi_138) (i D U R s) ⟨c.padic_complex_valuation_partial_deriv, d.cont_diff_at_smul_fderiv_apply, ⟨_, le_rfl, fun x m =>
    let ⟨γ, a, P, p, r⟩ := pow_100 x m; ⟨γ, a, fun U N o n => (fib_100.InvariantSubmodule.exists_bounded_homogeneous_metric (separating_coordinates_smul P p).1 U _ N r o n).2⟩⟩, e⟩ (i D' U' R s') (l.trans (id_le_prime_power_window g R)))
theorem submodule_condition_of_iteration (h : modular_divisibility S) (g : GradedFractionGenerators F) (co : bounded_degree_rational_coordinate_formula F) (en : matrix_norm_bound_of_differential_valuation F S) (is : integral_matrix_family F S) (pl : invariant_submodule_condition_1 F S) : paired_hypersurface_matrix_norm_bound (mem_succ_of_bounded_iteration F) S :=
  fun D D' U U' R c c' s s' => by
  obtain ⟨n, l, co⟩ := co D D' R c c'
  obtain ⟨block_matrix_complexity_bound, _, en⟩ : general_linear_norm_condition (F^[2] R) _ := en D n _ (c.mono (id_le_prime_power_window g R)) l
  obtain ⟨pre_100, _, is⟩ := general_linear_norm_condition.up (is D R c) (transform_relation_coeffs g R 1 2)
  have : n ≤ F^[2] R := l.trans (transform_relation_coeffs g R 1 2)
  have definable_vector_combination : ContainsSpecialLinear_1 (F^[2] R) := (complex_of_rooted_direction_system c).1.trans (transform_relation_coeffs g R 0 2)
  have m := transform_relation_coeffs g R 0 3
  exact general_linear_norm_condition.optional_place_transition g 4 99 (h D U D' U' _ n block_matrix_complexity_bound pre_100 (definable_vector_combination.trans (transform_relation_coeffs g R 2 4)) en is (co _ (F^[3] R) m (st' (j := 9) g 2 3 (by repeat' first | exact polynomial_sum_range_bound ‹_› | exact up ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply NumberFieldPolynomials_5.ad definable_vector_combination | apply exists_bounded_conjugate_cocharacter definable_vector_combination | apply exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply trace_mul_nilpotent_eq_zero definable_vector_combination)))
    (pl D D' U U' _ _ (c.mono m) (s.mono m) (s'.mono m) (st' (j := 9) g 2 3 (by repeat' first | exact polynomial_sum_range_bound ‹_› | exact up ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply NumberFieldPolynomials_5.ad definable_vector_combination | apply mu definable_vector_combination | apply exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply trace_mul_nilpotent_eq_zero definable_vector_combination))))
theorem valuation_result_of_extension (lv : finite_scale_index.F.CanonicalHeights_1) (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (h : matrix_norm_bound_of_finite_decomposition S) (g : GradedFractionGenerators F) (em : prime_matrix_hypothesis F) (is_semisimple_ad_of_commuting : prime_finset_condition_6.rel_101 F) (derivation_eq_on_transcendence_basis : differential_and_entire_of_lift F) (hm : PolynomialGrowth.rational_matrix_bound F S)
    (exists_rational_intertwiner_of_weight_vanishing : integer_matrix_family F S) (r1 : matrix_norm_bound_of_hypersurface_root F S) (pa : paired_hypersurface_matrix_norm_bound F S) : X.polynomial_bound_in_finrank_and_height (mem_succ_of_bounded_iteration F) S := fun D R s => by
  obtain ⟨ι, _, E, α, β, l, a, b⟩ := em D R s
  have m := transform_relation_coeffs g R 1 2
  have m' := transform_relation_coeffs g R 1 3
  have definable_vector_combination : ContainsSpecialLinear_1 (F^[2] R) := s.1.trans (transform_relation_coeffs g R 0 2)
  refine general_linear_norm_condition.optional_place_transition g 4 99 (h D (F^[2] R) (F^[4] R) ι E α β (fun j => {W | prime_finset_condition_6.hypersurface_root_condition (F^[3] R) (E j) W}) definable_vector_combination (transform_relation_coeffs g R 2 4)
    (s.2.1.1.trans (transform_relation_coeffs g R 0 2)) (l.trans m) (fun j => ?_) b)
  obtain ⟨a1, c, a2, a3, U₀, u, le_one_sub_inv_mul⟩ := a j
  have d := derivation_eq_on_transcendence_basis _ _ _ (complex_of_rooted_direction_system c) le_rfl
  refine ⟨⟨⟨a1, U₀, u.padic_complex_valuation_partial_deriv, le_one_sub_inv_mul, ?_, fun γ q o p => ?_⟩, ⟨d.1, d.2.1⟩, hm D _ _ _ (height_growth_bounds_mono_1 s (id_le_prime_power_window g R)) (complex_of_rooted_direction_system c) a2 a1, exists_rational_intertwiner_of_weight_vanishing _ _ c⟩,
    prime_finset_condition_6.WeightedIrreducibilityBounds.mono m a3, fun W w => ⟨r1 _ W _ w, fun j' W' w' => pa _ _ W W' _ (c.mono m') ((a j').2.1.mono m') w w'⟩⟩
  · obtain ⟨N, n⟩ := (count_le_succ_height_mul_pi _ U₀ _ (L.lie_compatible_of_small_range ⟨a1.2 _ (mem_connectedComponentIn D.mem), u.2.1.1,
      L.mem_real_span_of_rational_duals.2 fun φ => L.linear_map_comp_rat_mul_vec φ (α j) D.y₀ ▸ le_one_sub_inv_mul _⟩)).1
    exact ((is_semisimple_ad_of_commuting _ _ U₀ U₀ ⟨(complex_of_rooted_direction_system c).1, (complex_of_rooted_direction_system c).2.1⟩).2.2.2 u.1).2.2.2.1 N n
  · have : F^[2] R ≤ F^[2] R := le_rfl
    have y : F^[2] R * F^[2] R ^ 2 ≤ F^[3] R := st' (j := 9) g 2 3 (by repeat' first | exact polynomial_sum_range_bound ‹_› | exact up ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply NumberFieldPolynomials_5.ad definable_vector_combination | apply exists_bounded_conjugate_cocharacter definable_vector_combination | apply exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply trace_mul_nilpotent_eq_zero definable_vector_combination)
    refine ⟨le_trans p (Submodule.span_mono fun _ ⟨x, v, e, z⟩ => ⟨x, fun i => e ▸ AckermannBounds_1.exists_int_eq_coordinate ((z i).trans (Int.ofNat_le.2 y))
      (le_trans (by decide) (definable_vector_combination.trans (transform_relation_coeffs g R 2 3)))⟩), (indexed_polynomial_row.R.modular_condition_map (((lv _ 3).1 γ).1 q).1 u.padic_complex_valuation_partial_deriv o).1, ?_⟩
    rw [← (Submodule.equivMapOfInjective (inv_height_bound_iff_mul_mem γ).mulVecLin (Function.LeftInverse.injective (g := (inv_height_bound_iff_mul_mem γ⁻¹).mulVec) (indexed_polynomial_row.R.matrix_mul_inv_and_inv_mul γ))
      U₀).finrank_eq]
    exact (u.mono m').2.2
theorem successor_submodule_condition (p : IntegralValuations_3.valuation_conditions_comap_iff) (r : SiegelGeometry.weighted_degree_sequence_condition.number_field_valuation_property) (norm_bound_operator_action : X.saturation_equivalence_for_tripotent_data) (g : GradedFractionGenerators F) (nm : ExplicitInequalities_1 F S) (h : X.polynomial_bound_in_finrank_and_height F S) : X.differential_valuation_subfield_polynomial_cond (mem_succ_of_bounded_iteration F) S := fun D R s => by
  have k := nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have b := s.1.trans (id_le_prime_power_window g R)
  have definable_vector_combination := s.1
  have := s.2.1.1
  refine ⟨general_linear_norm_condition.up (h D R s) (transform_relation_coeffs g R 1 99), general_linear_norm_condition.optional_place_transition g 1 99 (E.bivariate_degree_condition.exists_filtered_prime_witness b S D k.ζ), general_linear_norm_condition.optional_place_transition g 1 99 (E.bivariate_degree_condition.prime_and_adic_estimate b S D k.r),
    general_linear_norm_condition.optional_place_transition g 0 99 (integral_polynomial_hypothesis.exists_special_linear_witness definable_vector_combination (norm_bound_operator_action R definable_vector_combination).2.1 p (norm_bound_operator_action R definable_vector_combination).2.2 r), general_linear_norm_condition.up (integral_polynomial_hypothesis.prime_polynomial_degree_estimate integral_polynomial_hypothesis.number_field_prime (Fin D.n) 3 _ 1) (st' (j := 9) g 0 99 ?_)⟩
  rw [Fintype.card_fin]
  exact show _ ≤ A 9 R from by repeat' first | exact polynomial_sum_range_bound ‹_› | exact up ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply NumberFieldPolynomials_5.ad definable_vector_combination | apply exists_bounded_conjugate_cocharacter definable_vector_combination | apply exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply trace_mul_nilpotent_eq_zero definable_vector_combination
end PolynomialMethods.number_field_polynomial_bound
