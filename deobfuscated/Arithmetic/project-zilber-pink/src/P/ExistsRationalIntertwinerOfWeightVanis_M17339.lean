import P.PeriodFunctionSpace_M80517
import P.ExistsUniformIntegralSpanBound_M83926
import P.HypersurfaceSizeCondition_M94070
import P.BlockMatrixCommutatorEq_M17472
import P.PrimeAndAdicEstimate_M64651
import P.HeightGrowthBoundsMono_M71428
import P.NumberFieldMatrixDimensionBound_M14002
import P.AevalPreservesCongruence_M86627

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.number_field_polynomial_bound
open finite_scale_index NumberFieldPolynomials_5 ArithmeticLinearRelations Matrix
open J (id_le_prime_power_window)
section
variable (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance)
def differential_and_entire_of_lift := multivariate_polynomial_condition_29.valuation_derivation_principle F fun D _ b => ReductionBounds D b ∧ prime_matrix_lifting_condition D b ∧ general_linear_norm_condition b (finite_prime_data_2 (1 + D.n + D.n))
def core_data_matrix_norm_bounds : Prop := ∀ D n R, prime_finset_condition_6.has_valuation_pullback_bounds R D → n ≤ R → general_linear_norm_condition (F R) (core_data_2 S D n) ∧ general_linear_norm_condition (F R) (finite_matrix_bound_3 S D) ∧ general_linear_norm_condition (F R) (core_data_3 S D)
def integer_matrix_family := X.field_tower_property F (global_valuation_specialization S)
def integral_matrix_family := X.field_tower_property F (absolute_value_field_data S)
def matrix_norm_bound_of_differential_valuation : Prop := ∀ D n R, prime_finset_condition_6.has_valuation_pullback_bounds R D → n ≤ R → general_linear_norm_condition (F R) (core_data_witness_predicate S D n)
end
variable {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} {D : IsHypersurfacePresentation} {R a b j n : ℕ} {P : ℕ → Prop}
theorem general_linear_norm_condition.up (h : general_linear_norm_condition a P) (l : a ≤ b) : general_linear_norm_condition b P := h.imp fun _ h => ⟨h.1.trans l, h.2⟩
theorem general_linear_norm_condition.optional_place_transition (g : GradedFractionGenerators F) (i k : ℕ) (h : general_linear_norm_condition (A j (F^[i] R)) P) (l : j + 9 * i ≤ 9 * k := by decide) : general_linear_norm_condition (F^[k] R) P :=
  h.up (st' g i k le_rfl l)
theorem transform_relation_coeffs (g : GradedFractionGenerators F) (R i k : ℕ) (l : i ≤ k := by decide) : F^[i] R ≤ F^[k] R := J.iterate_le_succ_level g l R
theorem complex_of_rooted_direction_system (h : prime_finset_condition_6.has_valuation_pullback_bounds R D) : HeightGrowthBounds D R := let ⟨_, _, _, _, _, _, _, _, d⟩ := h; d.exists_limit_polynomial_system.2.2.1.1
theorem commuting_integral_family_bound (h : prime_finset_condition_6.has_valuation_pullback_bounds R D) : W.valuative_differential_condition D := let ⟨_, _, _, _, _, _, _, _, d⟩ := h; d.exists_limit_polynomial_system.1.cut.exists_limit_polynomial_system.1
theorem prime_ideal_matrix_lift (nm : ExplicitInequalities_1 F S) (s : HeightGrowthBounds D R) (l : F R ≤ b) : bounded_coordinate_condition S D b := by
  obtain ⟨r, ⟨k, transcendence_basis_specialization_step, -, com_109, f, -, u⟩, -⟩ := nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  exact ⟨r.trans l, k, transcendence_basis_specialization_step.trans l, com_109, fun j h => ⟨u j h, fun ⟨P, p, e⟩ => polynomial_differential_condition_15.K.tripotent_decomposition_congr (polynomial_differentiation_condition_1.J.homogeneous_eval_weight f p) e⟩⟩
theorem period_function_space_2.exists_rational_intertwiner_of_weight_vanishing (h : period_function_space_2 S D n R) : polynomial_group_condition S D n R := let ⟨c, l, r, z, h, _⟩ := h
  ⟨c, l, r, z, fun D ι X M a b c d e f => let ⟨⟨w, h1, h2, h3⟩, h4⟩ := h D ι X M a b c d e f
    ⟨⟨w, h1, h2⟩, fun Ξ q => let ⟨s, 𝔇, _, _, h5, _⟩ := h3 Ξ q; ⟨s, 𝔇, h5⟩, h4⟩⟩
theorem eventual_additive_relation_bound (el : matrix_prime_hypothesis) (s : HeightGrowthBounds D R) : general_linear_norm_condition (A 11 R) (finite_prime_data_2 (1 + D.n + D.n)) := by
  have definable_vector_combination := s.1
  have := s.2.1.1
  exact image_kernel_factorizations (el _ (A 2 R) (exi_138 definable_vector_combination) (by repeat' first | exact polynomial_sum_range_bound ‹_› | exact up ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply NumberFieldPolynomials_5.ad definable_vector_combination | apply mu definable_vector_combination | apply exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply trace_mul_nilpotent_eq_zero definable_vector_combination))
theorem matrix_bound_of_height (el : matrix_prime_hypothesis) (eq : hypersurface_size_condition_1) (s : HeightGrowthBounds D R) : general_linear_norm_condition (A 41 R) (hypersurface_size_specialization D) :=
  image_kernel_factorizations (eq D _ (exi_138 s.1) (polynomial_expression_estimate (height_growth_bounds_mono_1 s (polynomial_sum_range_bound le_rfl))) (eventual_additive_relation_bound el s))

theorem hypersurface_size_of_iteration (el : matrix_prime_hypothesis) (eq : hypersurface_size_condition_1) (g : GradedFractionGenerators F) : multivariate_polynomial_condition_29.hypersurface_size_condition_1 (mem_succ_of_bounded_iteration F) := fun D R b s l x m a h u => by
  obtain ⟨c, _, e⟩ := matrix_bound_of_height el eq s
  obtain ⟨G, q, μ, v⟩ := (e x m a R h).1 u
  have definable_vector_combination := s.1
  have : R ≤ R := le_rfl
  have y : (R + 2) ^ c ≤ b := (st' (j := 42) g 0 99 (show _ ≤ A 42 R from by repeat' first | exact polynomial_sum_range_bound ‹_› | exact up ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply NumberFieldPolynomials_5.ad definable_vector_combination | apply exists_bounded_conjugate_cocharacter definable_vector_combination | apply exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply trace_mul_nilpotent_eq_zero definable_vector_combination)).trans l
  exact ⟨G, q, μ, ⟨v.sz.1, v.sz.2.1, fun p w => ⟨(v.sz.2.2 p w).1.trans y, fun i => ((v.sz.2.2 p w).2 i).trans (Int.ofNat_le.2 y)⟩⟩,
    v.exists_glued_residue_data, v.aut⟩
theorem derivation_eq_on_transcendence_basis (cont_diff_at_smul_fderiv_apply : PolynomialGrowth.finite_matrix_condition_2) (el : matrix_prime_hypothesis) (ke : field_integral_degree_bound_condition) (pi : finite_matrix_compatibility) (eq : hypersurface_size_condition_1) (g : GradedFractionGenerators F) (pow_100 : paired_rep_number_field_matrix_condition F) (pt : prime_matrix_data F) : differential_and_entire_of_lift (mem_succ_of_bounded_iteration F) :=
  fun D R b s l => by
  have l1 := (transform_relation_coeffs g R 1 99).trans l
  have s1 := height_growth_bounds_mono_1 s (id_le_prime_power_window g R)
  exact ⟨⟨s1.1.trans l1, polynomial_expression_estimate (height_growth_bounds_mono_1 s1 l1), pow_100 D R b s l1, (general_linear_norm_condition.optional_place_transition g 0 99 (cont_diff_at_smul_fderiv_apply D R s.1 (polynomial_expression_estimate s))).up l,
    (general_linear_norm_condition.optional_place_transition g 1 99 (pi ke D _ s1.1 (polynomial_expression_estimate s1) (pt D R _ s le_rfl))).up l, (general_linear_norm_condition.optional_place_transition g 0 99 (matrix_bound_of_height el eq s)).up l⟩, pt D R b s l1,
    (general_linear_norm_condition.optional_place_transition g 0 99 (eventual_additive_relation_bound el s)).up l⟩
theorem period_space_step (g : GradedFractionGenerators F) (ws : X.period_function_space_2 F S) (c : prime_finset_condition_6.has_valuation_pullback_bounds R D) (l : n ≤ R) : period_function_space_2 S D (n + D.n) (F^[2] R) :=
  ws D _ _ (c.mono (id_le_prime_power_window g R)) le_add_self (st' (j := 1) g 0 1 (NumberFieldPolynomials_5.ad (j := 0) (complex_of_rooted_direction_system c).1 l (complex_of_rooted_direction_system c).2.1.1))
theorem integral_matrix_of_iteration (dou_100 : arithmetic_field_condition_2 S) (theta_valuation_criterion : bounded_integral_lie_matrix_realization S) (g : GradedFractionGenerators F) (nm : ExplicitInequalities_1 F S) (derivation_residue_set : X.analytic_map_differential_bound F) (ws : X.period_function_space_2 F S) (sp : AdjointGeneratingTriple.theta_number_field_differential_condition F) : core_data_matrix_norm_bounds (mem_succ_of_bounded_iteration F) S :=
  fun D n R c l => by
  have s := complex_of_rooted_direction_system c
  have s2 := height_growth_bounds_mono_1 s (transform_relation_coeffs g R 0 2)
  have count_le_succ_height_mul_pi : A 20 (F^[2] R) ≤ F^[5] R := st' g 2 5 le_rfl
  have inv_seven_mem_valuation_subring := height_growth_bounds_mono_1 s (polynomial_sum_range_bound (j := 16) (transform_relation_coeffs g R 0 7))
  have z := dou_100 D _ _ (A 7 (F^[7] R)) s2.1 (polynomial_expression_estimate s2) (prime_ideal_matrix_lift nm s (transform_relation_coeffs g R 1 2)) (general_linear_norm_condition.up (derivation_residue_set _ R s.1 s.2.1.1) (transform_relation_coeffs g R 1 2)) (period_space_step g ws c l)
    (polynomial_sum_range_bound (count_le_succ_height_mul_pi.trans (transform_relation_coeffs g R 5 7))) fun y h => bounded_family_of_germ_expression g nm sp (height_growth_bounds_mono_1 s (transform_relation_coeffs g R 0 5)) (is_adjoint_weight_basis.Int_101.germ_bound_of_dvd h count_le_succ_height_mul_pi)
  rw [iterate_bound_add] at z
  obtain ⟨a1, a2, a3⟩ := theta_valuation_criterion D n _ c.padic_complex_valuation_partial_deriv inv_seven_mem_valuation_subring.1 (polynomial_expression_estimate inv_seven_mem_valuation_subring) z
  exact ⟨general_linear_norm_condition.optional_place_transition g 7 99 (image_kernel_factorizations (i := 46) a1), general_linear_norm_condition.optional_place_transition g 7 99 (image_kernel_factorizations (i := 46) a2), general_linear_norm_condition.optional_place_transition g 7 99 (image_kernel_factorizations (i := 56) a3)⟩
theorem prime_condition_of_integral_matrix (theta_valuation_criterion : core_data_matrix_norm_bounds F S) : X.prime_parameter F S := fun D R c => (theta_valuation_criterion D 0 R c R.zero_le).2.1
theorem analytic_bound_of_arithmetic_data (fr : continuous_measure_condition) (h : number_field_absolute_value_condition_17 S) (g : GradedFractionGenerators F) (nm : ExplicitInequalities_1 F S) (mul_le_small_rpow : prime_matrix_family S F) (theta_valuation_criterion : core_data_matrix_norm_bounds F S) : X.number_field_absolute_value_condition_17 (mem_succ_of_bounded_iteration F) S := fun D R c =>
  have s := height_growth_bounds_mono_1 (complex_of_rooted_direction_system c) (id_le_prime_power_window g R)
  general_linear_norm_condition.optional_place_transition g 1 99 (h fr D _ s.1 s.2.1.1 (prime_ideal_matrix_lift nm (complex_of_rooted_direction_system c) le_rfl) (mul_le_small_rpow D R _ (complex_of_rooted_direction_system c) le_rfl) (theta_valuation_criterion D 0 R c R.zero_le).2.2)
theorem successor_field_condition (weighted_projectors_mul_inverse : SiegelGeometry.F.zilber_pink_height_bound_13) (ch : prime_matrix_lift_condition) (integral_field_realization_norm_of_coords : ad_complexity_at_twice_dimension_sq) (tr : matrix_submodule_stability) (ta : matrix_submodule_generation) (h : prime_map_matrix_norm_bound S) (g : GradedFractionGenerators F) (derivation_eq_on_transcendence_basis : differential_and_entire_of_lift F) (ws : X.period_function_space_2 F S) :
    X.prime_map_matrix_norm_bound (mem_succ_of_bounded_iteration F) := fun D R c => by
  have s := complex_of_rooted_direction_system c
  have definable_vector_combination := s.1
  have := s.2.1.1
  have := abs_det_le_of_expression_bound definable_vector_combination (polynomial_expression_estimate s)
  obtain ⟨d1, -, d2⟩ := derivation_eq_on_transcendence_basis D R _ s le_rfl
  obtain ⟨n, l, t⟩ := ta ch D R (F^[6] R) (commuting_integral_family_bound c) definable_vector_combination ‹_› (transform_relation_coeffs g R 0 6) (general_linear_norm_condition.optional_place_transition g 1 6 (tr integral_field_realization_norm_of_coords D _ d1 d2))
    ⟨_, st' (j := 9) g 0 6 (show _ ≤ A 9 R from by repeat' first | exact polynomial_sum_range_bound ‹_› | exact up ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply NumberFieldPolynomials_5.ad definable_vector_combination | apply exists_bounded_conjugate_cocharacter definable_vector_combination | apply exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply trace_mul_nilpotent_eq_zero definable_vector_combination), finitary_prime_condition.number_field_matrix_dimension_bound D (commuting_integral_family_bound c)⟩ fun f _ =>
      ⟨general_linear_norm_condition.up (finitary_prime_condition.EventuallyRingHom.valuation_step_of_product_dimension_bound f) (st' (j := 13) g 0 6 (show _ ≤ A 13 R from by repeat' first | exact polynomial_sum_range_bound ‹_› | exact up ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply NumberFieldPolynomials_5.ad definable_vector_combination | apply exists_bounded_conjugate_cocharacter definable_vector_combination | apply exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply trace_mul_nilpotent_eq_zero definable_vector_combination)),
        general_linear_norm_condition.up (finitary_prime_condition.Adj_101.number_field_matrix_estimate_6 weighted_projectors_mul_inverse finitary_prime_condition.Adj_101.bilinear_zero_and_self D (commuting_integral_family_bound c) f) (st' (j := 13) g 0 6 (show _ ≤ A 13 R from by repeat' first | exact polynomial_sum_range_bound ‹_› | exact up ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply NumberFieldPolynomials_5.ad definable_vector_combination | apply exists_bounded_conjugate_cocharacter definable_vector_combination | apply exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply trace_mul_nilpotent_eq_zero definable_vector_combination))⟩
  have h_loc_2295 := height_growth_bounds_mono_1 s (transform_relation_coeffs g R 0 9)
  exact general_linear_norm_condition.optional_place_transition g 9 99 (h D n _ c.padic_complex_valuation_partial_deriv h_loc_2295.1 (polynomial_expression_estimate h_loc_2295) (l.trans (transform_relation_coeffs g R 6 9)) (general_linear_norm_condition.optional_place_transition g 6 9 t)
    (period_space_step g ws (c.mono (transform_relation_coeffs g R 0 7)) (l.trans (transform_relation_coeffs g R 6 7))).exists_rational_intertwiner_of_weight_vanishing)
theorem matrix_bound_of_absolute_value (fr : continuous_measure_condition) (dg : reduction_finite_matrix_condition S) (total_degree_aeval_le_sq : finite_matrix_bound_1 S) (h : global_valuation_condition_1 S) (g : GradedFractionGenerators F) (nm : ExplicitInequalities_1 F S) (derivation_eq_on_transcendence_basis : differential_and_entire_of_lift F) (ws : X.period_function_space_2 F S)
    (cont_diff_at_smul_fderiv_apply : X.number_field_absolute_value_condition_17 F S) : integer_matrix_family (mem_succ_of_bounded_iteration F) S := fun D R c =>
  have s := complex_of_rooted_direction_system c
  have d := (derivation_eq_on_transcendence_basis D R _ s le_rfl).1
  general_linear_norm_condition.optional_place_transition g 6 99 (h fr D _ (derivation_eq_on_transcendence_basis D R _ s (transform_relation_coeffs g R 1 6)).1 (prime_ideal_matrix_lift nm s (transform_relation_coeffs g R 1 6))
    (general_linear_norm_condition.optional_place_transition g 1 6 (dg fr D _ c.padic_complex_valuation_partial_deriv d (ws D _ R c le_rfl s.2.1.1).exists_rational_intertwiner_of_weight_vanishing)) (general_linear_norm_condition.up (cont_diff_at_smul_fderiv_apply D R c) (transform_relation_coeffs g R 1 6)) (general_linear_norm_condition.optional_place_transition g 1 6 (total_degree_aeval_le_sq D _ d)))
theorem symplectic_similitude_product_transport (ke : field_integral_degree_bound_condition) (h : square_corner_polynomial_hypothesis S) (g : GradedFractionGenerators F) (derivation_eq_on_transcendence_basis : differential_and_entire_of_lift F) (exists_rational_intertwiner_of_weight_vanishing : integer_matrix_family F S) (pt : prime_matrix_transform S F) : integral_matrix_family (mem_succ_of_bounded_iteration F) S := fun D R c =>
  general_linear_norm_condition.optional_place_transition g 1 99 (h ke D _ (derivation_eq_on_transcendence_basis D R _ (complex_of_rooted_direction_system c) le_rfl).1 (exists_rational_intertwiner_of_weight_vanishing D R c) (pt D R _ (complex_of_rooted_direction_system c) le_rfl))
theorem minimal_engel_le_of_mem (affine_relation_system_and : weierstrass_field_condition S) (h : number_field_valuation_condition_101 S) (g : GradedFractionGenerators F) (nu : X.finite_fiber_closure F) (ch : X.scale_dominance_valuation_extension F) (ta : X.differential_growth_condition F) (theta_valuation_criterion : core_data_matrix_norm_bounds F S) : matrix_norm_bound_of_differential_valuation (mem_succ_of_bounded_iteration F) S :=
  fun D n R c l =>
  have b := (complex_of_rooted_direction_system c).1
  have s := height_growth_bounds_mono_1 (complex_of_rooted_direction_system c) (transform_relation_coeffs g R 0 8)
  general_linear_norm_condition.optional_place_transition g 8 99 (h D n _ c.padic_complex_valuation_partial_deriv s.1 s.2.1.1 ((theta_valuation_criterion D n R c l).1.up (transform_relation_coeffs g R 1 8)) (general_linear_norm_condition.optional_place_transition g 1 8 (affine_relation_system_and n _ (b.trans (id_le_prime_power_window g R))
    (l.trans (id_le_prime_power_window g R)) (nu n R b l) (ch n R b l) (ta n R b l))) ((theta_valuation_criterion D n R c l).2.2.up (transform_relation_coeffs g R 1 8)))
end PolynomialMethods.number_field_polynomial_bound
