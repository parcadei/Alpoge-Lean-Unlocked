import P.PeriodInvarianceOverFiniteExtension_M85511
import P.ThetaRelationTransfer_M76773
import P.ExistsUniformPolynomialExponent_M41596
import P.PrimeReductionOfTraceNondegeneracy_M10155

set_option autoImplicit false
namespace PolynomialMethods.FiniteCoordinates
open finite_scale_index NumberFieldPolynomials_5 ClosedProjectiveEmbedding BinaryPolynomial_1
open SiegelGeometry (power_series_order_ideal)
variable {R R' j k : ℕ} {P : ℕ → Prop}

theorem bounded_range_condition.up (h : bounded_range_condition j R P) (e : j ≤ k := by decide) : is_compatible_lie_extension (A k R) P := h.imp fun _ h => ⟨NumberFieldPolynomials_5.up h.1 e, h.2⟩
theorem is_compatible_lie_extension.le (h : is_compatible_lie_extension R P) (e : R ≤ R') : is_compatible_lie_extension R' P := h.imp fun _ h => ⟨h.1.trans e, h.2⟩
theorem graded_bound_le_iterate {F : ℕ → ℕ} (g : GradedFractionGenerators F) (k R : ℕ) : A (9 * k) R ≤ F^[k] R := by
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [Function.iterate_succ_apply', mul_add, add_comm, ← iterate_bound_add]
    exact (g.le _).trans (g.mono i)
theorem translation_cocycle_identity (g : ℕ) : Fintype.card (power_series_order_ideal g) = g + g := by simp
theorem siegel_height_reduction {S : DerivationEmbeddingInvariance} (f : IsQuasiperiodicLift S) (sg : analytic_differentiability_condition_2) (B : ContainsSpecialLinear_1 R) {D : IsHypersurfacePresentation} {g : ℕ} (n : D.n ≤ R) (d : (scaled_mul_mem_filtration D.L ℤ).det.natAbs ≤ R)
    (h : g ≤ R) : bounded_range_condition 60 R (subfield_absolute_value S D g) := by
  obtain ⟨a2, l1, exists_square_decomposition_of_quartic, -, -, -, -, -, -, mul_vec_eq_zero_of_det_ne_zero, -, -, a3, pulled_back_operator_condition, c2, f1⟩ := f.integral_projection_criterion
  obtain ⟨count_le_succ_height_mul_pi, lie_normalizer_reduction_1, weierstrass_invariants_and_torsion_mem, -, local_condition_of_not_dvd, integral_base_of_positive_level, integral_projection_criterion, -⟩ := f.xs
  have tendsto_inv_pow_at_top_zero := AnalyticLinearMaps.exists_hermitian_lie_representation l1
  have r1 := AnalyticLinearMaps.prime_matrix_of_trace_nondegeneracy l1 count_le_succ_height_mul_pi
  have i : Fintype.card (power_series_order_ideal g) ≤ A 1 R := (translation_cocycle_identity g).trans_le (NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.polynomial_sum_range_bound h) (NumberFieldPolynomials_5.polynomial_sum_range_bound h))
  have G : 4 * Fintype.card (power_series_order_ideal g) ≤ A 2 R := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)) i
  have z := sg _ _ (NumberFieldPolynomials_5.exi_138 B) G
  rw [iterate_bound_add] at z
  have B' := NumberFieldPolynomials_5.exi_138 (j := 9 + 2) B
  have := finite_coordinate_extension_1 (NumberFieldPolynomials_5.exi_138 (j := 20) B') l1 integral_projection_criterion r1 (AnalyticLinearMaps.prime_matrix_of_differential_condition (AnalyticLinearMaps.finite_evaluation_model l1)) rfl (NumberFieldPolynomials_5.polynomial_sum_range_bound (NumberFieldPolynomials_5.up G))
    (LocalSubgroupData.finite_coordinate_range_bound_1 B' l1 lie_normalizer_reduction_1 tendsto_inv_pow_at_top_zero r1 D (NumberFieldPolynomials_5.up i)).up (valuation_normalization_condition.theta_relation_transfer_1 B' a2 l1 count_le_succ_height_mul_pi lie_normalizer_reduction_1 tendsto_inv_pow_at_top_zero r1 D z.io (NumberFieldPolynomials_5.polynomial_sum_range_bound n) (NumberFieldPolynomials_5.polynomial_sum_range_bound d))
    (coordinate_bound_of_coefficient_norm B' l1 tendsto_inv_pow_at_top_zero r1 (AnalyticLinearMaps.finite_evaluation_model l1) D z.io).up (PolynomialContinuity_3.bounded_range_of_theta_integral B' r1 (differential_field_condition_11.derivation_of_leibniz_1 extended_lie_algebra.padic_operator_condition.exists_approx_of_decomposition_invariant) valued_extension D z.io).up
    (SiegelFieldExtensions.approximation_range_bound B' a3 integral_base_of_positive_level weierstrass_invariants_and_torsion_mem local_condition_of_not_dvd r1 S D z).up (finite_family_range_bound B' l1 exists_square_decomposition_of_quartic mul_vec_eq_zero_of_det_ne_zero z) (finite_coordinates_bounded_range B' l1 exists_square_decomposition_of_quartic pulled_back_operator_condition c2 f1 z).up
  exact this.imp fun _ h => ⟨NumberFieldPolynomials_5.up (h.1.trans_eq (iterate_bound_add.trans iterate_bound_add)), h.2⟩
theorem frobenius_semilinear_generation {S : DerivationEmbeddingInvariance} (f : IsQuasiperiodicLift S) (sg : analytic_differentiability_condition_2) (B : ContainsSpecialLinear_1 R) {g : ℕ} (h : g ≤ R) : bounded_range_condition 45 R (restricted_absolute_value g) := by
  obtain ⟨-, l1, exists_square_decomposition_of_quartic, exists_affine_fourth_power_repr, count_le_succ_height_mul_pi, polynomial_continuity_2, lie_normalizer_reduction_1, polynomial_matrix_data_5, lie_compatible_arithmetic_action, -, -, a1, -, pulled_back_operator_condition, c2, f1⟩ := f.integral_projection_criterion
  have G : BoundedCentralizerWitness g ≤ A 3 R := by
    rw [BoundedCentralizerWitness, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, translation_cocycle_identity]
    exact NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.polynomial_sum_range_bound h) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.polynomial_sum_range_bound h) (NumberFieldPolynomials_5.polynomial_sum_range_bound h)) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by simp)))
  exact (differential_matrix_extension_bound (NumberFieldPolynomials_5.exi_138 (NumberFieldPolynomials_5.exi_138 B)) l1 exists_square_decomposition_of_quartic exists_affine_fourth_power_repr count_le_succ_height_mul_pi polynomial_continuity_2 lie_normalizer_reduction_1 polynomial_matrix_data_5 lie_compatible_arithmetic_action a1 pulled_back_operator_condition c2 f1 (sg _ _ (NumberFieldPolynomials_5.exi_138 B) (NumberFieldPolynomials_5.polynomial_sum_range_bound h)) (sg _ _ (NumberFieldPolynomials_5.exi_138 B) G)).imp
    fun _ h => ⟨NumberFieldPolynomials_5.up (h.1.trans_eq (iterate_bound_add.trans iterate_bound_add)), h.2⟩

theorem core_condition_iterate (kf : K.power_series_valuation_hypothesis) (integral_field_realization_norm_of_coords : matrix_norm_mul_pow_sum_bound) (sg : analytic_differentiability_condition_2) {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (f : IsQuasiperiodicLift S) (transfer_invariant_valuation_predicate : GradedFractionGenerators F) (lc : prime_measure_bound_condition_1.tagged_matrix_uniform_bound F) :
    theta_relation_bound S F^[98] := fun D U₀ R B i e => by
  obtain ⟨a2, l1, exists_square_decomposition_of_quartic, -, -, -, -, -, -, -, base, a1, -, pulled_back_operator_condition, c2, f1⟩ := f.integral_projection_criterion
  obtain ⟨count_le_succ_height_mul_pi, lie_normalizer_reduction_1, -, t1, local_condition_of_not_dvd, -, -, lie_normalizer_reduction_bound, gen⟩ := f.xs
  obtain ⟨exists_monic_division_degree_bound, ne, mul_le_small_rpow, differential_span_of_derivation_stability, h_loc_9632, adjoint_transform_sub_valuation_le, log, h_loc_23459, clear_denominators_of_polynomial_relation, mk, x⟩ := f.e
  have n := i.sz.1
  have d := mul_ad_eq_zero_of_weights B i.sz
  obtain ⟨eq_zero_of_forall_lie_eq_zero, t, tor⟩ := PeriodUniformization.exists_conjugates_length_le_finrank B exists_monic_division_degree_bound ne mul_le_small_rpow differential_span_of_derivation_stability h_loc_9632 adjoint_transform_sub_valuation_le x kf integral_field_realization_norm_of_coords a2 log h_loc_23459 clear_denominators_of_polynomial_relation mk polynomial_relation_condition_holds_9 valued_extension (OrthogonalIdempotentDecomposition.pol_100 a2) lie_normalizer_reduction_bound gen i e
  obtain ⟨block_matrix_complexity_bound, e₀, eval_sum_smul_basis⟩ := e.1
  obtain ⟨c₀, c₁, exists_injective_matrix_extension⟩ : bounded_range_condition 5 R (analytic_matrix_condition_at D) := ⟨_, NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B (NumberFieldPolynomials_5.polynomial_sum_range_bound n)) (NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)) (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B (NumberFieldPolynomials_5.polynomial_sum_range_bound n) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)))),
    fun y m => let ⟨_, h⟩ := OrthogonalIdempotentDecomposition.pol_100 a2 D; ⟨(h y m).1, (h y m).2.1, OrthogonalIdempotentDecomposition.factorial_coordinate_bound a2 D y m, (h y m).2.2.2⟩⟩
  have re := (exponential_coordinate_bound_1 W.exists_uniform_distance_coefficient a2 count_le_succ_height_mul_pi lie_normalizer_reduction_1 D).2
  have r : 4 * ((D.n + 1) ^ D.n * 2) ≤ A 40 R :=
    NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B (NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.polynomial_sum_range_bound n) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide))) (NumberFieldPolynomials_5.polynomial_sum_range_bound n)) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)))
  have B₁ := NumberFieldPolynomials_5.exi_138 (j := 60) (NumberFieldPolynomials_5.exi_138 (j := 40) B)
  have u : ∀ {a}, a ≤ A 40 R → a ≤ A 45 (A 60 (A 40 R)) := fun h => NumberFieldPolynomials_5.polynomial_sum_range_bound (NumberFieldPolynomials_5.polynomial_sum_range_bound h)
  have v : ∀ {a}, a ≤ A 45 (A 60 (A 40 R)) → a ≤ F (A 45 (A 60 (A 40 R))) := fun h => (NumberFieldPolynomials_5.polynomial_sum_range_bound h).trans (transfer_invariant_valuation_predicate.le _)
  have B₀ : ContainsSpecialLinear_1 _ := v (NumberFieldPolynomials_5.exi_138 B₁)
  obtain ⟨isa_101, a₀, norm_bound_operator_action⟩ := Ab.prime_reduction_of_trace_nondegeneracy B₀ l1 exists_square_decomposition_of_quartic base a1 pulled_back_operator_condition c2 f1 count_le_succ_height_mul_pi lie_normalizer_reduction_1 t1 valued_extension local_condition_of_not_dvd gen exists_injective_matrix_extension re eval_sum_smul_basis tor (LevelFieldConditions.exists_field_containing_coordinate_ratios valued_extension gen tor)
    (fun g h => siegel_height_reduction f sg (NumberFieldPolynomials_5.exi_138 B) (NumberFieldPolynomials_5.polynomial_sum_range_bound n) (NumberFieldPolynomials_5.up d) (h.trans r)) (fun g h => is_compatible_lie_extension.le (frobenius_semilinear_generation f sg B₁ h) (v le_rfl))
    (fun g h => lc D.n D.L (power_series_order_ideal g) c₀ _ (NumberFieldPolynomials_5.exi_138 B₁) (u (NumberFieldPolynomials_5.polynomial_sum_range_bound n)) (fun a b c => by
      rw [Int.abs_eq_natAbs]; exact_mod_cast u (NumberFieldPolynomials_5.polynomial_sum_range_bound (i.sz.2 a b c))) ((translation_cocycle_identity g).trans_le (NumberFieldPolynomials_5.ad B₁ (NumberFieldPolynomials_5.polynomial_sum_range_bound h) (NumberFieldPolynomials_5.polynomial_sum_range_bound h))) (u (NumberFieldPolynomials_5.up c₁))
      ⟨_, D.mem⟩) (v (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)) (v (u (NumberFieldPolynomials_5.polynomial_sum_range_bound e₀))) (v (u t)) (v (u t)) (v (u (NumberFieldPolynomials_5.up d)))
  refine ⟨_, le_trans (b := A (9 * 4) (F (A 45 (A 60 (A 40 R))))) ?_ ?_, coordinate_bound_of_local_estimates exists_injective_matrix_extension eval_sum_smul_basis (local_coordinate_bound_3 valued_extension exists_injective_matrix_extension tor) norm_bound_operator_action⟩
  · have n := v (u (NumberFieldPolynomials_5.polynomial_sum_range_bound n))
    have c := v (u (NumberFieldPolynomials_5.up c₁))
    exact NumberFieldPolynomials_5.ad (j := 35) B₀ (NumberFieldPolynomials_5.ad B₀ (NumberFieldPolynomials_5.ad B₀ (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide)) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ (NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ (NumberFieldPolynomials_5.polynomial_sum_range_bound n)) (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ (NumberFieldPolynomials_5.ad B₀ (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ (NumberFieldPolynomials_5.polynomial_sum_range_bound c)
      (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide))) (NumberFieldPolynomials_5.polynomial_sum_range_bound n)) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide))) (NumberFieldPolynomials_5.polynomial_sum_range_bound n))) (NumberFieldPolynomials_5.polynomial_sum_range_bound (v (u (NumberFieldPolynomials_5.up d)))))) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide))
        (NumberFieldPolynomials_5.polynomial_sum_range_bound (v (u t))))) (NumberFieldPolynomials_5.polynomial_sum_range_bound (v (u (NumberFieldPolynomials_5.polynomial_sum_range_bound e₀))))) (NumberFieldPolynomials_5.up a₀)
  · rw [iterate_bound_add, iterate_bound_add]
    refine (graded_bound_le_iterate transfer_invariant_valuation_predicate 4 _).trans ((transfer_invariant_valuation_predicate.mono.iterate 4 (transfer_invariant_valuation_predicate.mono ((level_bound_mono (by decide)).trans (graded_bound_le_iterate transfer_invariant_valuation_predicate 93 R)))).trans_eq ?_)
    rw [← Function.iterate_succ_apply, ← Function.iterate_add_apply]
end PolynomialMethods.FiniteCoordinates
