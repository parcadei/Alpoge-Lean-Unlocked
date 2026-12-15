import P.ValuationExtensionOfLocal_M75002
import P.ExistsChartForParameterFiber_M68469
import P.StageBoundMono_M44305
import P.IterationProdLeAckermann_M94266
import P.ConvexEquivariantParametrization_M54975
import P.ExistsRingMapsWithNilpotentImages_M78705

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.C
open finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation MvPolynomial Filter Topology PolynomialMethods PolynomialMethods.adjoint_mem_and_neg_eigenvalue
open SiegelGeometry (WittCoordinateLift)
open SiegelGeometry.holds_for_admissible_forms (sym scalar_tower_polynomial_comparison right_index_finset sym_of_symmetric analytic_at_sym_entry sym_injective_1 symmetrization_symmetric)
open PolynomialMatrix_4.AnalyticDegreeBounds (divisor_bound_mono satisfies_lie_constraints_mono degree_bound_mul valuation_bound_coordinate_transform)
open differentiable_function_integral_estimate.C.intermediate_field_valuation_extension_property (count_1 analytic_at_symmetric_coordinate analytic_at_symmetric_block_projection local_lift_action_mem)
open finite_scale_index.N.AnalyticPolynomialMaps (exists_arithmetic_projector_family integral_of_derivation_valuation_bounds)
variable {g r M n Z b : ℕ} {B : PeriodDomainRepresentation g} {κ : Type} {θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ} {𝔉 : complex_coordinate_condition B.D.n ℝ → Prop}

theorem theta_coordinate_divisor_data : SubspaceDivisorData fun 𝔉 c => theta_coordinate_bound r M B θ 𝔉 n c where
  un ι _ 𝔉 c k h hk e ι' L β _ Y T v f Q e0 e1 c1 y hf hQ hT hc := by
    obtain ⟨i, T', u, w, x⟩ := is_admissible_matrix.N.exists_fiber_sum_ge_div (fun _ : ι => (c : ℝ)) (fun i p => 𝔉 i p.2) (fun p m => (hT p m).2.1)
      ((mul_le_mul_of_nonneg_right (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact_mod_cast Nat.mul_le_mul_right c hk)
        (Real.rpow_nonneg (zero_le_one.trans y) _)).trans_lt hc)
    obtain ⟨p, m, p', m', k⟩ := h i e ι' L β Y T' v f Q e0 e1 c1 y hf hQ (fun p m => ⟨(hT p (u m)).1, w p m, (hT p (u m)).2.2⟩) x
    exact ⟨p, u m, p', u m', k⟩
  up _ _ _ _ h u l e ι' L β _ Y T v f Q e0 e1 c1 y hf hQ hT hc := h e ι' L β Y T v f Q e0 e1 c1 y hf hQ
    (fun p m => ⟨(hT p m).1, u _ (hT p m).2.1, (hT p m).2.2⟩)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (Real.rpow_nonneg (zero_le_one.trans y) _)).trans_lt hc)

theorem prime_power_window_estimate_1 [Fintype κ] (bounded_weighted_family_estimate : AnalyticFieldExtensions_2.tripotent_extension_condition) (coe : differentiable_function_integral_estimate.C.matrix_extension_property) (continuous_matrix_principle : differentiable_function_integral_estimate.C.paired_transform_analytic_at_and_fderiv) (tensor_valuation_bound : SiegelGeometry.holds_for_admissible_forms.continuous_derivative_bound_3) (polynomial_comparison_of_moments : polynomial_elimination_principle_2) (g_of_lefschetz_and_symmetric_operators : PolynomialMatrix_4.Num_100 (g + 1) M b)
    (h1 : b ≤ Z) (h2 : g + r ≤ Z) (h3 : n ≤ Z) (SeparatingRingProjections : ContainsSpecialLinear_1 Z) (ce : ind_102 B.D θ Z 𝔉) : theta_coordinate_bound r M B θ 𝔉 n (A 22 Z) := by
  classical
  intro e ι ScaledAdjointPair_1 β _ Y S v f Q he en h_loc_7631 hY hf hQ hS hc
  have h_loc_1412 := PolynomialMatrix_4.analytic_function_continuity_condition.mv_polynomial_condition_holds_2
  obtain ⟨a, level_integer_value, w, u, tez_100, twm_100, analytic_tensor_entry⟩ := ce
  obtain ⟨I, _, _, L₀, τ, z, s, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation, polynomial_reduction_of_finite_count, polynomial_criterion_of_valuation_bounds⟩ := polynomial_comparison_of_moments g r a M b (A 1 Z) g_of_lefschetz_and_symmetric_operators (NumberFieldPolynomials_5.polynomial_sum_range_bound h1) (NumberFieldPolynomials_5.ad (j := 0) SeparatingRingProjections h2 level_integer_value)
  rw [NumberFieldPolynomials_5.iterate_bound_add] at c1 c2 curve_point_vanishing_of_fiber_hypotheses polynomial_reduction_of_finite_count polynomial_criterion_of_valuation_bounds
  obtain ⟨L, l1, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr, count_le_succ_height_mul_pi⟩ := analytic_tensor_entry I L₀ z _ _ (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl) curve_point_vanishing_of_fiber_hypotheses c2
  rw [NumberFieldPolynomials_5.iterate_bound_add] at exists_square_decomposition_of_quartic exi_119 exists_affine_fourth_power_repr count_le_succ_height_mul_pi
  have exi_122 : A (9 + 1) Z ≤ A 16 Z := NumberFieldPolynomials_5.level_bound_mono (by decide)
  have evr_100 : 16 ≤ A 16 Z := NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations SeparatingRingProjections (by decide)
  have blm_100 : 2 * (n * (A 16 Z + A 16 Z)) ≤ A 19 Z := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter SeparatingRingProjections (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations SeparatingRingProjections (by decide)) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter SeparatingRingProjections (NumberFieldPolynomials_5.polynomial_sum_range_bound h3) (NumberFieldPolynomials_5.ad SeparatingRingProjections le_rfl le_rfl))
  have def_100 : n + A 16 Z ≤ A 19 Z := NumberFieldPolynomials_5.ad SeparatingRingProjections (NumberFieldPolynomials_5.polynomial_sum_range_bound h3) (NumberFieldPolynomials_5.level_bound_mono (by decide))
  have par_102 : LinearApproximation.exists_ring_maps_with_nilpotent_images (Fintype.card ι + (20 + 7) + 11) (A 19 Z) ≤ A 22 Z := by
    rw [← PolynomialMatrix_4.multilinear_map_list_sum, NumberFieldPolynomials_5.iterate_bound_succ (j := 21)]
    exact (ArithmeticAlgebra.refinement_le_ack_four _ _).trans (ack_le_ack (by decide) (NumberFieldPolynomials_5.ad SeparatingRingProjections (NumberFieldPolynomials_5.level_bound_mono (by decide))
      (le_trans (by omega) (NumberFieldPolynomials_5.ad SeparatingRingProjections (NumberFieldPolynomials_5.polynomial_sum_range_bound h3) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations SeparatingRingProjections (show 38 ≤ _ by decide))))))
  obtain ⟨K, hK⟩ := PolynomialMatrix_4.analytic_function_continuity_condition.polynomial_method I L _ _ evr_100 (by decide) exists_square_decomposition_of_quartic exi_119
  obtain ⟨F, f1, f2⟩ := PolynomialMatrix_4.C.exists_finite_zero_set_basis (Set.range f)
  obtain ⟨F', bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := PolynomialMatrix_4.C.exists_finite_zero_set_basis (Set.range Q)
  have auxiliary_polynomial_substitution_1 : ∀ t, sym (scalar_tower_polynomial_comparison (τ t)) = τ t := fun t => sym_of_symmetric (curve_point_bound_of_auxiliary_bounds t).1.1
  choose k ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq using fun n' : F => show ∃ k ≤ n, n'.1.IsHomogeneous k by
    obtain ⟨j, hj⟩ := f1 n'.2
    exact hj ▸ (hf j).1
  have mul_idempotent_both : ∀ x ∈ PolarizedPeriodData a, ∀ T (P : F), eval (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ ((T, w x) : B.P r)) P.1 = 0 ↔
      eval (fun i => is_admissible_matrix.co M T i.1 * u x i.2) P.1 = 0 := fun x m T P => by
    obtain ⟨c, c0, q⟩ := (twm_100 x m).2.2.2.1
    rw [show exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ ((T, w x) : B.P r) = fun i => c * (is_admissible_matrix.co M T i.1 * u x i.2) from funext fun i => by
      rw [exists_generators_with_coordinate_ratios, q]; exact mul_left_comm _ _ _, PolynomialMatrix_4.C.homogeneous_ideal_vanishes_smul (scaled_product_le_scaled_sq P), mul_eq_zero_iff_left (pow_ne_zero _ c0)]
  choose! tt ht using fun p hp => show ∃ t, ((τ t, w (z t)) : B.P r) = p from
    let ⟨x, m, q⟩ := tez_100 _ (hS p hp).2.1
    let ⟨t, t1, t2⟩ := valuation_extension_of_approximation _ (hS p hp).1 x m
    ⟨t, Prod.ext t1 ((congrArg w t2).trans q)⟩
  have a1 : ∀ ξ, AnalyticAt ℂ (fun ξ : right_index_finset (g + r) ⊕ Fin a → ℂ => ξ ∘ Sum.inl) ξ := fun ξ =>
    analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 analyticAt_id _
  have a2 : ∀ ξ, AnalyticAt ℂ (fun ξ : right_index_finset (g + r) ⊕ Fin a → ℂ => ξ ∘ Sum.inr) ξ := fun ξ =>
    analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 analyticAt_id _
  have a3 : ∀ ξ : right_index_finset (g + r) ⊕ Fin a → ℂ, ξ ∘ Sum.inr ∈ PolarizedPeriodData a → AnalyticAt ℂ
      (fun ξ : right_index_finset (g + r) ⊕ Fin a → ℂ => smooth_transition_chain_rule ((sym (ξ ∘ .inl), w (ξ ∘ .inr)) : B.P r)) ξ := fun ξ m => analyticAt_pi_iff.2 (by
    rintro (i | i)
    exacts [analytic_at_sym_entry (a1 ξ) _ _, ((twm_100 _ m).2.1 i).comp_of_eq (a2 ξ) rfl])
  obtain ⟨_, m1, _, dot_product_singleton_words, d, ζ, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups, continuous_polynomial_of_lie_reduction⟩ := count_1 (N := F ⊕ F') (B := right_index_finset (g + r) ⊕ Fin a)
    (ψ := Sum.elim (fun P p => eval (fun i => is_admissible_matrix.co M (sym (p.2 ∘ .inl)) i.1 * u (p.2 ∘ .inr) i.2) P.1)
      fun P p => eval (Sum.elim p.1 (smooth_transition_chain_rule ((sym (p.2 ∘ .inl), w (p.2 ∘ .inr)) : B.P r))) P.1)
    PolynomialMatrix_4.C.prime_weight_bound_holds LinearApproximation.A.number_field_valuation_condition_holds_10 h_loc_1412 bounded_weighted_family_estimate K (L := L) (y := fun t => Sum.elim (scalar_tower_polynomial_comparison (τ t)) (z t)) (continuous_pi (by
      rintro (i | i)
      exacts [((valuation_bound_coordinate_transform h_loc_1412 (polynomial_reduction_of_finite_count _ _) curve_point_vanishing_of_fiber_hypotheses.exists_injective_aeval_in_adjoin).1 0).continuous, (continuous_apply i).comp curve_point_vanishing_of_fiber_hypotheses.ana_103.continuous]))
    (fun t t' h => integer_ring_criterion_of_saturation (Prod.ext ((auxiliary_polynomial_substitution_1 t).symm.trans ((congrArg sym (funext fun i => congrFun h (.inl i))).trans (auxiliary_polynomial_substitution_1 t')))
      (funext fun i => congrFun h (.inr i)))) (by
      rintro (P | P) d t
      · exact (AnalyticOnNhd.eval_mvPolynomial P.1 _ trivial).comp (analyticAt_pi_iff.2 fun i =>
          ((analytic_at_symmetric_coordinate coe continuous_matrix_principle M ((auxiliary_polynomial_substitution_1 t).symm ▸ (curve_point_bound_of_auxiliary_bounds t).1) i.1).comp_of_eq ((a1 _).comp analyticAt_snd) rfl).mul
            (((twm_100 _ (curve_point_vanishing_of_fiber_hypotheses.uniform_arithmetic_bounds t)).2.2.1 i.2).comp_of_eq ((a2 _).comp analyticAt_snd) rfl))
      · refine (AnalyticOnNhd.eval_mvPolynomial P.1 _ trivial).comp (analyticAt_pi_iff.2 ?_)
        rintro (i | i)
        exacts [analyticAt_pi_iff.1 analyticAt_fst i, analyticAt_pi_iff.1
          ((a3 (Sum.elim (scalar_tower_polynomial_comparison (τ t)) (z t)) (curve_point_vanishing_of_fiber_hypotheses.uniform_arithmetic_bounds t)).comp_of_eq analyticAt_snd rfl) i])
    (Sum.elim (fun i t => s t * is_admissible_matrix.co M (τ t) i.1 * u (z t) i.2) fun i t => smooth_transition_chain_rule ((τ t, w (z t)) : B.P r) i)
    (Sum.elim (fun P => rename (.inr ∘ .inl) P.1) fun P => rename (Sum.map id .inr) P.1) (D := A 16 Z + A 16 Z) (by
      rintro (i | i | i)
      exacts [degree_bound_mul (divisor_bound_mono (satisfies_lie_constraints_mono l1 (polynomial_criterion_of_valuation_bounds i.1)) exi_122) (exists_affine_fourth_power_repr i.2), divisor_bound_mono (satisfies_lie_constraints_mono l1 (polynomial_reduction_of_finite_count i.1 i.2)) (by omega), divisor_bound_mono (count_le_succ_height_mul_pi i) le_self_add]) (by
      rintro (P | P) <;> refine (totalDegree_rename_le _ _).trans ?_
      · exact (scaled_product_le_scaled_sq P).totalDegree_le.trans (ad_mul_vec_eq_inclusion_mul_ad_mul_projection P)
      · obtain ⟨j, hj⟩ := bracket_quadratic_form_le P.2
        exact hj ▸ hQ j) (by
      rintro (P | P) d t <;> simp only [Sum.elim_inl, Sum.elim_inr, eval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, auxiliary_polynomial_substitution_1]
      · exact (congrArg (eval · P.1 = 0) (funext fun i => mul_assoc _ _ _)).to_iff.trans
          ((congrArg (· = 0) (PolynomialMatrix_4.C.homogeneous_ideal_vanishes_smul (scaled_product_le_scaled_sq P) _ _)).to_iff.trans (mul_eq_zero_iff_left (pow_ne_zero _ (curve_point_bound_of_auxiliary_bounds t).2)))
      · exact (congrArg (eval · P.1 = 0) (funext fun o => by cases o <;> rfl)).to_iff)
    (by omega) blm_100 (hK _ .inr _ (le_of_add_le_right def_100) (by rw [Fintype.card_sum]; omega)) hY (S.image tt)
    (fun t => v (τ t, w (z t))) (Finset.forall_mem_image.2 fun p hp => ⟨by
      rintro (P | P) <;> simp only [Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, auxiliary_polynomial_substitution_1]
      · obtain ⟨j, hj⟩ := f1 P.2
        rw [← mul_idempotent_both _ (curve_point_vanishing_of_fiber_hypotheses.uniform_arithmetic_bounds _), ht p hp]
        exact hj ▸ (hS p hp).2.2.1 j
      · obtain ⟨j, hj⟩ := bracket_quadratic_form_le P.2
        rw [ht p hp]
        exact hj ▸ (hS p hp).2.2.2.1 j, (ht p hp).symm ▸ (hS p hp).2.2.2.2⟩) (by
      rw [Finset.card_image_of_injOn fun p hp q hq h => (ht p hp).symm.trans
        ((congrArg (fun t => ((τ t, w (z t)) : B.P r)) h).trans (ht q hq))]
      exact (mul_le_mul (Nat.cast_le.2 par_102) (Real.rpow_le_rpow_of_exponent_le hY (one_div_le_one_div_of_le (Nat.cast_pos.2 he)
        (Nat.cast_le.2 (by omega)))) (Real.rpow_nonneg (zero_le_one.trans hY) _) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨⟨p, hp, rfl⟩, p', hp', rfl⟩ := And.intro (Finset.mem_image.1 m1) (Finset.mem_image.1 dot_product_singleton_words)
  choose H H0 hH using continuous_polynomial_of_lie_reduction
  have z0 : ζ 0 ∘ .inr ∈ PolarizedPeriodData a := lift_compatibility_of_intertwining ▸ curve_point_vanishing_of_fiber_hypotheses.uniform_arithmetic_bounds _
  have s0 : sym (ζ 0 ∘ .inl) = τ (tt p) := lift_compatibility_of_intertwining ▸ auxiliary_polynomial_substitution_1 _
  have op : IsOpen (PolarizedPeriodData a) := by
    rw [PolarizedPeriodData, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j => (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt continuous_const (by fun_prop))
  obtain ⟨ρ, r1, r2⟩ := exists_arithmetic_projector_family ((((a3 _ z0).comp g2).eventually_analyticAt.and g1.eventually_analyticAt).and
    (((((a2 _).comp g2).continuousAt.eventually ((op.eventually_mem z0).and (eventually_nhdsWithin_iff.1 (twm_100 _ z0).2.2.2.2))).and
      (((analytic_at_symmetric_block_projection _).comp ((a1 _).comp g2)).continuousAt.eventually_mem ((tensor_valuation_bound g).1.mem_nhds ((local_lift_action_mem (symmetrization_symmetric _)).2
        (Set.mem_of_eq_of_mem s0 (curve_point_bound_of_auxiliary_bounds _).1))))).and (determinant_bounds_of_local_subgroups.and (eventually_all.2 fun e => eventually_all.2 (hH e)))))
  have o := integral_of_derivation_valuation_bounds fun t ht => (r1 t ht).1.1
  rw [← lift_compatibility_of_intertwining] at polynomial_bound_of_joint_filtration
  refine ⟨p, hp, p', hp', fun t => (sym (ζ (ρ * t) ∘ .inl), w (ζ (ρ * t) ∘ .inr)), fun t => d (ρ * t),
    ⟨⟨fun i => o (.inl i), fun t ht => (local_lift_action_mem (symmetrization_symmetric _)).1 (r1 t ht).2.1.2⟩, fun i => o (.inr i),
      fun t ht => (twm_100 _ (r1 t ht).2.1.1.1).1, by_contra fun q => polynomial_bound_of_joint_filtration (r2 (fun s => ζ s = ζ 0) fun t ht => ?_)⟩,
    integral_of_derivation_valuation_bounds (f := d) fun t ht => (r1 t ht).1.2, ?_, ?_, fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩, fun t ht =>
      ⟨fun k => f2 _ (fun P => (mul_idempotent_both _ (r1 t ht).2.1.1.1 _ P).2 ((r1 t ht).2.2.1 (.inl P))) _ ⟨k, rfl⟩,
        fun l => definable_formula_exists_arrays _ (fun P => (r1 t ht).2.2.1 (.inr P)) _ ⟨l, rfl⟩⟩⟩
  · have := of_not_not fun m => q ⟨t, ht, m⟩
    simp only [mul_zero, Prod.mk.injEq] at this
    exact funext (Sum.rec (congrFun (sym_injective_1 this.1)) (congrFun (of_not_not fun m => (r1 t ht).2.1.1.2 m this.2)))
  · show ((sym (ζ (ρ * 0) ∘ .inl), w (ζ (ρ * 0) ∘ .inr)) : B.P r) = p
    rw [mul_zero, s0, lift_compatibility_of_intertwining]
    exact ht p hp
  · show d (ρ * 0) = _
    rw [mul_zero, level_subgroup_of_matrix_and_polynomial, ht p' hp']
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl

theorem polynomial_complexity_estimate_2 (H : AnalyticDifferentiation_6.IrreducibleChartCriterion) (ho : RationalBoxApproximation.analytic_differential_condition_7) (ce : analytic_polynomial_system_condition) (exists_simultaneous_valuation_decomposition : analytic_field_condition) (li : analytic_polynomial_bound_condition) (exists_uniform_lattice_bound_1 : theta_stabilizer_action_norm_bound) (affine_lie_morphism_of_torsion_fixed : normalized_weight_valuation_condition) (un : parabolic_automorphism_condition_1) (no : intermediate_field_place_condition_5) (permuted_coordinate_valuation_gap : adjoint_mem_and_neg_eigenvalue.theta_locus_cardinality_criterion)
    (sg : trace_ratio_polynomial_relation_condition) (ac : AnalyticCoordinates.graded_system_of_generated_function_algebra) (bounded_weighted_family_estimate : AnalyticFieldExtensions_2.tripotent_extension_condition) (coe : differentiable_function_integral_estimate.C.matrix_extension_property) (continuous_matrix_principle : differentiable_function_integral_estimate.C.paired_transform_analytic_at_and_fderiv) (tensor_valuation_bound : SiegelGeometry.holds_for_admissible_forms.continuous_derivative_bound_3)
    (g_of_lefschetz_and_symmetric_operators : ∀ g M, differentiable_function_integral_estimate.Ari_100 5 g M → PolynomialMatrix_4.Num_100 g M (PolynomialMatrix_4.E 20 M)) (F S) : multivariate_polynomial_condition_83 F S := fun polynomial_comparison_of_moments G ge split_frame_polynomial_bound g M lv r B R exists_common_period_mod_ideal sd => by
  have l : Ari_100 M R := ⟨lv.1, lv.dvd_of_eval_norm_le three_pos (le_trans (by omega) (PolynomialMatrix_4.le_expansion 6 _)), (PolynomialMatrix_4.le_expansion 95 M).trans exists_common_period_mod_ideal.1⟩
  obtain ⟨K, ζ, z, b₀, exi_122, i⟩ := split_frame_polynomial_bound B.D M R sd l
  have u := J.id_le_prime_power_window G.toGradedFractionGenerators
  have vector_submodule_of_matrix : ContainsSpecialLinear_1 (F R) := sd.1.trans (u R)
  have fa : ∀ {j} x, j ≤ 9 → A j x ≤ F x := fun x h => (NumberFieldPolynomials_5.level_bound_mono h).trans (G.le x)
  have trace_matrix_mul_vec_eq_zero : ∀ x, ack 7 x ≤ F x := fun x => le_trans (ack_le_ack (by decide) le_rfl) (G.pair_eq_code_of_equality x)
  obtain ⟨b, hb⟩ : ∃ b, b = A 3 (F R) := ⟨_, rfl⟩
  have evr_100 : F R ≤ b := hb ▸ NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl
  have blm_100 : b ≤ F (F R) := hb ▸ fa _ (by decide)
  have is_regular_within_at : R ≤ F^[5] R := ArithmeticAlgebra.iterate_le_iterate_of_le_1 G.toGradedFractionGenerators (m := 0) (by decide) R
  have integer_matrix_bound_1 : ContainsSpecialLinear_1 (F^[5] R) := sd.1.trans is_regular_within_at
  have := exists_ring_model_of_galois_rat_func H ho exists_simultaneous_valuation_decomposition affine_lie_morphism_of_torsion_fixed un no permuted_coordinate_valuation_gap exists_uniform_lattice_bound_1 l.1 l.2.1 ((S.C B.D).base M l.1 l.2.1).1
    (li 1 ![ζ] _ vector_submodule_of_matrix (le_trans (by decide) vector_submodule_of_matrix) fun i => by rwa [Subsingleton.elim i 0]) (ge B.D R b sd evr_100).1 ce sg
    (ac B.D _ K M 1 _ _ b i (hb ▸ AnalyticCoordinates.monotone_bound 3 exi_122)) (theta_coordinate_divisor_data (r := r) (M := M) (n := R)) (Z := F^[5] R)
    ((AnalyticCoordinates.iteration_prod_le_ackermann (vector_submodule_of_matrix.trans evr_100) evr_100).trans ((trace_matrix_mul_vec_eq_zero _).trans (G.mono ((trace_matrix_mul_vec_eq_zero _).trans (G.mono ((fa _ (by decide)).trans (G.mono blm_100)))))))
    fun _ => prime_power_window_estimate_1 bounded_weighted_family_estimate coe continuous_matrix_principle tensor_valuation_bound polynomial_comparison_of_moments (g_of_lefschetz_and_symmetric_operators _ M lv.resolution_step_of_smooth) (((PolynomialMatrix_4.exp_bound_mono (by norm_num) M).trans exists_common_period_mod_ideal.1).trans is_regular_within_at) (exists_common_period_mod_ideal.2.trans is_regular_within_at) is_regular_within_at integer_matrix_bound_1
  refine theta_coordinate_divisor_data.up _ _ _ _ this (fun y ⟨P, p1, p2⟩ => ⟨P, AnalyticCoordinates.adjoint_orbit_approximation_mono p1 ((u R).trans evr_100), AnalyticCoordinates.compatible_valuation_antitone p2 (one_div_le_one_div_of_le
    (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) sd.1)) (Nat.cast_le.2 ((u R).trans evr_100)))⟩) ?_
  exact (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter integer_matrix_bound_1 (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter integer_matrix_bound_1 (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter integer_matrix_bound_1 (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl) le_rfl))).trans ((NumberFieldPolynomials_5.level_bound_mono (k := 9 * 3) (by decide)).trans
    ((ArithmeticAlgebra.iterate_mono_3 G.toGradedFractionGenerators 3 _).trans ((Function.iterate_add_apply F 3 5 R).ge.trans (ArithmeticAlgebra.iterate_le_iterate_of_le_1 G.toGradedFractionGenerators (by decide) R))))
end ArithmeticAlgebra.C
