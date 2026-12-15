import P.FieldHeightConstantLeSum_M42450
import P.ExistsExponentialCountingParameters_M22555
import P.ExistsFiniteFiberOffExceptionalSet_M39759
import P.DoubledBotLe_M01698
import P.ReindexSigmaOfAdmissible_M07028
import P.ThetaLevelHypotheses_M28264
import P.PadicComplexValuation_M67588
import P.FiniteOfSeparatingValuations_M72322

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.PolynomialSpecialization_21
open Matrix finite_scale_index ArithmeticMatrix Set MvPolynomial
open ArithmeticMatrix.PeriodDomainRepresentation (SmallRangeSequence lie_subspace_compatible analytic_sequence_of_auxiliary_hypotheses is_subalgebra_orbit_image exists_generators_with_coordinate_ratios BoundedCoefficientFamily)
open is_admissible_matrix.subfield_descent (combine_coordinate_families vanishes_iff_of_homogeneous_elimination closed_of_separating_functions exists_vanishing_ne_zero)
open PolynomialMatrix_4 (is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart E le_expansion)
open differentiable_function_integral_estimate.A (global_bound_of_projective_image local_mean_square_mono transfer_of_algebraic_independent_images)
open SiegelGeometry.F (exists_valuation_comparison_family)
open PolynomialMethods.K (product_coordinate_model_of_automorphic_norm o097893 ScaleDominates)

theorem cut_out_in_weight_mono {n δ δ' : ℕ} {D : ApproximateRootTranslations n} {μ₀ Γ V} (h : CutOutInWeight_1 D μ₀ Γ δ V) (l : δ ≤ δ') : CutOutInWeight_1 D μ₀ Γ δ' V := h.imp fun _ u =>
  ⟨fun _ v => let ⟨k, a, s, f, b, c⟩ := u.1 v
    ⟨k, a.trans l, s, f, fun χ w => ⟨fun i => ⟨((b χ w).1 i).1.trans l, ((b χ w).1 i).2.trans l⟩, (b χ w).2⟩, c⟩, u.2⟩

theorem theta_embedding_estimate (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (fx : PolynomialMatrix_4.ThetaLevelHypotheses) (commuting_span_involution_bound : analytic_on_complex_ball.complex_intermediate_field_bound.filter_topology_condition) (l1 : analytic_regularity_hypothesis_3) (h_loc_9589 : local_conjugate_weight_compatibility) (finite_condition_of_embedding_weight : transformation_condition_1) (map_linear_vector_field : analytic_continuity_condition_3)
    (fa : ∀ S, finite_scale_index.is_admissible_theta_system S → AlgebraicPolynomials.differential_coordinate_value 9 S) (arithmetic_valuation_condition_holds : PolynomialMethods.K.arithmetic_valuation_condition) (li : PolynomialMethods.B.intermediate_field_elimination_condition_1) (cont_diff_at_smul_fderiv_apply : PolynomialMethods.PolynomialGrowth.finite_matrix_condition_2)
    (fst : DirectSumDecomposition.analytic_locus_condition) (sr : DirectSumDecomposition.base_point_free_affine_embedding_principle) (exists_adjoin_range_factorization : DirectSumDecomposition.theta_zero_locus_weight_bound) (dynamical_setting_of_local_bounds : DirectSumDecomposition.DynamicalSetting_1) (sep : DirectSumDecomposition.integer_polynomial_root_and_separation_bounds) : number_field_bound_of_point_direction := by
  rintro F S base_bound_of_witness ⟨-, dg⟩ n D μ₀ p g r B 𝔲 e R M Γ matrix_transform_bound_mono_1 lv mem_theta_addition_law_iff gp δ
  have G := base_bound_of_witness.transfer_invariant_valuation_predicate.toGradedFractionGenerators
  have h_loc_15100 : 65536 ≤ R := matrix_transform_bound_mono_1.2.2.1.1.1
  have ad_cube_apply_eq_ad_apply := AlgebraicPolynomials.prime_power_modulus_comparison lv
  have base_le_threshold : differentiable_function_integral_estimate.Ari_100 7 g M := lv.mono (by norm_num) le_rfl
  have bounded_aeval_int := ((S.C B.D).base M lv.1 ad_cube_apply_eq_ad_apply).1
  have lm := finite_condition_of_embedding_weight g M base_le_threshold r B _ _ _ bounded_aeval_int
  obtain ⟨s0, mp, -⟩ := map_linear_vector_field n D μ₀ p g r B 𝔲 e M _ _ Γ lm gp
  obtain ⟨⟨-, -, ⟨c₁, h_arg_1246, go⟩, -⟩, ⟨𝒯, dyadic_quadratic_valuation_bound⟩, par, -⟩ := lm
  obtain ⟨galois_valuation_estimate, ⟨k, kl, bs⟩, -⟩ := base_bound_of_witness.nm.nm B.D M R matrix_transform_bound_mono_1.2.2.1.1 ⟨lv.1, ad_cube_apply_eq_ad_apply, mem_theta_addition_law_iff⟩
  have r1 := (lt_growth_function G R).le
  have r2 := le_expansion 1 (F R)
  have exists_common_period_mod_ideal : differentiable_function_integral_estimate.rep_top_eq_smul g r M (F R) := ⟨(PolynomialMatrix_4.bound_mono_right 95 mem_theta_addition_law_iff).trans (special_linear_of_iterate G (m := 0) h_loc_15100 le_rfl), matrix_transform_bound_mono_1.2.1.trans r1⟩
  obtain ⟨a₁, al, fs⟩ := fst g M r _ lv exists_common_period_mod_ideal
  have add_le_mul_add_div : E 3 R ≤ E 1 (F R) := (special_linear_of_iterate G (m := 0) h_loc_15100 le_rfl).trans r2
  have arithmetic_analytic_parametrization_base_change : Fintype.card (is_admissible_matrix.is_admissible_complex_matrix g r M) ≤ E 1 (F R) := (differentiable_function_integral_estimate.subfield_descent.dimension_and_monomial_count_le (δ := 0) (h_loc_15100.trans r1) (Nat.le_of_add_right_le exists_common_period_mod_ideal.2)
    (Nat.le_of_add_left_le exists_common_period_mod_ideal.2) (mem_theta_addition_law_iff.trans r1) (Nat.zero_le _) (differentiable_function_integral_estimate.subfield_descent.card_admissible_matrix_le g r M)).1
  have uniform_arithmetic_bounds : PolynomialMethods.ContainsSpecialLinear_1 (δ + R) := le_add_left h_loc_15100
  have n1 : ScaleDominates (product_coordinate_model_of_automorphic_norm G uniform_arithmetic_bounds) (F R) 1 := ⟨G.mono le_add_self⟩
  have power_growth_estimate_of_le_pow : ScaleDominates (product_coordinate_model_of_automorphic_norm G uniform_arithmetic_bounds) (E 1 (F R)) 2 := ⟨special_linear_of_iterate G (m := 1) (h_loc_15100.trans r1) n1.le⟩
  generalize E 1 (F R) = b at r2 al fs add_le_mul_add_div arithmetic_analytic_parametrization_base_change power_growth_estimate_of_le_pow
  have map_polynomial_family_comp : 65536 ≤ b := h_loc_15100.trans (r1.trans r2)
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := sr n D μ₀ p g r B 𝔲 e R matrix_transform_bound_mono_1
  have exists_subst_hom_preserving_constant : DirectSumDecomposition.BasePointFreeForms e b := ⟨t1.trans add_le_mul_add_div, t2.trans add_le_mul_add_div, fun i u v => PolynomialMethods.B.log_height_monomials_le_1 (matrix_submodule_bound_combined i u v) add_le_mul_add_div, fun t u A exists_preimage_of_mem_degree_zero h i =>
    (integral_base_of_positive_level t u A exists_preimage_of_mem_degree_zero h i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 add_le_mul_add_div) exists_preimage_of_mem_degree_zero)⟩
  have sc := valuation_bound_of_derivation_stability (b := b) x commuting_span_involution_bound lv.1 ad_cube_apply_eq_ad_apply (by omega) bs
  have lw : DirectSumDecomposition.Lw e M (B.D.norm_kronecker_eq_mul M) Γ := fun γ u => ⟨gp.1.1 γ u, gp.2.1 γ u⟩
  replace exists_adjoin_range_factorization := exists_adjoin_range_factorization n D μ₀ p g r B 𝔲 e M _ _ _ Γ _ _ _ b _ map_polynomial_family_comp al (by omega) (kl.trans r2) exists_subst_hom_preserving_constant fs sc lw δ
  replace dynamical_setting_of_local_bounds := dynamical_setting_of_local_bounds n D μ₀ p g r B 𝔲 e M _ _ _ Γ _ _ _ b _ map_polynomial_family_comp al (by omega) (kl.trans r2) exists_subst_hom_preserving_constant fs sc lw
    (fun μ u μ' v => (mp.sep μ u μ' v).1) δ
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm G uniform_arithmetic_bounds) δ 0 := ⟨le_self_add⟩
  have polynomial_bound_by_sixth_power : ∀ j ≤ 999, E j (δ + b) ≤ (product_coordinate_model_of_automorphic_norm G uniform_arithmetic_bounds).arithmetic_function_family_of_intertwining 4 := fun j l => special_linear_of_iterate G (m := 3) (le_add_left map_polynomial_family_comp) (o097893 (product_coordinate_model_of_automorphic_norm G uniform_arithmetic_bounds) _ 3) l
  refine ⟨fun V v => ?_, ?_⟩
  swap
  · rintro _ ⟨𝒢, h, rfl⟩
    refine cut_out_in_weight_mono (δ := E 2 (δ + b)) (closed_of_separating_functions (X := ArithmeticMatrix.prime_quotient_substitution_relations D.box_parametrization_bot μ₀) (𝓕 := bounded_degree_functions_1 D.box_parametrization_bot μ₀ Γ _) (fun _ u => u.1) fun μ u m => ?_)
      ((polynomial_bound_by_sixth_power 2 (by norm_num)).trans ((product_coordinate_model_of_automorphic_norm G uniform_arithmetic_bounds).up (j := 99)))
    obtain ⟨P, i, j⟩ := not_forall₂.1 fun v => m ⟨u, mp.mem u, v⟩
    exact (exists_vanishing_ne_zero (X := ArithmeticMatrix.prime_quotient_substitution_relations D.box_parametrization_bot μ₀) (𝓕 := bounded_degree_functions_1 D.box_parametrization_bot μ₀ Γ _) (exists_adjoin_range_factorization P (h P i)) u fun v => j v.2).imp fun f v =>
      ⟨v.1, fun q w => v.2.1 q ⟨w.1, w.2.2 P i⟩, v.2.2⟩
  obtain ⟨⟨h_arg_11399, hM⟩, -⟩ := a.b.finite_index_condition_24 g r M _ _ go
  obtain ⟨𝒟, q, d1, d2⟩ := differentiable_function_integral_estimate.subfield_descent.etale_matrix_lifting a.l.module_condition_1 (a.b.adm_100 g r M _ _ go) hM
  obtain ⟨f⟩ := fa S base_bound_of_witness.pairing_bound_of_geometric_decay g M lv ⟨r, ⊥, 𝒟, B⟩
  obtain ⟨g1, g2⟩ := dg g M base_le_threshold _ f b ⟨⟨⟨exists_common_period_mod_ideal.1.trans r2, exists_common_period_mod_ideal.2.trans r2⟩, ((Fintype.card_fin _).symm.trans (Fintype.card_congr q)).trans_le arithmetic_analytic_parametrization_base_change,
    fun i => (d1 i).trans_le (by omega), bot_le⟩, ArithmeticAlgebra.valuative_approximation_mono matrix_transform_bound_mono_1.2.2.1 (r1.trans r2)⟩
  have hq : ∀ z i, f.map_aeval_eq_zero_of_ker_le.θ z i = exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C B.D).θ M) z (q.prodCongr (Equiv.refl _) i) := fun z i => congrArg (· * _) (d2 z.1 i.1)
  have deg : ∀ Z N, is_subalgebra_orbit_image M ⊥ Z → BoundedCoefficientFamily M Z N → differentiable_function_integral_estimate.theta_family_bound (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C B.D).θ M)) (SiegelGeometry.F.dim (B.X r)
      (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C B.D).θ M))) Z) ((N + 2) ^ F b) Z := fun Z N u v => by
    have := is_admissible_matrix.period_block_projection.theta_family_bound_mono _ hq ((g2 N).2 Z u v)
    rwa [show f.map_aeval_eq_zero_of_ker_le.mollify_support_and_fderiv Z = _ from congrArg (SiegelGeometry.F.dim (B.X r) · Z) (is_admissible_matrix.period_block_projection.weighted_eval_image _ hq univ)] at this
  obtain ⟨ad, -, w⟩ := (h_loc_9589 n D μ₀ p g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (DominatesAckermann.sum_vanishes_iff_on_uniqueness_sets.ge (mem_connectedComponentIn p))
  rw [DominatesAckermann.sum_vanishes_iff_on_uniqueness_sets] at w
  have no := (((l1 g r B).2 _ _).1 ad).1
  have affine_product_remainder_le := matrix_transform_bound_mono_1.2.2.1.2.2.1
  obtain ⟨c, cl, hc⟩ := cont_diff_at_smul_fderiv_apply B.E R h_loc_15100 ⟨affine_product_remainder_le.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (affine_product_remainder_le.2.1.2 i j k))⟩
  obtain ⟨N, exists_symplectic_action_with_shift, N2⟩ := (hc _ _ (root_system_finite_index_span a arithmetic_valuation_condition_holds li matrix_transform_bound_mono_1)).1 _ no.2
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm G uniform_arithmetic_bounds) R 0 := ⟨le_add_self⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm G uniform_arithmetic_bounds) (E 4 R) 1 := ⟨special_linear_of_iterate G (m := 0) h_loc_15100 le_add_self⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm G uniform_arithmetic_bounds) c 4 := ⟨cl.trans ((PolynomialMethods.K.generated_subring_le G (n := 4) (by norm_num) R).trans (G.mono.iterate 4 le_add_self))⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm G uniform_arithmetic_bounds) (F b) 3 := ⟨map_le_succ_iterate G (m := 2) power_growth_estimate_of_le_pow.le⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm G uniform_arithmetic_bounds) (Fintype.card (is_admissible_matrix.is_admissible_complex_matrix g r M)) 2 := ⟨arithmetic_analytic_parametrization_base_change.trans power_growth_estimate_of_le_pow.le⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm G uniform_arithmetic_bounds) ((S.C B.D).r M) 1 := ⟨galois_valuation_estimate.trans n1.le⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm G uniform_arithmetic_bounds) (transfer_of_algebraic_independent_images (Fintype.card (is_admissible_matrix.is_admissible_complex_matrix g r M × Fin ((S.C B.D).r M)))) 8 := ⟨by rw [transfer_of_algebraic_independent_images]; exact o097893 _ _ _⟩
  have sigma_mem_subring : is_subalgebra_orbit_image M ⊥ (PeriodDomainRepresentation.mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses (e.root_system_element ⊤) (e.σ μ₀))) := ⟨_, _, ad, DominatesAckermann.doubled_bot_le _, rfl⟩
  have parameter_relation_term := s0.1 _ sigma_mem_subring
  have bounded_projection_weight := local_mean_square_mono (global_bound_of_projective_image fx dyadic_quadratic_valuation_bound parameter_relation_term (o097893 (product_coordinate_model_of_automorphic_norm G uniform_arithmetic_bounds) _ 9) (differentiable_function_integral_estimate.A.theta_family_bound.mono (deg _ ((product_coordinate_model_of_automorphic_norm G uniform_arithmetic_bounds).arithmetic_function_family_of_intertwining 6) sigma_mem_subring
    ⟨_, _, ad, ⟨root_element_polynomial_bound arithmetic_valuation_condition_holds matrix_transform_bound_mono_1 (o097893 _ _ _), N, exists_symplectic_action_with_shift.trans (o097893 _ _ _), N2⟩, rfl⟩) (o097893 _ _ _))) (o097893 (product_coordinate_model_of_automorphic_norm G uniform_arithmetic_bounds) _ 11)
  have pr : ∀ Y ⊆ analytic_sequence_of_auxiliary_hypotheses (e.root_system_element ⊤) (e.σ μ₀), ∀ z ∈ PeriodDomainRepresentation.mem_of_iterate_smul_relation M Y, ∃ y ∈ Y, SiegelGeometry.HomogeneousEliminationData (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C B.D).θ M) y)
      (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C B.D).θ M) z) ∧ z ∈ PeriodDomainRepresentation.mem_of_iterate_smul_relation M {y} := fun Y s z u => by
    obtain ⟨y, i, -, j⟩ := ArithmeticMatrix.exists_mutual_orbit_representative a (fun _ m => combine_coordinate_families parameter_relation_term.1 (ArithmeticMatrix.mem_orbit_closure_of_mem (s m))) u
    exact ⟨y, i, (par _ (combine_coordinate_families parameter_relation_term.1 (ArithmeticMatrix.mem_orbit_closure_of_mem (s i))) _ (combine_coordinate_families parameter_relation_term.1 (ArithmeticMatrix.orbit_locus_mono s u))).2 j, j⟩
  have fb := exi_113 fx dyadic_quadratic_valuation_bound (s0.1 _ f.spec.top) (o097893 (product_coordinate_model_of_automorphic_norm G uniform_arithmetic_bounds) _ 9) (differentiable_function_integral_estimate.A.theta_family_bound.mono (deg _ _ f.spec.top g1) (o097893 _ _ _)) bounded_projection_weight (o097893 _ _ _) (o097893 _ _ _)
    (fun _ => ArithmeticMatrix.mem_orbit_closure_of_mem) fun z u => (pr _ subset_rfl z u).imp fun _ v => ⟨v.1, v.2.1⟩
  have exists_orbit_parameters : V ⊆ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀ := combine_coordinate_families (DominatesAckermann.cut_out_in_weight_implies_filtered_bound (D := D.box_parametrization_bot) v)
  have sV : e.σ '' V ⊆ analytic_sequence_of_auxiliary_hypotheses (e.root_system_element ⊤) (e.σ μ₀) := (image_mono exists_orbit_parameters).trans w.ge
  refine normalized_lie_matrix_bound ((ArithmeticMatrix.orbit_locus_mono sV).trans (combine_coordinate_families parameter_relation_term.1)) fun z u m => ?_
  by_cases o : z ∈ PeriodDomainRepresentation.mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses (e.root_system_element ⊤) (e.σ μ₀))
  · obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := pr _ subset_rfl z o
    obtain ⟨μ, i, rfl⟩ := w.le mixed_anticommutator_eq_scaled_delta
    obtain ⟨φ, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_vanishing_ne_zero (X := ArithmeticMatrix.prime_quotient_substitution_relations D.box_parametrization_bot μ₀) (𝓕 := bounded_degree_functions_1 D.box_parametrization_bot μ₀ Γ δ) v i fun j =>
      m (ArithmeticMatrix.orbit_locus_mono (singleton_subset_iff.2 (mem_image_of_mem _ j)) h_le_4472)
    obtain ⟨j, t, eventually_eq_of_equal_invariants, symmetric_lift_of_box, ana_103, hb, t0, tendsto_padic_of_pow_dvd_sub⟩ := dynamical_setting_of_local_bounds φ f1 μ i map_ring_bifiltration_exp_mul_exp
    rw [← w] at ana_103 hb
    obtain ⟨P, ⟨⟨d, dl, hd⟩, p1⟩, p2, projection_eq_of_bracket_eq_zero⟩ := sep g r M B _ _ _ _ _ _ _ _ _ j t lv.1 ad_cube_apply_eq_ad_apply go bounded_aeval_int dyadic_quadratic_valuation_bound no parameter_relation_term fb eventually_eq_of_equal_invariants ana_103 hb _ mixed_anticommutator_eq_scaled_delta t0
    have : ScaleDominates (product_coordinate_model_of_automorphic_norm G uniform_arithmetic_bounds) j 4 := ⟨symmetric_lift_of_box.trans (polynomial_bound_by_sixth_power 1 (by norm_num))⟩
    refine ⟨P, ⟨⟨d, dl.trans (o097893 (product_coordinate_model_of_automorphic_norm G uniform_arithmetic_bounds) _ 99), hd⟩, p1⟩, mt (vanishes_iff_of_homogeneous_elimination ⟨d, P, hd, p1, rfl⟩ y2).1 p2, fun z' u' => ?_⟩
    obtain ⟨_, ⟨μ', i', rfl⟩, distinguished_value_2, -⟩ := pr _ sV z' u'
    exact (vanishes_iff_of_homogeneous_elimination ⟨d, P, hd, p1, rfl⟩ distinguished_value_2).2 (projection_eq_of_bracket_eq_zero _ (sV (mem_image_of_mem _ i')) (tendsto_padic_of_pow_dvd_sub μ' (exists_orbit_parameters i') (f2 μ' i')))
  · obtain ⟨𝒢, h, h'⟩ := local_mean_square_mono bounded_projection_weight ((product_coordinate_model_of_automorphic_norm G uniform_arithmetic_bounds).up (j := 99))
    obtain ⟨P, i, j⟩ := not_forall₂.1 fun v => o (h'.ge ⟨u, v⟩)
    exact ⟨P, h P i, j, fun z' u' => (h'.le (ArithmeticMatrix.orbit_locus_mono sV u')).2 P i⟩
end ArithmeticAlgebra.PolynomialSpecialization_21
