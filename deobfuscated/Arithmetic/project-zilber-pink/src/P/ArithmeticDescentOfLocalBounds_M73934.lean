import P.PolynomialSpecializationOfIntegralHypo_M90817
import P.HomogeneousVanishingBound_M99906

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PolynomialMethods.Z
open finite_scale_index finite_scale_index.Z finite_scale_index.H finite_scale_index.Z.Ari_100 MvPolynomial
open SiegelGeometry.F (Alg_100 polynomial_relation_ideal exists_intermediate_field_with_indep_generators)
open is_admissible_matrix.galois_equivariant_correspondence_growth (complex_vector_height field_height_constant)
open Module (finrank)
theorem iterated_product_le {F : ℕ → ℕ} (g : GradedFractionGenerators F) (R : ℕ) : derivation_finset_prod (mem_succ_of_bounded_iteration F) (F R) ≤ derivation_finset_prod (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration F)) R := by
  have g1 := N.graded_generators_iterate g
  have a : F R ≤ mem_succ_of_bounded_iteration F R := map_mul_eq_trace_mul g (j := 1) (by omega) R
  have b : mem_succ_of_bounded_iteration F (F R) < mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration F) R := ((lt_ack_right 6 _).trans_le ((Function.iterate_one (ack 6) ▸ graded_bound_le_iterate g1 (j := 1) (by omega) _ :
    ack 6 (mem_succ_of_bounded_iteration F (F R)) ≤ _).trans (g1.mono (g1.mono a)))).trans_le (map_mul_eq_trace_mul g1 (j := 3) (by omega) R)
  exact ((g1.mono.iterate _ a).trans (map_mul_eq_trace_mul g1 (j := mem_succ_of_bounded_iteration F (F R) + 1) (b.trans_le (Nat.le_mul_of_pos_left _ (by omega))) R)).trans_eq
    (congrFun (Function.iterate_mul (mem_succ_of_bounded_iteration F) 99 _) R)
attribute [local irreducible] A
theorem arithmetic_descent_of_local_bounds (norm_kronecker_eq_mul : multivariate_polynomial_condition_14) (h0 : is_admissible_matrix.galois_equivariant_correspondence_growth.integral_differential_tensor_lattice) (wt : is_admissible_matrix.galois_equivariant_correspondence_growth.FiniteVariableFamily) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (r2 : prime_dvd_discr_of_nontrivial_action) (ga : number_field_prime_condition_16) (exi_145 : ArithmeticAlgebra.field_height_constant_le_sum) (exists_generators_and_derivations : exists_compatible_level_operators) (absolute_value_condition_of_chordal : absolute_value_condition_2)
    (frobenius_semilinear_generation : boolean_condition) (prime_power_move_estimate : polynomial_support_condition_2) (exists_uniform_lattice_bound_1 : theta_stabilizer_action_norm_bound) (analytic_invariant_function_property : projection_valuation_condition) (plus : uniform_weight_pairing_certificate) (valuation_condition_of_domain_vector : residue_specialization_mem_principle) (frobenius_period_isogeny : level_membership_of_coordinate_closeness) {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {c F R} (g : GradedFractionGenerators F)
    (reduction_lifts_iff_dvd_sub : PolynomialMatrixComplexityBounds C c F R) {y} {k : Equ_100} [NumberField k] {ξ} {r : ℝ} (base_bound_of_witness : ArithmeticMatrix.equivariant_coordinate_condition_1 C y k ξ) (hr : is_admissible_matrix.galois_equivariant_correspondence_growth.DifferentialHeightData k (CoprimeTripleSequence C y) r) :
    is_admissible_matrix.galois_equivariant_correspondence_growth.ht ξ ≤ derivation_finset_prod (mem_succ_of_bounded_iteration F) R * (field_height_constant k + r + (finrank ℚ k : ℝ) ^ 2) := by
  classical
  obtain ⟨hi, hξ⟩ := base_bound_of_witness
  obtain ⟨h_loc_15100, sz, -⟩ := reduction_lifts_iff_dvd_sub.sz
  obtain ⟨c₁, n₁⟩ := Function.ne_iff.1 ((def_100 C).model.ne y hi.1)
  obtain ⟨i, hi', s, I, η, pre, summand_witt_lift, ind⟩ := exists_generators_and_derivations _ (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ y) F^[60] (F^[9] R) (scale_estimate_of_bounds h_loc_15100 (map_mul_eq_trace_mul g (Nat.zero_le 9) R))
    (fun j => IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨_, hi.2.2.2 j c₁⟩ : k)))
    fun n => (graded_bound_le_iterate g (by omega) n).trans (map_mul_eq_trace_mul (j := 1) g (by omega) n)
  have nat_matrix_to_real : Fintype.card (Fin (C.r 3)) ≤ R := (Fintype.card_fin _).trans_le (le_add_self.trans sz)
  have fin := bivariate_specialization_bound g (hi'.trans (Nat.pow_le_pow_right two_pos nat_matrix_to_real))
  have h_le_1976 : F^[9] R ≤ (F^[60])^[i] (F^[9] R) := Function.id_le_iterate_of_id_le (map_mul_eq_trace_mul g (Nat.zero_le 60)) i _
  rw [Function.iterate_succ_apply'] at ind
  generalize (F^[60])^[i] (F^[9] R) = Y at pre ind fin h_le_1976
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, ∀ j, F^[j] Y = G j := ⟨_, fun _ => rfl⟩
  have up : ∀ {i j}, i ≤ j → G i ≤ G j := fun h => by rw [← hG, ← hG]; exact map_mul_eq_trace_mul g h Y
  have st : ∀ t {k} j {l}, k ≤ 9 * t → t + j ≤ l → A k (G j) ≤ G l := fun t k j l h h' =>
    le_trans (by rw [← hG, ← hG]; exact graded_fraction_bound_1 g t j Y h) (up h')
  have pol_105 : Y = G 0 := hG 0
  have h_loc_2295 : F^[9] (G 4) = G 13 := by rw [← hG, ← hG]; exact (Function.iterate_add_apply F 9 4 Y).symm
  rw [hG] at ind fin
  rw [pol_105] at pre h_le_1976
  have analytic_relation_polynomials : ∀ j, R ≤ G j := fun j => (map_mul_eq_trace_mul g (Nat.zero_le 9) R).trans (h_le_1976.trans (up j.zero_le))
  have bG := fun j => scale_estimate_of_bounds h_loc_15100 (analytic_relation_polynomials j)
  have cr := fun j => nat_matrix_to_real.trans (analytic_relation_polynomials j)
  obtain ⟨_, _, _, l1, -⟩ := reduction_lifts_iff_dvd_sub.fin 1 one_pos
  have bounded_polynomial_projection := expression_bound_mono (valuation_condition_of_domain_vector D C _ _ _ _ (bG 0) (l1.mono ((g.mono ((supported_monomial_degree_bound le_rfl (Nat.zero_le R) le_rfl).1.trans (graded_bound_le_iterate g (by omega) R))).trans
    ((map_mul_eq_trace_mul (j := 2) g (by omega) R).trans h_le_1976))) c₁).1 (st 1 0 (by omega) le_rfl)
  replace pre := pre.mono (st 1 0 (by omega) le_rfl)
  obtain ⟨p₀, hp₀, n₀, rfl⟩ := bounded_polynomial_projection _ _ _ _ (prime_power_move_estimate s _ η I _ (bG 1) (cr 1) pre _ summand_witt_lift (indep_of_le_1 ind (st 1 1 le_rfl (by omega)))) ⟨y, hi.1, n₁, rfl⟩
  obtain ⟨T, hT, t0⟩ := (def_100 C).model.exists_bounded_eliminant_of_invariant_family p₀ hp₀
  have eq_zero_of_forall_lie_eq_zero := T.card_le_univ.trans nat_matrix_to_real
  obtain ⟨τ, h_le_5033, h_le_3396⟩ := exists_uniform_lattice_bound_1 s _ _ _ _ (bG 2) (Fintype.card_sum.trans_le ((supported_monomial_degree_bound (cr 0) (Nat.zero_le _) le_rfl).1.trans (st 1 0 (by omega) (by omega))))
    ((pre.exi_104 absolute_value_condition_of_chordal (bG 1) (cr 1) (P := fun _ : Unit => ∏ j ∈ T, X j) fun _ => ⟨zero_free_polydisc_mono (polydisc_prod_vars (bG 0) (cr 0) id (eq_zero_of_forall_lie_eq_zero.trans (analytic_relation_polynomials 0)))
      (st 1 0 (by omega) le_rfl), by simpa only [map_prod, eval_X] using prod_frame_representatives_ne_zero t0 n₀⟩).mono (st 1 1 (by omega) le_rfl))
  obtain ⟨p', hp', n', e'⟩ := (K.box_parametrization_principle.uniform_points_of_dehomogenization_2 _ _ _ (bG 1) (cr 1) bounded_polynomial_projection).2.2 τ (fun z a => h_le_5033 z (algebraic_of_dependent_1 a)) _ ⟨p₀, hp₀, n₀, rfl⟩
  have h_mem_1785 : ∏ j ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p' j = τ (∏ j ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p₀ j) := by rw [e', map_prod]; rfl
  have low := frame_product_and_inverse_norm_bound hT n' (h_mem_1785.trans_ne ((map_ne_zero τ).2 (prod_frame_representatives_ne_zero t0 n₀))) (B := A 1 (G 2)) (fun j => by rw [e']; exact h_le_3396 (.inl j)) (by
    rw [h_mem_1785, ← map_inv₀]; simpa only [Sum.elim_inr, map_prod (eval _), eval_X] using h_le_3396 (.inr ()))
  obtain ⟨γ, hγ, cont_diff_at_smul_fderiv_apply⟩ := (reduction_lifts_iff_dvd_sub.con p' hp').2
  have pr := elimination_data_of_arithmetic_action (def_100 C) hγ hp'
  have e1 : polynomial_relation_ideal Alg_100 (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (arithmeticAction_1 γ p')) = polynomial_relation_ideal Alg_100 (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p₀) := by
    rw [show exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (arithmeticAction_1 γ p') = exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p' from funext (ratio_eq_of_homogeneous_elimination_1 pr c₁), e', relation_ideal_comp_automorphism τ h_le_5033]
  have x1 : A 1 (G 2) ^ (T.card + 1) * R ≤ G 3 := ((supported_monomial_degree_bound (exists_uniform_valuation_bound_of_is_algebraic (b := A 1 (G 2)) le_self_add (Nat.add_le_add ((eq_zero_of_forall_lie_eq_zero.trans (analytic_relation_polynomials 2)).trans (le_expanded_bound_of_level_le 1 _))
    (by omega))) ((analytic_relation_polynomials 2).trans ((le_expanded_bound_of_level_le 1 _).trans (le_expanded_bound_of_level_le 1 _))) le_rfl).2.1.trans_eq (by rw [scale_add, scale_add])).trans (st 1 2 (by omega) le_rfl)
  obtain ⟨p, hp, p1, e2, M, a, 𝒜, c₀, BranchedFiberData, p0, h_arg_12622⟩ := plus D C c F R g reduction_lifts_iff_dvd_sub _ (rescaled_vector_mem hγ hp') c₁ s (G 3) I ((right_coordinate_ne_zero pr c₁).2 n') (by
    refine le_trans ?_ (Nat.cast_le.2 x1)
    push_cast
    exact (le_mul_of_one_le_left (norm_nonneg _) low).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left cont_diff_at_smul_fderiv_apply (by positivity))))
    (pre.reindex_bounded_family e1).is_transcendence_basis_sum_elim
  replace BranchedFiberData := BranchedFiberData.mono h_le_1976
  replace pre := pre.reindex_bounded_family (e2.trans e1)
  obtain ⟨L, exists_preimage_of_mem_degree_zero⟩ := BranchedFiberData.lv
  have h_loc_1502 := fun x => finite_scale_index.Z.PadicComplexValuation.right_frame_restriction (c₀ := c₀) exists_preimage_of_mem_degree_zero c₁ x
  have even_height_reindex : (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p ∘ I := congrArg (· ∘ I) (h_loc_1502 p)
  have pm : FermionicVacuumRelations (G 2) (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
    rw [FermionicVacuumRelations, even_height_reindex]
    exact ⟨pre.1, fun j => (absolute_value_condition_of_chordal s _ _ I _ (bG 1) (cr 1) pre _ (projector_data_mono ((valuation_condition_of_domain_vector D C _ _ _ _ (bG 0) BranchedFiberData c₁).2 p hp p1 c₀ j)
      (st 1 0 (by omega) le_rfl))).mono (st 1 1 (by omega) le_rfl)⟩
  have z := BranchedFiberData.sz.1
  have scaled_observable_family : Fintype.card (Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3)) ≤ G 1 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (supported_monomial_degree_bound (by omega) (by omega) (by omega)).2.2.trans (st 1 0 (by omega) le_rfl)
  obtain ⟨T', hT', t1⟩ := (finite_scale_index.Z.PadicComplexValuation.optional_basis_element L C).model.exists_bounded_eliminant_of_invariant_family p hp
  obtain ⟨y', mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := pm.ext absolute_value_condition_of_chordal (bG 2) (scaled_observable_family.trans (up (by omega))) (P := fun _ : Unit => ∏ j ∈ T', X (.inl j)) (fun _ =>
    ⟨zero_free_polydisc_mono (polydisc_prod_vars (bG 1) scaled_observable_family _ ((card_finset_fin_le T').trans (le_trans (by omega) (up (Nat.zero_le 1))))) (st 1 1 (by omega) le_rfl), by
      rw [map_prod]; simp only [eval_X]; exact prod_frame_representatives_ne_zero t1 p0⟩) frobenius_semilinear_generation (K.P.exists_rescaled_parameter_bounds (bG 2) (k := 1)) (fun j => .inr (0, c₁, j)) (I' := I) rfl
    (x := exists_intermediate_field_with_indep_generators (C.θ 3) c₁ y) (by rw [h_loc_1502, upper_half_plane_quadruple, e2.trans e1]; exact summand_witt_lift) (indep_of_le_1 ind (st 1 2 (by omega) (by omega)))
  obtain ⟨x, hx, x0, rfl⟩ := (norm_kronecker_eq_mul D C M _ 𝒜 c₀ L p hp p0).1 y' mixed_anticommutator_eq_scaled_delta ⟨T', hT', by simpa only [map_prod, eval_X] using h_le_4472 ()⟩
  have distinguished_value_2 := (h_loc_1502 x).symm.trans y2
  obtain ⟨k', _, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := ArithmeticMatrix.R.induced_specialization.graded_analytic_matrix_bound wt f1 r2 ga K.box_parametrization_principle.exists_bounded_conjugate_fields frobenius_period_isogeny exi_145 (bG 20) (BranchedFiberData.mono (up (by omega))) hi hr hx (homogeneous_elimination_of_weighted_matrix n₁ (fun u => one_ne_zero
    ((div_self n₁).symm.trans ((congrFun distinguished_value_2 c₁).symm.trans (by rw [exists_intermediate_field_with_indep_generators, u, div_zero])))) (congrFun distinguished_value_2))
  obtain ⟨h, Ξ, m, l, e, B, b, h_arg_12622⟩ := h_arg_12622
  have key := analytic_invariant_function_property s _ _ _ _ (bG 13) (scaled_observable_family.trans (up (by omega))) (pm.mono (up (by omega)))
    _ (fun j => .inr (0, c₁, j)) k' (fun j => ⟨_, shifted_commutator_sandwich_eq_zero c₀ j⟩) (cr 13) (fun b => ⟨I b, rfl⟩) ⟨c₁, (congrFun (h_loc_1502 p) c₁).trans (div_self p1)⟩
    ⟨h, Ξ, m, l, e, B, b.trans ((g.mono.iterate 9 ((le_self_add.trans (supported_monomial_degree_bound (analytic_relation_polynomials 3) le_rfl le_rfl).1).trans
      (st 1 3 (by omega) le_rfl))).trans_eq h_loc_2295), h_arg_12622⟩ mixed_anticommutator_eq_scaled_delta (scalar_extension_independent.2 (by
        rw [← y2] at ind; exact indep_of_le_1 ind (st 8 13 (by omega) (by omega)))) fun z a => mul_106 z (is_dependent_over_set_mono a (st 7 13 (by omega) le_rfl))
  have n1 : Fintype.card (Fin (C.r 3)) ^ 2 * (A 70 (G 13) * A 32 (G 20)) ≤ derivation_finset_prod (mem_succ_of_bounded_iteration F) R := ((NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 1) (bG 24)
    (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic (j := 0) (bG 24) (NumberFieldPolynomials_5.polynomial_sum_range_bound (cr 24)) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations (bG 24) (by decide))) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 0) (bG 24)
      (NumberFieldPolynomials_5.polynomial_sum_range_bound (st 8 13 (by omega) (by omega))) (NumberFieldPolynomials_5.polynomial_sum_range_bound (st 4 20 (by omega) le_rfl)))).trans (st 1 24 (by omega) le_rfl)).trans fin
  refine (((h0.1 _ (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ y)).2.2.2 k ξ (fun z => div_ne_zero n₁ n₁ (congrFun z c₁))
    fun i => (hξ i).trans (div_div_div_cancel_right₀ n₁ _ _).symm).2.trans (mul_le_mul_of_nonneg_left (((congrArg complex_vector_height y2).ge.trans key).trans
      (mul_le_mul_of_nonneg_left ad_mul_vec_eq_inclusion_mul_ad_mul_projection (Nat.cast_nonneg _))) (sq_nonneg _))).trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 n1) (add_nonneg (add_nonneg (finite_scale_index.Z.PolynomialExpressionBound.field_height_constant_nonneg_2 k) (ArithmeticMatrix.R.induced_specialization.differential_height_nonneg hr)) (sq_nonneg _))))
  push_cast
  ring
theorem exists_bounded_polynomial_lift_2 (wt : is_admissible_matrix.galois_equivariant_correspondence_growth.FiniteVariableFamily) (o : box_parametrization_principle.ReductionAndAtlasHypotheses) : ArithmeticAlgebra.theta_valuation_of_finite_variable_family := fun exi_145 F S g _ reduction_lifts_iff_dvd_sub D R sd y k _ ξ t p w => by
  obtain ⟨c, h⟩ := reduction_lifts_iff_dvd_sub D R sd
  have eval_eq_zero_of_mapped_theta_vanishing := K.is_lie_invariant.eval_eq_zero_of_mapped_theta_vanishing K.box_parametrization_principle.norm_pairing_le_of_orthogonal K.box_parametrization_principle.exists_bounded_conjugate_fields K.box_parametrization_principle.weighted_vanishing_transfer K.box_parametrization_principle.number_field_valuation_condition_holds_6 K.box_parametrization_principle.polynomial_methods_valuation_extension_principle
  have norm_kronecker_eq_mul := Ari_100.norm_kronecker_eq_mul o.cn o.matrix_reduction_of_auxiliary_bounds o.a2 finite_scale_index.Z.A.tensor_map_valuation_extension_condition_holds (Ari_100.exists_independent_descent o.hk o.pc)
  have sp := ValuedSubfields_1.frobenius_semilinear_generation o.p1 o.p2
  have eq := PolynomialIndependence_4.absolute_value_condition_of_chordal o.p1 o.p2 o.projection_eq_of_bracket_eq_zero
  have integer_constraint_entry := AnalyticPolynomialBounds.ideal_condition_of_chordal_distance eval_eq_zero_of_mapped_theta_vanishing o.f1 o.a2 o.p1 o.projection_eq_of_bracket_eq_zero
  exact (arithmetic_descent_of_local_bounds norm_kronecker_eq_mul o.h0 wt o.g1 finite_scale_index.Z.A.prime_dvd_discr_of_nontrivial_inertia (Ari_100.exists_independent_descent o.hk o.pc) exi_145 (ValuedSubfields_1.matrix_condition_of_theta_tower o.weighted_projectors_mul_inverse) eq sp (PolynomialIndependence_4.prime_power_move_estimate o.p1 o.p2 o.projection_eq_of_bracket_eq_zero sp) (AnalyticPolynomialBounds.exists_uniform_lattice_bound_1 o.a2 o.p1 o.p2)
    (MatrixPolynomialBounds.field_matrix_of_chordal_bounds o.h0 o.f1 o.p1 o.projection_eq_of_bracket_eq_zero o.finite_type_of_open_fiber_point ArithmeticCoordinates_1.height_comparison_of_auxiliary_hypotheses eq sp (IntegralPolynomials_1.field_condition_of_integral_corrections o.weighted_projectors_mul_inverse o.a2 o.f1 o.p1)
      (PolynomialEvaluation_5.polynomial_bound_of_absolute_estimates o.f1 (PolynomialMatrixSpaces.absolute_value_of_valuation_closure integer_constraint_entry eval_eq_zero_of_mapped_theta_vanishing K.box_parametrization_principle.norm_pairing_le_of_orthogonal K.box_parametrization_principle.number_field_valuation_condition_holds_6) integer_constraint_entry) AnalyticPolynomialBounds.valuation_lifting_of_independent_triple (AnalyticPolynomialBounds.smooth_exterior_expression o.p1 o.projection_eq_of_bracket_eq_zero))
    (PadicComplexValuation.plane_curve_parametrization_sum o.dyadic_quadratic_valuation_bound o.cn (Moc_103.analytic_step_of_ultraproduct (finite_scale_index.Z.box_parametrization_principle.finite_exponential_bound_1 o.cn o.matrix_reduction_of_auxiliary_bounds o.matrix_lattice_of_coprime_level) o.cn) (Ari_100.uniform_points_of_dehomogenization_2 o.dyadic_quadratic_valuation_bound o.ci) (AnalyticContinuity_7.analytic_finite_bound_of_metric o.t1 L.hypersurface_analytic_matrix_condition L.zilber_pink_height_bound_holds_2 o.invariant_forms_comparison o.metric_condition_of_weighted_projectors o.affine_relation_system_and)
      norm_kronecker_eq_mul ContinuousMapData.pow ContinuousMapData.analytic_polynomial_principle_1 ContinuousMapData.analytic_finite_family_principle (LocalAnalyticFunctions.finite_analytic_of_smooth o.cn) AnalyticMatrixFunctions.analytic_coordinate_principle) IntegralPolynomialRelations_1.valuation_condition_of_domain_vector (IntegralPolynomialRelations_1.frobenius_period_isogeny (Ari_100.homogeneous_relation_of_graded_vanishing o.cn o.matrix_reduction_of_auxiliary_bounds finite_scale_index.Z.A.den finite_scale_index.Z.A.quadratic_forms_eq_sum_embeddings))
    g.toGradedFractionGenerators h p w).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (iterated_product_le g.toGradedFractionGenerators R))
      (add_nonneg (add_nonneg (finite_scale_index.Z.PolynomialExpressionBound.field_height_constant_nonneg_2 k) (ArithmeticMatrix.R.induced_specialization.differential_height_nonneg w)) (sq_nonneg _)))
end PolynomialMethods.Z
