import P.UniformBoundOfProjectiveGenerators_M79426
import P.FiniteConjugatesOfIntegralTuple_M37943
import P.ExistsUniformValuationBoundOfIsAlgebra_M74127

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.E
open Matrix Complex MvPolynomial finite_scale_index.IsHypersurfacePresentation Filter Topology
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial finite_place_sum ClosedProjectiveEmbedding ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1)
open SiegelGeometry.weighted_degree_sequence_condition (Pol_100 complexify_polynomial_1 difference_eq_sum_self_pairings bounded_weighted_family_estimate rename_option_variables complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition IsFractionFieldImage exists_residue_specialization exi_101 reindex_fin_succ_apply)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates GermExpressionBound invariant_forms_submodule)
open SiegelGeometry.weighted_degree_sequence_condition.R (exists_common_power_bound_of_le_pow finite_conjugates_of_integral_tuple eval_eq_zero_of_specialization)

theorem exists_uniform_integral_span_bound (p1 : SiegelGeometry.scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) (h3 : SiegelGeometry.scalar_extension_condition_1.binary_cubic_covariant) (f2 : MatrixSubmoduleGeometry.joint_observable_filtration) (scaled_det_eq_of_mem_span : signed_level_action_growth_bounds) : radius_degree_condition := by
  rintro D C ζ dou_100 m n ⟨ce, pairing_bound_of_geometric_decay⟩
  obtain ⟨c, hC⟩ := scaled_det_eq_of_mem_span D C
  obtain ⟨e, he⟩ := exists_common_power_bound_of_le_pow m ce (|c| * (C.r 3 + 1))
  refine ⟨e, fun L _ _ _ I T ξ S X Z ev N Y J g R 𝒮 Γ MonomialPhaseOperator hX hY IterateGrowthBounds W hW p hp ⟨q, a, q0, bracket_quadratic_form_le, ha⟩ => ?_⟩
  obtain ⟨⟨hz, hr⟩, φ, f1, h_le_1653⟩ := IterateGrowthBounds.homogeneous_system_of_integral_extension p hp
  obtain ⟨hτ, h0, hr⟩ := hr false
  beta_reduce at hτ h0 hr
  generalize R.pt false p.2.1 = x at *
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, reindex_fin_succ_apply]
  have wed_100 : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [SiegelGeometry.scalar_extension_condition_1.residue_congr_mul φ (natCast_mem _ N) (IterateGrowthBounds.bas.2 i), SiegelGeometry.scalar_extension_condition_1.val_nat_cast, h_le_1653]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, le_one_sub_inv_mul⟩ := h3 _ L T MonomialPhaseOperator.basis _ (MonomialPhaseOperator.hs i).1
      have iterate_two_pow_le_ack := eval_eq_zero_of_specialization φ (MonomialPhaseOperator.hs i).matrix_relation_of_mem (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, wed_100] at iterate_two_pow_le_ack
      have := SiegelGeometry.number_field_prime_condition_16.specialized_polynomial_root_bound a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (le_one_sub_inv_mul _ _ (one_le_pow₀ one_le_two) (MonomialPhaseOperator.hs i) k)).1) _ iterate_two_pow_le_ack
      exact ⟨this.1, this.2.trans (a2 ▸ finite_conjugates_of_integral_tuple MonomialPhaseOperator i)⟩
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := SiegelGeometry.number_field_prime_condition_16.eventually_bounded_projective_degree _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast MonomialPhaseOperator.pos.ne')
  have scaled_product_le_scaled_sq : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have combine_arithmetic_bounds : C.GeneratedFunctionAlgebra k x := ⟨hτ, shifted_commutator_sandwich_eq_zero, IntermediateField.adjoin_simple_le_iff.2 (hz ▸ scaled_product_le_scaled_sq _) dou_100.2, fun c c₁ => by
    have := div_mem (scaled_product_le_scaled_sq (I.u false c)) (scaled_product_le_scaled_sq (I.u false c₁))
    rwa [hr c, hr c₁, exists_intermediate_field_with_indep_generators, exists_intermediate_field_with_indep_generators, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : C.arithmetic_point_condition k x (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / C.θ 3 x I.c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← exists_intermediate_field_with_indep_generators, ← hr c, mul_assoc]
    refine ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have sum_mul_map_sub_sum : ∀ x ∈ divisor_section_space_1 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [SiegelGeometry.scalar_extension_condition_1.val_of_cross_mul _ hx, SiegelGeometry.scalar_extension_condition_1.val_of_cross_mul _ hx]; rfl
    have evr_100 := (MonomialPhaseOperator.hs (I.u false c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [sum_mul_map_sub_sum _ (SiegelGeometry.scalar_extension_condition_1.coordinate_mem_generated T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [sum_mul_map_sub_sum _ (MonomialPhaseOperator.hs _).matrix_relation_of_mem, wed_100] at evr_100
    have blm_100 : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (evr_100.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := he X Y _ W hX hY hW (by simpa using mul_106)
  refine ⟨(pairing_bound_of_geometric_decay _ k _ combine_arithmetic_bounds ho).imp fun _ => And.imp_right (·.trans n1), ?_⟩
  obtain ⟨eta_pos, s, s0, hs⟩ := ho
  generalize X + 2 * (X * W) = η at *
  obtain ⟨T₀, t1, t2⟩ := (polynomial_sum_range_bound C).model.exists_bounded_eliminant_of_invariant_family x hτ
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  refine (hC x hτ (C.r 3 * ((Module.finrank ℚ k + 1) * η)) (by positivity) (le_trans ?_ ((Finset.prod_le_prod₀
    (f := fun _ => Real.exp (-((Module.finrank ℚ k + 1) * η))) (fun _ _ => by positivity) fun i b => ?_).trans
      (normalized_product_le_theta_height t1 x s0)))).imp fun γ => And.imp_right fun b => b.trans (le_trans ?_ (power_growth_estimate_of_le_pow.trans
        (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])))
  · rw [Finset.prod_const, ← Real.exp_nat_mul, mul_neg]
    gcongr
    exact card_finset_fin_le T₀
  · rw [add_one_mul, neg_add', Real.exp_sub]
    exact div_le_div₀ (norm_nonneg _) (f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 i b)) eta_pos (hs i).2.1
      (hs i).2.2) (norm_pos_iff.2 (smul_ne_zero s0 ((polynomial_sum_range_bound C).model.ne x hτ)))
      ((pi_norm_le_iff_of_nonneg (Real.exp_pos η).le).2 fun i => (hs i).2.2 (.refl ℂ))
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self c) (by linarith [(C.r 3).cast_nonneg (α := ℝ)]) (by positivity) (abs_nonneg c)

end finite_scale_index.H.E
