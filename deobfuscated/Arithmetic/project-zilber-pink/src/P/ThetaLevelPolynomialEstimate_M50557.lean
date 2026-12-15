import P.IsTranscendenceBasisSumElim_M36006
import P.ExistsBoundedIntegralRealization_M58855
import P.PolarizedPeriodOfClosedEmbedding_M93264
import P.ValueDirectSumGeLogCard_M52174

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.period_block_projection
open SiegelGeometry Matrix MvPolynomial differentiable_function_integral_estimate
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart Le con_101 valuation_comparison_of_relations le_expansion exp_bound_mono exp_iterate_add)
open SiegelGeometry.scalar_extension_condition_1 (ClosedProjectiveEmbedding)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

attribute [local irreducible] is_admissible_matrix.co PolynomialMatrix_4.E
theorem theta_level_polynomial_estimate (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (k : AdmissibleMatrixHypotheses) (b : ComplexMatrixHypotheses) (g_of_lefschetz_and_symmetric_operators : polynomial_pair_relation) (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) (fx : PolynomialMatrix_4.ThetaLevelHypotheses) (bl' : local_basis_condition) (up : SubobjectUltraproduct) (al : polynomial_sum_rank_comparison)
    (low : polynomial_identity_condition_5) : arithmetic_family_specialization_condition := by
  intro g r j M M' e R ω V L exists_bounded_analytic_order L' h_le_3440 exists_monic_division_degree_bound h_loc_15100 hj a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack eq a7 sV double_variable_polynomial finite_of_separating_valuations
  classical
  have hM := L'.good.field_tower_polynomial_criterion.1
  obtain ⟨⟨𝒯, local_congruence_of_intertwining⟩, -⟩ := b.finite_index_condition_24 g r M _ _ L.good
  obtain ⟨⟨h_arg_13030, h_arg_6359⟩, -⟩ := b.finite_index_condition_24 (g * j) (r * j) M' _ _ (h_le_3440 j le_rfl).good
  have combine_algebra_blocks := b.adm_100 g r M' _ _ L'.good
  obtain ⟨π, hπ⟩ := (bl' g r j M').1
  obtain ⟨ι, hι⟩ := (bl' g r j M).2 M' hM exists_monic_division_degree_bound
  obtain ⟨valuation_nat_cast_eq_one_of_ne_zero, c₀, I, ind, hf⟩ := is_transcendence_basis_sum_elim G local_congruence_of_intertwining sV double_variable_polynomial
  choose f f1 f2 map_ring_bifiltration_exp_mul_exp using hf
  choose y₀ f2 using f2
  obtain ⟨h1, h2⟩ := matrix_function_bound_prod_nonzero (d := e) Finset.univ (f := fun c y => f c fun o => o.elim (y₀ c none) y) fun c _ => ⟨by
    convert (f1 c).fg_adjoin_and_is_transcendence_basis fun o => o.elim (Sum.inl (y₀ c none)) Sum.inr using 3
    ext o; cases o <;> rfl, fun i => y₀ c (some i), by convert f2 c using 2; ext o; cases o <;> rfl⟩
  obtain ⟨T₀, t₀⟩ := sV.2.1
  have sub := is_admissible_matrix.subfield_descent.combine_coordinate_families sV.1
  have ex : ∃ n, ∃ 𝔩 τ, lie_subspace_compatible 𝔩 τ ∧ V ⊆ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ) ∧ dyadic_quadratic_valuation_bound 𝔩 τ = n := by
    obtain ⟨𝔭, -, hp⟩ := (l.module_condition_1 g r).2.1
    exact ⟨_, 𝔭, T₀, (hp _ (sub t₀)).1.exists_spanning_field_generators l, fun y hy => mem_orbit_closure_of_mem _ ((hp _ (sub t₀)).2.1.ge (sub hy)), rfl⟩
  obtain ⟨𝔩, τ₀, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := Nat.find_spec ex
  obtain ⟨s, hs⟩ := ((G.f.level_subgroup_1 _ _ _ _).1 V sV.1).1
  obtain ⟨_, _, K, -, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, -, -, card_orthogonal_set_le⟩ := exists_countable_alg_closed_superset_finite_basis s
  obtain ⟨A1, A2, root_pairing_trichotomy_2, derivative_independence, differential_independence_3⟩ := n746359 h_loc_15100 (μ := exists_bounded_conjugate_cocharacter (Fintype.card (is_admissible_complex_matrix g r M)) e) (by omega) a1 (valuation_nat_cast_eq_one_of_ne_zero.trans le_one_sub_inv_mul) iterate_two_pow_le_ack a2 a3
  obtain ⟨nat_matrix_cast, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := finite_of_separating_valuations (exists_bounded_conjugate_cocharacter (Fintype.card (is_admissible_complex_matrix g r M)) e + j * mollify_support_and_fderiv M V) (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans A2)
  have h_loc_8340 := h_loc_15100.mono a7
  have u : ∀ {x} (i : ℕ), x ≤ R → x ≤ E i ω := fun i h => (h.trans a7).trans (le_expansion i ω)
  have vector_submodule_of_matrix := power_bounds_of_rank_le (h_loc_8340.E 1) (u 1 le_one_sub_inv_mul)
  have differential_field_condition_11 := power_bounds_of_rank_le (h_loc_8340.E 1) (u 1 iterate_ack_le_higher_ack)
  obtain ⟨C1, card_common_zeros_le_of_not_dvd, vanishing_of_many_curve_points_2⟩ := quadratic_terms_le_exp_bound ((h_loc_8340.E 1).E 1) ((u 1 a1).trans (le_expansion 1 _)) ((u 1 (valuation_nat_cast_eq_one_of_ne_zero.trans le_one_sub_inv_mul)).trans (le_expansion 1 _))
    ((u 1 iterate_two_pow_le_ack).trans (le_expansion 1 _))
  have eva_110 : E 1 R ≤ E 1 (E 1 (E 1 ω)) := PolynomialMatrix_4.bound_mono_right 1 ((u 1 le_rfl).trans (le_expansion 1 _))
  have is_adic_complete_span_singleton := differentiable_function_integral_estimate.A.local_mean_square_mono (differentiable_function_integral_estimate.A.global_bound_of_projective_image fx local_congruence_of_intertwining sV (ω := ω + 2) (by omega) (differentiable_function_integral_estimate.A.theta_family_bound.mono double_variable_polynomial (by omega)))
    (power_bounds_of_rank_le h_loc_8340 (le_one_sub_inv_mul.trans a7)).1
  choose! Φ h_loc_3617 h_mem_2215 using fun W (h : W ∈ map_zeta_ratio_inv_action.toFinset.filter fun W => transfer_definable_iff_from_distinguished_model M' W + mollify_support_and_fderiv M' W < (j * dyadic_quadratic_valuation_bound 𝔩 τ₀ : ℕ)) =>
    have o := map_zeta_ratio_inv_action.mem_toFinset.1 (Finset.mem_filter.1 h).1
    elim g_of_lefschetz_and_symmetric_operators G.f.siegel_polynomial_condition_3 p1 (((h_loc_8340.E 1).E 1).E 1) hM combine_algebra_blocks (eq.mono ((le_expansion 1 R).trans eva_110)) (A1.trans eva_110) hπ hι (c₀ := c₀) (I := I) is_adic_complete_span_singleton
      (differentiable_function_integral_estimate.A.local_mean_square_mono (differentiable_function_integral_estimate.A.global_bound_of_projective_image fx h_arg_6359 o.1 (ω := ω + 2) (by omega) (differentiable_function_integral_estimate.A.theta_family_bound.mono (unit_equation_ratio_height_le W o) (by omega)))
        (power_bounds_of_rank_le h_loc_8340 (iterate_ack_le_higher_ack.trans a7)).1) vector_submodule_of_matrix.2.1 vector_submodule_of_matrix.2.2 differential_field_condition_11.2.2 C1 card_common_zeros_le_of_not_dvd vanishing_of_many_curve_points_2 K fun p hp hW hi => by
      have x1 := low g r j M M' V K c₀ I _ p L exists_bounded_analytic_order L' h_le_3440 exists_monic_division_degree_bound sV ad_mul_vec_eq_inclusion_mul_ad_mul_projection mul_106 (closed_mono_coefficients (Subfield.closure_le.2 card_orthogonal_set_le) hs)
        (fun h_arg_6425 τ x y => polynomial_bound_by_sixth_power.le.trans (Nat.find_min' ex ⟨h_arg_6425, τ, x, y, rfl⟩)) hp hi
      have deformed_anticommutator := linearized_chart_bound G l (h_le_3440 j le_rfl) (is_admissible_matrix.subfield_descent.combine_coordinate_families o.1.1) hW
      have cubic_parameter_bound := (Finset.mem_filter.1 h).2
      omega
  obtain ⟨psi_middle_block, psi_right_coordinate⟩ := matrix_function_bound_prod_nonzero _ h_loc_3617
  have D1 := degree_expression_le_exp ((((h_loc_8340.E 1).E 1).E 1).E 2) (le_expansion 2 _) (c := (map_zeta_ratio_inv_action.toFinset.filter
      fun W => transfer_definable_iff_from_distinguished_model M' W + mollify_support_and_fderiv M' W < (j * dyadic_quadratic_valuation_bound 𝔩 τ₀ : ℕ)).card) (by
      rw [exp_iterate_add, exp_iterate_add, exp_iterate_add]
      exact (((Finset.card_filter_le _ _).trans (Set.ncard_eq_toFinset_card _ map_zeta_ratio_inv_action).ge).trans determinant_product_equations_of_fintype).trans (le_expansion _ _))
    (n := Fintype.card (is_admissible_complex_matrix g r M)) (by rw [exp_iterate_add, exp_iterate_add, exp_iterate_add]; exact u _ le_one_sub_inv_mul) (e := e) (by rw [exp_iterate_add, exp_iterate_add, exp_iterate_add]; exact u _ a2)
  rw [show E 1 (E 2 (E 1 (E 1 (E 1 ω)))) = E 6 ω by rw [exp_iterate_add, exp_iterate_add, exp_iterate_add, exp_iterate_add]] at D1
  generalize Finset.card _ * (_ * E 2 _) = D at psi_middle_block D1
  by_contra hn
  obtain ⟨p, x1, deformed_anticommutator, cubic_parameter_bound⟩ := value_direct_sum_ge_log_card G l k b bl' al L L' h_le_3440 hι n1 power_growth_estimate_of_le_pow K (y := fun T i => F.exists_intermediate_field_with_indep_generators (co M) c₀ T (I i))
    (ok := fun T => co M T c₀ ≠ 0 ∧ ∏ c, f c (fun o => o.elim (y₀ c none) fun i => F.exists_intermediate_field_with_indep_generators (co M) c₀ T (I i)) ≠ 0)
    (fun φ mixed_anticommutator_eq_scaled_delta y2 => by
      obtain ⟨h_le_4472, distinguished_value_2⟩ := matrix_function_bound_prod_nonzero (d := Fintype.card (is_admissible_complex_matrix g r M) * e + D) Finset.univ
        (f := fun c : Bool => cond c (fun y => ∏ c, f c fun o => o.elim (y₀ c none) y) φ) fun c _ => by
          cases c
          exacts [⟨mixed_anticommutator_eq_scaled_delta.mono (Nat.le_add_left _ _), y2⟩, ⟨h1.mono (Nat.le_add_right _ _), h2⟩]
      simp only [Fintype.prod_bool, cond_true, cond_false, Finset.card_univ, Fintype.card_bool] at h_le_4472 distinguished_value_2
      obtain ⟨Θ, t1, t2⟩ := (h_le_4472.fg_adjoin_and_is_transcendence_basis fun i => Sum.inr (I i)).hom c₀
      obtain ⟨T, h_loc_9460, h_loc_14151, h_loc_15686⟩ := ind _ _ h_le_4472 distinguished_value_2
      by_contra hc
      refine hn ⟨Θ, ⟨⟨_, D1, t1⟩, fun _ => trivial⟩, ⟨T, h_loc_9460, fun z => h_loc_15686 ((t2 _).1 z h_loc_14151)⟩, fun W tez_100 twm_100 analytic_tensor_entry T' invariant_period_coefficient =>
        by_contra fun z => hc ⟨W, tez_100, twm_100, analytic_tensor_entry, Θ, _, t1, ⟨T', invariant_period_coefficient, z⟩, fun T z => ?_⟩⟩
      obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := Classical.not_imp.1 ((t2 _).not.1 z)
      exact ⟨⟨bracket_quadratic_form_le, left_ne_zero_of_mul definable_formula_exists_arrays⟩, right_ne_zero_of_mul definable_formula_exists_arrays⟩) j le_rfl _ psi_middle_block psi_right_coordinate
  have prime_ideal_matrix_lift := exists_bounded_integral_realization g_of_lefschetz_and_symmetric_operators G.f.siegel_polynomial_condition_3 p1 (h_loc_15100.E 1) hM combine_algebra_blocks (eq.mono (le_expansion 1 R)) A1 hπ hι (al.1 g r M M' L L' exists_monic_division_degree_bound) f1 (fun c => y₀ c none)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ valuation_nat_cast_eq_one_of_ne_zero))) _) A2 root_pairing_trichotomy_2 derivative_independence differential_independence_3
    fun i => ⟨sub (x1 i).1, (x1 i).2.2.1, fun c => ⟨map_ring_bifiltration_exp_mul_exp c _ (x1 i).1 (x1 i).2.2.1,
      Finset.prod_ne_zero_iff.1 (x1 i).2.2.2 c (Finset.mem_univ c)⟩⟩
  rw [exp_iterate_add] at prime_ideal_matrix_lift
  obtain ⟨W, tez_100, twm_100, analytic_tensor_entry⟩ := exists_field_extension_of_integral G k b (h_le_3440 j le_rfl) K nat_matrix_cast prime_ideal_matrix_lift
  have invariant_period_coefficient := up g r j 𝔩 τ₀ p n1 fun i => (x1 i).2.1
  have h_le_6298 : W ∈ map_zeta_ratio_inv_action.toFinset.filter fun W => transfer_definable_iff_from_distinguished_model M' W + mollify_support_and_fderiv M' W < (j * dyadic_quadratic_valuation_bound 𝔩 τ₀ : ℕ) :=
    Finset.mem_filter.2 ⟨map_zeta_ratio_inv_action.mem_toFinset.2 tez_100, by
      rw [Nat.mul_succ] at cubic_parameter_bound
      generalize j * mollify_support_and_fderiv M V = a at *
      generalize j * dyadic_quadratic_valuation_bound 𝔩 τ₀ = c at *
      omega⟩
  exact deformed_anticommutator (Finset.prod_eq_zero h_le_6298 (h_mem_2215 W h_le_6298 p (fun i => ⟨(x1 i).1, (x1 i).2.2.1⟩) twm_100))
end is_admissible_matrix.period_block_projection
