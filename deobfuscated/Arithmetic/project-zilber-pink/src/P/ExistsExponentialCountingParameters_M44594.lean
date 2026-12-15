import P.HomogeneousSumEqModIffAevalEq_M06120
import P.PadicComplexValuation_M14512

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.OrthogonalTripotentDecomposition
open finite_scale_index finite_scale_index.L Matrix Complex Filter Topology Metric MvPolynomial
open finite_scale_index.holds_after_finite_extension (exists_section_derivative_matrix fderiv_eq_jacobian_mul_vec)
open finite_scale_index.holds_after_finite_extension.AnalyticContinuation_1 (mem_of_eq_on_domain)

theorem hom {r d : ℕ} {P : MvPolynomial (Fin r) ℂ} (h : P.IsHomogeneous d) (c : ℂ) (x : V r) :
    eval (fun i => c * x i) P = c ^ d * eval x P := by
  simp only [eval_eq', mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : ∑ i, m i = d := by rw [← h (mem_support_iff.1 hm)]; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [this]; ring
theorem exists_exponential_counting_parameters {b : ℕ} (h : ContainsSpecialLinear_1 b) : 2 ^ (400 * b) ≤ A 1 b := by
  have := Nat.two_mul_sq_add_one_le_two_pow_two_mul (b / 2 + 1)
  have l : 2 ^ (2 * (b / 2 + 1)) ≤ 2 ^ (b + 5) := Nat.pow_le_pow_right two_pos (by omega)
  have : 400 * b ≤ 2 * (b / 2 + 1) ^ 2 := by
    have a : b ≤ 2 * (b / 2 + 1) := by omega
    have c : 400 ≤ b / 2 + 1 := by unfold ContainsSpecialLinear_1 at h; omega
    nlinarith [Nat.mul_le_mul c a]
  exact (Nat.pow_le_pow_right two_pos (by omega)).trans (N.exi_138 b)
theorem mul_one_add_pow_le {b c j : ℕ} {x : ℝ} (h : 1 ≤ b) (l : b ≤ c) (l' : j ≤ c) (x0 : 0 ≤ x) : (b * (1 + x)) ^ j ≤ exists_uniform_valuation_bound_of_is_algebraic c x := by
  have : (1 : ℝ) ≤ b := by exact_mod_cast h
  have : (b : ℝ) ≤ c := by exact_mod_cast l
  exact (pow_le_pow_right₀ (by nlinarith) l').trans (pow_le_pow_left₀ (by positivity) (by gcongr) _)
variable {D : IsHypersurfacePresentation}
theorem has_100 (K : analytic_matrix_data.ScaledLaurentMonomialData D) {β : ℂ → complex_coordinate_condition D.n ℝ} (m : ∀ᶠ u in 𝓝 0, β u ∈ D.X) (a : AnalyticAt ℂ (fun u => D.co D.y₀ (β u)) 0) :
    DifferentiableAt ℂ (fun u => K.cd (β u)) 0 :=
  ((analytic_matrix_data.AnalyticContinuity_5.exists_bounded_projective_scaling K).differentiableAt.comp 0 a.differentiableAt).congr_of_eventuallyEq (m.mono fun u hu => by
    show K.cd (β u) = analytic_matrix_data.AnalyticContinuity_5.exists_bounded_projective_scaling K (D.co D.y₀ (β u)); rw [← (K.bij.2 _ hu).2.2, analytic_matrix_data.AnalyticContinuity_5.left_inverse_mul_vec])

theorem exists_homogeneous_of_bounded_polynomial (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (wo : holds_after_finite_extension.analytic_regularity_3) (complex_of_rooted_direction_system : analytic_matrix_data.theta_relations_field_condition) : dehomogenization_coeff_spec_1 := by
  intro D K M b k r θ J hb cont_diff_at_smul_fderiv_apply bounded_analytic_chart_of_prime com_109 analytic_growth_bound_of_local_estimates norm_leading_coeff_mul_le exists_valuation_comparison_family full nu W
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have wf : D.OrthogonalTripotentDecomposition M ((k + 1) * (K.N + 1) + 1) (CompatibleLieCongruences K θ J) := by rw [mul_comm]; exact wo D K.toHomogeneousConePresentation M _ _ fun i => exists_valuation_comparison_family (J i)
  refine ⟨wf, ?_⟩
  have h_le_3457 : 65536 ≤ b := hb
  have N := (period_index_le_exp K).trans cont_diff_at_smul_fderiv_apply.1
  have n := cont_diff_at_smul_fderiv_apply.1
  obtain ⟨s, exists_subst_hom_preserving_constant, h1, sU, sZ, sh, co, ht, nz, hd⟩ := exists_normal_closure_valuations K J dyadic_quadratic_valuation_bound (by omega) cont_diff_at_smul_fderiv_apply.1 bounded_analytic_chart_of_prime analytic_growth_bound_of_local_estimates (fun i => (exists_valuation_comparison_family i).1) wf.1 nu
  obtain ⟨e, Ψ, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22⟩ := bounded_analytic_chart_of_prime.mid
  have m : AdjointInvariantProjector e Ψ := ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩
  have map_polynomial_family_comp : (b : ℝ) ≤ s.b := by rw [exists_subst_hom_preserving_constant]; exact_mod_cast b.le_succ
  obtain ⟨exists_alg_equiv_of_fixed_values, cG, h_loc_16877, h_mem_1919, h_ne_zero_969⟩ := structure_coordinate_bound K (ε := e) (Ψ := Ψ) (by omega) (by omega) (by omega) (fun i j l => by
    rw [norm_intCast]; exact le_trans (by exact_mod_cast cont_diff_at_smul_fderiv_apply.2 i j l) map_polynomial_family_comp) (fun i p => ⟨(bounded_analytic_chart_of_prime.sz.2 i p).1.trans map_polynomial_family_comp,
      (bounded_analytic_chart_of_prime.sz.2 i p).2.trans map_polynomial_family_comp⟩) (fun i j => ⟨(core_condition_22 i j).1.trans map_polynomial_family_comp, (core_condition_22 i j).2.trans map_polynomial_family_comp⟩) co ht hd
  have U : ∀ v, v ∈ s.U ↔ v ∈ K.Ω ∧ weighted_product_bound K (k + 1) θ J (K.pt v) ≠ 0 := fun v => by rw [sU]; rfl
  have h_loc_11205 : ∀ y ∈ D.X, weighted_product_bound K (k + 1) θ J y ≠ 0 → K.cd y ∈ s.U := fun y hy h =>
    (U _).2 ⟨(K.bij.2 y hy).1, by rwa [(K.bij.2 y hy).2.1]⟩
  have logarithmic_error_bound : ∀ y ∈ {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}, K.cd y ∈ s.U := fun y h =>
    h_loc_11205 y h.1 (mul_ne_zero h.2.1 (pow_ne_zero _ h.2.2))
  have P := fun v wed_100 => field_range_le_of_ratios_generate K weighted_projectors_mul_inverse m (nz v wed_100)
  have bound_succ_of_transfer : ∀ γ ∈ D.norm_kronecker_eq_mul M, ∀ y ∈ D.X, arithmeticAction_1 γ y ∈ D.X ∧ D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.local_parameter D γ) y ≠ 0 ∧ weighted_product_bound K (k + 1) θ J (arithmeticAction_1 γ y) =
      D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.local_parameter D γ) y ^ ((k + 1) * ((k + 1) * (K.N + 1) + 1 + 1)) * weighted_product_bound K (k + 1) θ J y := fun γ g y hy => by
    obtain ⟨map_zeta_ratio_inv_action, -, unit_equation_ratio_height_le⟩ := analytic_on_complex_ball.P.local_parameter_action_1 (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level g)
    refine ⟨(unit_equation_ratio_height_le y hy).1, analytic_matrix_data.AnalyticContinuity_5.automorphy_factor_ne_zero_3 ch weighted_projectors_mul_inverse hy map_zeta_ratio_inv_action (unit_equation_ratio_height_le y hy), ?_⟩
    rw [weighted_product_bound, weighted_product_bound, wf.2 γ g y hy, show θ (arithmeticAction_1 γ y) (J 0) = _ from (exists_valuation_comparison_family (J 0)).2 γ g y hy, analytic_on_complex_ball.local_parameter]; ring
  have mv : ∀ γ ∈ D.norm_kronecker_eq_mul M, ∃ z, (∀ v ∈ s.U, K.cd (arithmeticAction_1 γ (K.pt v)) ∈ s.U ∧ ((analytic_on_complex_ball.local_parameter D γ - 1) ^ 3 = 0 → z = analytic_on_complex_ball.local_parameter D γ) ∧
      local_section_compatible K (hom_200 K θ J) e (K.cd (arithmeticAction_1 γ (K.pt v))) = z * local_section_compatible K (hom_200 K θ J) e v ∧
      stacked_differential_coordinate_matrix K (hom_200 K θ J) e Ψ (K.cd (arithmeticAction_1 γ (K.pt v))) * z = stacked_differential_coordinate_matrix K (hom_200 K θ J) e Ψ v ∧ zᵀ * scaled_mul_mem_filtration D.L ℂ * z = scaled_mul_mem_filtration D.L ℂ) ∧
      ∀ v ∈ s.U, ∀ q, characteristic_locus K (hom_200 K θ J) e Ψ (K.cd (arithmeticAction_1 γ (K.pt v))) q = characteristic_locus K (hom_200 K θ J) e Ψ v q := fun γ g => by
    have a := holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level g
    have map_zeta_ratio_inv_action := (analytic_on_complex_ball.P.local_parameter_action_1 a).1
    have u := mul_nonsing_inv _ map_zeta_ratio_inv_action.1
    have generator_u_ne_zero : ∀ v ∈ s.U, K.cd (arithmeticAction_1 γ (K.pt v)) ∈ s.U := fun v wed_100 => by
      obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := bound_succ_of_transfer γ g _ (K.bij.1 v ((U v).1 wed_100).1).1
      exact h_loc_11205 _ derivation_coordinate_eq_sum (tensor_valuation_bound ▸ mul_ne_zero (pow_ne_zero _ deriv_eq_sub_base_value) ((U v).1 wed_100).2)
    have inu_100 : ∀ q : Fin K.N, ∀ x ∈ D.X, θ (arithmeticAction_1 γ x) (J q.succ) / θ (arithmeticAction_1 γ x) (J 0) = θ x (J q.succ) / θ x (J 0) := fun q x hx => by
      rw [show θ (arithmeticAction_1 γ x) (J 0) = _ from (exists_valuation_comparison_family _).2 γ g x hx, show θ (arithmeticAction_1 γ x) (J q.succ) = _ from (exists_valuation_comparison_family _).2 γ g x hx]
      exact mul_div_mul_left _ _ (pow_ne_zero _ (bound_succ_of_transfer γ g x hx).2.1)
    have δ := fun v (wed_100 : v ∈ s.U) => @det_linear_evaluations_eq_det_mul_det D K (hom_200 K θ J) v _ (K.integral_of_derivation_valuation_bounds γ a v ((U v).1 wed_100).1).differentiableAt
      (fun q => ((ht q).ana_103 _ (generator_u_ne_zero v wed_100)).differentiableAt) (by
        filter_upwards [K.op.1.mem_nhds ((U v).1 wed_100).1] with w hw q
        have hx := (K.bij.1 w hw).1
        rw [hom_200, (K.bij.2 _ (bound_succ_of_transfer γ g _ hx).1).2.1, inu_100 q _ hx, hom_200]) (nz v wed_100) (nz _ (generator_u_ne_zero v wed_100))
    have matrix_transform_bound_mono_1 : ∀ v ∈ s.U, sum_mul_map_sub_sum K (hom_200 K θ J) (K.cd (arithmeticAction_1 γ (K.pt v))) = analytic_on_complex_ball.local_parameter D γ * sum_mul_map_sub_sum K (hom_200 K θ J) v := fun v wed_100 =>
      analytic_chart_composition_1 K weighted_projectors_mul_inverse complex_of_rooted_direction_system (τ := fun q y => θ y (J q.succ) / θ y (J 0)) a inu_100 ((U v).1 wed_100).1 (fun q => (ht q).ana_103 v wed_100) fun q => (ht q).ana_103 _ (generator_u_ne_zero v wed_100)
    have partial_derivative_relations := fun v (wed_100 : v ∈ s.U) => rel K m (P v wed_100) (P _ (generator_u_ne_zero v wed_100)) map_zeta_ratio_inv_action.2 u (by
      rw [mul_assoc_of_mul_eq (analytic_factorization_identities K).1, mul_assoc_of_mul_eq (analytic_factorization_identities K).1, Matrix.mul_assoc, Matrix.mul_assoc]; exact matrix_transform_bound_mono_1 v wed_100) (by
      rw [mul_vec_eq_derivative_sum K weighted_projectors_mul_inverse (exists_alg_equiv_of_fixed_values.mollify_support_and_fderiv (generator_u_ne_zero v wed_100)) (nz _ (generator_u_ne_zero v wed_100)), mul_vec_eq_derivative_sum K weighted_projectors_mul_inverse (exists_alg_equiv_of_fixed_values.mollify_support_and_fderiv wed_100) (nz v wed_100), mulVec_smul, mulVec_sum]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [δ v wed_100 (derivative_transformed_section K weighted_projectors_mul_inverse (d := 0) (exists_alg_equiv_of_fixed_values.mollify_support_and_fderiv wed_100)).1 (derivative_transformed_section K weighted_projectors_mul_inverse (d := 0) (exists_alg_equiv_of_fixed_values.mollify_support_and_fderiv (generator_u_ne_zero v wed_100))).1
        (mem_of_superset (s.op.mem_nhds wed_100) matrix_transform_bound_mono_1) i, homogeneous_gradient_estimate])
    refine ⟨_, fun v wed_100 => ⟨generator_u_ne_zero v wed_100, fun h => ?_, (partial_derivative_relations v wed_100).2⟩, fun v wed_100 q => ?_⟩
    · rw [mul_sub, unipotent_mul_idempotent_eq_self m.c m.frame_residual (r := γ.1.map Int.cast) (by ext i j; simp [analytic_on_complex_ball.local_parameter]) (SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration map_zeta_ratio_inv_action.2 u) (partial_derivative_relations v wed_100).1 h, mul_one,
        sub_add_cancel]
    · rw [characteristic_locus, δ v wed_100 (cG.mollify_support_and_fderiv wed_100) (cG.mollify_support_and_fderiv (generator_u_ne_zero v wed_100)) (mem_of_superset (s.op.mem_nhds wed_100) fun w hw => (partial_derivative_relations w hw).2.1) q]
      exact mul_assoc_of_mul_eq (partial_derivative_relations v wed_100).2.2.1 _
  have Y : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
  have nm := exists_exponential_counting_parameters hb
  have poly : ∀ F, SubspaceDivisorData s 0 (300 * s.b) F → (∀ γ ∈ D.norm_kronecker_eq_mul M, ∀ v ∈ s.U, F (K.cd (arithmeticAction_1 γ (K.pt v))) = F v) →
      ∃ Q : MvPolynomial (Fin (r + 1)) ℂ, Q.totalDegree ≤ A 1 b ∧
        ∀ y ∈ {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}, F (K.cd y) = eval (zero_free_polydisc_iff_ring_bifiltration K (k + 1) θ J y) Q := fun F c i => by
    obtain ⟨H, hH, q⟩ := c.2.1
    have q' : ∀ y ∈ D.X, weighted_product_bound K (k + 1) θ J y ≠ 0 → H (K.cd y) = F (K.cd y) * weighted_product_bound K (k + 1) θ J y ^ 2 ^ (300 * s.b) := fun y hy h => by
      rw [← q _ (h_loc_11205 y hy h), (sh _).1, (K.bij.2 y hy).2.1]
    generalize hc : 2 ^ (300 * s.b) = c at q'
    obtain ⟨Q, has_maximal_galois_displacement, weighted_value_condition⟩ := full (((k + 1) * (K.N + 1) + 1 + 1) * (c + 1)) (fun y => H (K.cd y) * weighted_product_bound K (k + 1) θ J y)
      ⟨mem_of_eq_on_domain ((h1 _).1 (mul_mem hH s.hh.1)) fun y hy => by rw [Pi.mul_apply, (sh _).1, (K.bij.2 y hy).2.1], fun γ g y hy => by
        obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := bound_succ_of_transfer γ g y hy
        by_cases h : weighted_product_bound K (k + 1) θ J y = 0
        · simp only [tensor_valuation_bound, h, mul_zero]
        · have := i γ g _ (h_loc_11205 y hy h)
          rw [(K.bij.2 y hy).2.1] at this
          show H _ * _ = _ * (H _ * _)
          rw [q' y hy h, q' _ derivation_coordinate_eq_sum (tensor_valuation_bound ▸ mul_ne_zero (pow_ne_zero _ deriv_eq_sub_base_value) h), this, tensor_valuation_bound, ← mul_assoc (k + 1), pow_mul, analytic_on_complex_ball.local_parameter]; ring⟩
    refine ⟨rename Fin.succ Q * X 0 ^ (c + 1), (totalDegree_mul _ _).trans ((add_le_add ((totalDegree_rename_le _ _).trans
      has_maximal_galois_displacement.totalDegree_le) (totalDegree_X_pow _ _).le).trans (le_trans ?_ nm)), fun y h => ?_⟩
    · have c1 : c + 1 ≤ 2 ^ (390 * b) := hc ▸ Nat.pow_lt_pow_right one_lt_two (by omega)
      have c2 : (k + 1) * (K.N + 1) + 1 + 1 + 1 ≤ 2 ^ (10 * b) := (quadratic_forms_eq_sum_embeddings (by omega) analytic_growth_bound_of_local_estimates N).1.trans (Nat.pow_le_pow_right two_pos (by omega))
      rw [← Nat.succ_mul, show 400 * b = 10 * b + 390 * b by omega, pow_add]
      exact Nat.mul_le_mul c2 c1
    · obtain ⟨hy, n0, n1 : CompatibleLieCongruences K θ J y ≠ 0⟩ := h
      have a := weighted_value_condition y hy
      have a' := hom has_maximal_galois_displacement (θ y (J 0)) fun i => θ y i / θ y (J 0)
      simp only [mul_div_cancel₀ _ n0] at a'
      rw [q' y hy (mul_ne_zero n0 (pow_ne_zero _ n1)), a', weighted_product_bound, mul_assoc, ← pow_succ, pow_mul, pow_succ' (θ y (J 0)), mul_pow,
        mul_pow, mul_left_comm, mul_assoc, mul_right_inj' (pow_ne_zero _ n0)] at a
      rw [map_mul, eval_rename, map_pow, eval_X, zero_free_polydisc_iff_ring_bifiltration, Fin.cons_zero, div_pow, ← mul_div_assoc,
        eq_div_iff (pow_ne_zero _ (pow_ne_zero _ n1)), a, mul_comm]
      rfl
  have transfer_invariant_valuation_predicate : ∀ F, SubspaceDivisorData s 0 (300 * s.b) F → ∀ y ∈ {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}, analytic_matrix_data.analytic_at_point D (fun x => F (K.cd x)) y ∧
      ‖F (K.cd y)‖ ≤ exists_uniform_valuation_bound_of_is_algebraic (A 1 b) (‖y‖ + ‖zero_free_polydisc_iff_ring_bifiltration K (k + 1) θ J y‖) := fun F c y h => by
    refine ⟨(analytic_matrix_data.AnalyticContinuity_5.analytic_at_iff_chart K h.1).2 ((c.ana_103 _ (logarithmic_error_bound y h)).congr ?_), (c.2.2 _ (sZ ▸ logarithmic_error_bound y h) _ (mem_closedBall_self (by simp))).trans ?_⟩
    · filter_upwards [K.op.1.mem_nhds (K.bij.2 y h.1).1] with w hw
      rw [(K.bij.1 w hw).2]
    · rw [(sh _).2, (K.bij.2 y h.1).2.1, ← pow_mul, ← pow_mul, ← pow_add]
      refine mul_one_add_pow_le (by omega) (le_trans (by omega) ((Nat.lt_two_pow_self (n := 400 * b)).le.trans nm)) (le_trans ?_ nm) (by positivity)
      exact (Nat.mul_le_mul_right _ Y).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
  choose! z exists_uniform_rank_threshold h_mem_857 using mv
  choose Ω h_arg_3577 h_arg_9269 using fun q i j => poly _ (h_mem_1919 q i j) fun γ g v wed_100 => congrFun (congrFun (h_mem_857 γ g v wed_100 q) i) j
  choose Γ h_ne_zero_1194 h_arg_5350 using fun i j => poly _ (h_ne_zero_969 i j) fun γ g v wed_100 => congrFun (congrFun (by
    obtain ⟨-, -, a, -, c⟩ := exists_uniform_rank_threshold γ g v wed_100
    rw [mul_assoc] at c
    simp only [a, transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (scaled_mul_mem_filtration D.L ℂ), mul_assoc_of_mul_eq c] :
      (local_section_compatible K (hom_200 K θ J) e (K.cd (arithmeticAction_1 γ (K.pt v))))ᵀ * scaled_mul_mem_filtration D.L ℂ * local_section_compatible K (hom_200 K θ J) e (K.cd (arithmeticAction_1 γ (K.pt v))) =
        (local_section_compatible K (hom_200 K θ J) e v)ᵀ * scaled_mul_mem_filtration D.L ℂ * local_section_compatible K (hom_200 K θ J) e v) i) j
  let σ := (Fintype.equivFin (BoundedProjectionData K.N ⊕ Fin D.n)).symm
  refine ⟨_, fun y => (local_section_compatible K (hom_200 K θ J) e (K.cd y)).submatrix id σ, fun y => (stacked_differential_coordinate_matrix K (hom_200 K θ J) e Ψ (K.cd y)).submatrix σ id,
    (evaluation_pair_mem_relation K).submatrix σ σ, (coordinate_degree_condition K).submatrix σ id, ⟨?_, fun y h i j => ⟨(transfer_invariant_valuation_predicate _ (cG i (σ j)) y h).1, (transfer_invariant_valuation_predicate _ (h_loc_16877 (σ j) i) y h).1⟩⟩,
    fun γ g u y h => ?_, fun y h => ⟨?_, congrArg (·.submatrix σ id) (coordinate_degree_identity K), fun v => ?_, fun v => ?_⟩,
    ⟨fun l => of fun i j => ∑ q with (J q.succ).succ = l, Ω q (σ i) (σ j), fun l i j => totalDegree_finsetSum_le
      (s := Finset.univ.filter fun q : Fin K.N => (J q.succ).succ = l) (f := fun q => Ω q (σ i) (σ j)) fun q _ => h_arg_3577 _ _ _,
      fun β e1 e2 i j => ?_⟩, ⟨of fun i j => Γ (σ i) (σ j), fun i j => h_ne_zero_1194 (σ i) (σ j), fun y h => Matrix.ext fun i j => h_arg_5350 (σ i) (σ j) y h⟩,
    fun y h i j => ⟨(transfer_invariant_valuation_predicate _ (cG i (σ j)) y h).2, (transfer_invariant_valuation_predicate _ (h_loc_16877 (σ j) i) y h).2⟩⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (Nat.add_le_add_left n _).trans ((quadratic_forms_eq_sum_embeddings (by omega) analytic_growth_bound_of_local_estimates N).2.1.trans ((Nat.pow_le_pow_right two_pos (by omega)).trans nm))
  · obtain ⟨-, a1, a2, a3, -⟩ := exists_uniform_rank_threshold γ g _ (logarithmic_error_bound y h)
    rw [(K.bij.2 y h.1).2.1, a1 u] at a2 a3
    exact ⟨congrArg (·.submatrix id σ) a2, congrArg (·.submatrix σ id) a3⟩
  · exact (submatrix_mul_equiv _ _ _ σ _).trans (tendsto_of_flat_valuation_transfer K m (P _ (logarithmic_error_bound y h)))
  · beta_reduce
    rw [submatrix_mul_equiv]
    exact (adjoint_sub_eq_smul_imaginary_unit K weighted_projectors_mul_inverse ch h.1 v).1.trans (image_kernel_factorizations K m (P _ (logarithmic_error_bound y h)) v).1
  · beta_reduce
    rw [submatrix_mul_equiv]
    refine ((adjoint_sub_eq_smul_imaginary_unit K weighted_projectors_mul_inverse ch h.1 v).2.trans (image_kernel_factorizations K m (P _ (logarithmic_error_bound y h)) v).2).trans ⟨fun ⟨u, a⟩ => ⟨u ∘ σ, ?_⟩, fun ⟨u, a⟩ => ⟨u ∘ σ.symm, ?_⟩⟩
    · rw [submatrix_mulVec_equiv, Function.comp_assoc u, σ.self_comp_symm]; exact a
    · rw [submatrix_mulVec_equiv] at a; exact a
  · have h := e1.self_of_nhds
    have wed_100 := logarithmic_error_bound _ h
    have exists_monic_division_degree_bound := (has_100 K (e1.mono fun _ => And.left) e2).hasDerivAt
    generalize deriv (fun u => K.cd (β u)) 0 = d at exists_monic_division_degree_bound
    have dt : ∀ q : Fin K.N, deriv (fun u => zero_free_polydisc_iff_ring_bifiltration K (k + 1) θ J (β u) (J q.succ).succ) 0 = (exists_section_derivative_matrix (hom_200 K θ J) (K.cd (β 0)) *ᵥ d) q :=
      fun q => by
        rw [← fderiv_eq_jacobian_mul_vec, ← (((ht q).ana_103 _ wed_100).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 exists_monic_division_degree_bound).deriv]
        refine EventuallyEq.deriv_eq (e1.mono fun u hu => ?_)
        show _ = hom_200 K θ J q (K.cd (β u))
        rw [hom_200, (K.bij.2 _ hu.1).2.1]; rfl
    have cont_diff_at_smul_fderiv_apply : (∑ l, deriv (fun u => zero_free_polydisc_iff_ring_bifiltration K (k + 1) θ J (β u) l) 0 • (of fun i j => ∑ q with (J q.succ).succ = l,
        Ω q (σ i) (σ j)).map (eval (zero_free_polydisc_iff_ring_bifiltration K (k + 1) θ J (β 0)))) =
        (stacked_differential_coordinate_matrix K (hom_200 K θ J) e Ψ (K.cd (β 0)) * matrix_directional_derivative (local_section_compatible K (hom_200 K θ J) e) (K.cd (β 0)) d).submatrix σ σ := by
      have exists_continuous_polynomial_divided_difference : matrix_directional_derivative (local_section_compatible K (hom_200 K θ J) e) (K.cd (β 0)) d = ∑ q, (exists_section_derivative_matrix (hom_200 K θ J) (K.cd (β 0)) *ᵥ d) q •
          matrix_directional_derivative (local_section_compatible K (hom_200 K θ J) e) (K.cd (β 0)) ((exists_section_derivative_matrix (hom_200 K θ J) (K.cd (β 0)))⁻¹ᵀ q) := by
        ext i j
        conv_lhs => rw [← one_mulVec d, ← nonsing_inv_mul _ (nz _ wed_100).isUnit, ← mulVec_mulVec, mulVec_eq_sum]
        simp only [matrix_directional_derivative, of_apply, map_sum, Matrix.sum_apply, op_smul_eq_smul, map_smul, Matrix.smul_apply]
      ext i j
      rw [exists_continuous_polynomial_divided_difference, Matrix.mul_sum, submatrix_apply, Matrix.sum_apply, Matrix.sum_apply,
        ← Finset.sum_fiberwise Finset.univ fun q : Fin K.N => (J q.succ).succ]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.smul_apply, map_apply, of_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [← (Finset.mem_filter.1 hq).2, dt, ← h_arg_9269 q _ _ _ h, Matrix.mul_smul]; rfl
    refine ((cG.mollify_support_and_fderiv wed_100 i (σ j)).hasFDerivAt.comp_hasDerivAt 0 exists_monic_division_degree_bound).deriv.trans (Eq.symm ?_)
    refine (congrArg (fun X : InvolutionPreservingRepresentation _ => ((local_section_compatible K (hom_200 K θ J) e (K.cd (β 0))).submatrix id σ * X : analytic_polynomial_indices _ _) i j) cont_diff_at_smul_fderiv_apply).trans ?_
    beta_reduce
    rw [submatrix_mul_equiv, mul_assoc_of_mul_eq (show local_section_compatible K _ e _ * stacked_differential_coordinate_matrix K _ e Ψ _ = 1 from tendsto_of_flat_valuation_transfer K m (P _ wed_100)), Matrix.one_mul]; rfl

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.OrthogonalTripotentDecomposition
