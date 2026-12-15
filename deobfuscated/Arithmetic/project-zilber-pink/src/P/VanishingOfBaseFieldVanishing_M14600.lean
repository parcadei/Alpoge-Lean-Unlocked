import P.ContDiffClmApplyOfContDiff_M15504

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.level_subgroup
open Matrix finite_scale_index.L finite_scale_index.E.comm_ring_condition Module Filter NumberField
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100)
open E (Equ_100 complex_linear_map_of_rational conjugate_orbit_condition analytic_matrix_condition_17)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (PadicComplexValuation WeightedIrreducibilityBounds)
open polynomial_differentiation_condition_1 (com_124)
open A (recursive_bound_iff_norm_le norm_mul_vec_le_of_norm_le_one integral_automorphism_iff trace_span_of_paired_scalars mem_normalizer_iff_1 mem_fixed_kernel_iff norm_sub_le_of_ultrametric norm_add_le_of_ultrametric)
open B (mem_stabilizer_iff_1 exists_extension_matrix_data)
variable {l : ℕ} [Fact l.Prime] {D : IsHypersurfacePresentation} {𝔱 V : RootCorootAxioms D.n} {N d : ℕ} {z : complex_coordinate_condition D.n ℤ} {f : Polynomial ℤ}

theorem van_200 (differential_span_of_derivation_stability : analytic_matrix_condition_17 → absolute_value_bound_statement) (h_loc_9632 : chart_index_and_discriminant_condition) (derivative_in_chart : local_valuation_condition_12) (mul_le_small_rpow : number_field_prime_condition) (differentiable_at_jacobian_det : theta_uniformization_of_tensor_stabilizers) (wf : AdmissibleHeightParameters) (transcendence_basis_specialization_step : frobenius_intertwining_matrix_criterion) (adjoin_image_eq_top_of_base_change : product_locus_dimension_bound_1) (st : algebraic_ratio_approximation) (ta : root_coroot_compatibility_3) (graded_domain_degree_bound : differential_estimate_1)
    (sl : tagged_matrix_inverse_separation_condition) (valuation_property_of_number_field : padic_matrix_image_of_inf_condition) (derivative_transformed_section : finitary_prime_condition.scalar_extension_hypothesis) (S : DerivationEmbeddingInvariance) : scalar_extension_of_polynomial_complexity S := by
  intro ch ty mem_of_iterate_smul_relation f₀ D
  obtain ⟨c₁, ch⟩ := differential_span_of_derivation_stability ch
  obtain ⟨c₂, mem_of_iterate_smul_relation⟩ := mem_of_iterate_smul_relation D
  obtain ⟨c₃, tr⟩ := tor ta D
  obtain ⟨c₄, wf⟩ := wf D.n
  obtain ⟨h_loc_8047, derivative_transformed_section⟩ := derivative_transformed_section ((D.n + 1) ^ (D.n + 1))
  obtain ⟨c₆, e₆⟩ : ∃ c, c = (c₃ + 1) * h_loc_8047 + c₃ + c₂ + 1 + 1 := ⟨_, rfl⟩
  refine ⟨((D.n + 1) ^ (D.n + 1) * f₀ + c₆ + 4 + 1) * c₁ * (c₂ + 3) * c₄, fun k y R U t B _ G e K _ p v σ E x w 𝔱 δ₀ F kf s h transform_polynomial_pair => ?_⟩
  have bifiltration_and_deriv_compatibility_of_over := (ty D U y G.eventually_common_zero_condition.1).1
  obtain ⟨s1, -, mul_vec_eq_zero_of_det_ne_zero⟩ := st D U y G.eventually_common_zero_condition.1.1
  obtain ⟨cont_diff_at_smul_fderiv_apply, -, cm, -⟩ := mul_vec_eq_zero_of_det_ne_zero e F
  obtain ⟨le, B', z, f, d, b', T⟩ := tr h
  obtain ⟨-, coeff_add_2, -, -, -, sF⟩ := sl D U y e 𝔱 B' z f d G.eventually_common_zero_condition.1.1 F T le
  obtain ⟨fd, fr, definable_coordinate_bounds, st'⟩ := exists_bounded_conjugate_fields T
  generalize hF : IntermediateField.adjoin ℚ (f.rootSet ℂ) = F₁ at *
  haveI := exists_extension_matrix_data F₁
  have pri_104 := derivative_transformed_section F₁ F₁ _ B' fr hF.symm le_rfl fun x m => ⟨⟨f, T.cont_diff_and_polynomial_of_linear_generators.1, Polynomial.aeval_eq_zero_of_mem_rootSet m⟩,
    fun σ => T.cont_diff_and_polynomial_of_linear_generators.2.2.2.2 _ (definable_coordinate_bounds σ x m)⟩
  obtain ⟨d₂, 𝓑, d0, pulled_back_operator_condition, valuation_det_le_of_span, mem_of_iterate_smul_relation⟩ := mem_of_iterate_smul_relation k y R U t B ‹_› G p v σ E x w 𝔱 δ₀ s h
  obtain ⟨h_arg_540, nb, exi_145⟩ := G.eventually_common_zero_condition.2
  obtain ⟨⟨Ω, option_equiv_left_rename_some, def_101, local_orbit_comparison⟩, -⟩ := wf D.L e _ (killing_det_ne_zero D.mem) cont_diff_at_smul_fderiv_apply coeff_add_2
  obtain ⟨r, hr⟩ : ∃ r, r = (discr F₁).natAbs * d * d₂ * p * h_arg_540 := ⟨_, rfl⟩
  have projection_eq_of_bracket_eq_zero := h.1
  have tendsto_inv_pow_at_top_zero : 0 < r := by have := Int.natAbs_pos.2 (discr_ne_zero F₁); have := T.van_200.1; have := exi_145.1; rw [hr]; positivity
  have com_109 := Int.natAbs_pos.2 (discr_ne_zero K)
  choose τ t1 t2 using fun ω : Ω => transform_polynomial_pair _ (def_101 ω.2)
  choose l u _ l1 exists_square_decomposition_of_quartic exi_119 exists_affine_fourth_power_repr using fun ω : Ω => ch (BoundedAnalyticChart F₁ ⊓ BoundedAnalyticChart K) (τ ω) (r * (discr K).natAbs) 𝓑 ⟨F₁ ⊔ K, inferInstance,
    le_inf (integral_polynomial_hypothesis.B.bounded_analytic_chart_antitone le_sup_left) (integral_polynomial_hypothesis.B.bounded_analytic_chart_antitone le_sup_right)⟩ (fun ρ m => ⟨mem_stabilizer_iff_1.2 fun a i => (congrArg (τ ω)
      (mem_stabilizer_iff_1.1 m.1 _ (st' (τ ω)⁻¹ a i))).trans ((τ ω).apply_symm_apply a), (BoundedAnalyticChart K).mul_mem ((BoundedAnalyticChart K).mul_mem (t1 ω) m.2) (inv_mem (t1 ω))⟩)
    (by positivity) fun q O ρ a b c i => ⟨(h_loc_9632 F₁).2 q O ρ a (fun j => b (by rw [hr]; simp only [mul_assoc]; exact j.mul_right _)) c i,
      (h_loc_9632 K).2 q O ρ a (fun j => b (j.mul_left _)) c i⟩
  have exists_monic_division_degree_bound : ∀ ω, l ω ^ (c₂ + 3) ∣ ∏ ω, l ω ^ (c₂ + 3) := fun ω => Finset.dvd_prod_of_mem _ (Finset.mem_univ ω)
  have ne : ∀ ω, l ω ≠ p := fun ω j => l1 ω (by rw [hr, j]; exact ((dvd_mul_left _ _).mul_right _).mul_right _)
  refine ⟨∏ ω, l ω ^ (c₂ + 3), ⟨Finset.prod_pos fun ω _ => pow_pos (u ω).hp.1.pos _, fun p' v' σ' E' x' w' h_arg_1795 δ' s' n' cn h' => ?_⟩, ?_⟩
  · obtain ⟨le', _, z', f', d', -, T'⟩ := tr h'
    obtain ⟨-, ca', -, eval_product_coeff_relation, -⟩ := sl D U y e h_arg_1795 _ z' f' d' G.eventually_common_zero_condition.1.1 F T' le'
    have lv := arithmetic_family_of_base v.hp.1 projection_eq_of_bracket_eq_zero fun j : p ∣ ∏ ω, l ω ^ (c₂ + 3) => let ⟨ω, _, i⟩ := (v.hp.1.prime.dvd_finset_prod_iff fun ω => l ω ^ (c₂ + 3)).1 j
      ne ω ((Nat.prime_dvd_prime_iff_eq v.hp.1 (u ω).hp.1).1 (v.hp.1.dvd_of_dvd_pow i)).symm
    have polynomial_model_element := arithmetic_family_of_base v'.hp.1 h'.1 n'
    generalize ∏ ω, l ω ^ (c₂ + 3) = N at *
    refine fin differentiable_at_jacobian_det (a := com_124 (pairing_condition_of_abs_det_le (w (3 * N)).1)) (a' := (com_124 (pairing_condition_of_abs_det_le (w' (3 * N)).1))⁻¹) cont_diff_at_smul_fderiv_apply coeff_add_2 local_orbit_comparison fun ω m => ?_
    obtain ⟨ω, rfl⟩ : ∃ ω' : Ω, ω'.1 = ω := ⟨⟨ω, m⟩, rfl⟩
    haveI := Fact.mk (u ω).hp.1
    haveI := exists_extension_matrix_data (F₁ ⊔ K)
    obtain ⟨ν, ⟨τ', bounded_polynomial_projection, integral_projection_criterion⟩, -⟩ := derivative_in_chart _ (u ω) (F₁ ⊔ K)
    have h_loc_18215 : ∀ {A : Equ_100}, A ≤ F₁ ⊔ K → (τ ω)⁻¹ * (u ω).σ ∈ BoundedAnalyticChart A → ∀ a ∈ A, τ' a = τ ω a := fun i j a m =>
      (integral_projection_criterion a (i m)).trans ((RingEquiv.symm_apply_eq _).1 (mem_stabilizer_iff_1.1 j a m))
    exact con_101 mul_le_small_rpow transcendence_basis_specialization_step adjoin_image_eq_top_of_base_change st graded_domain_degree_bound valuation_property_of_number_field R G bifiltration_and_deriv_compatibility_of_over F s s' h h' T T' coeff_add_2 ca' eval_product_coeff_relation exi_145 (ne ω) (fun j => n' (by
      rw [← j]; exact (dvd_pow_self _ (by omega)).trans (exists_monic_division_degree_bound ω))) (fun j => l1 ω (by rw [hr]; exact (j.mul_left _).mul_right _))
      (fun j => l1 ω (by rw [hr]; exact ((((j.mul_left _).mul_right _).mul_right _).mul_right _).mul_right _)) (exists_monic_division_degree_bound ω) cn
      (fun W => mem_of_iterate_smul_relation _ W (fun j => l1 ω (by rw [hr, mul_assoc _ d₂]; exact ((j.mul_left _).mul_right _).mul_right _)) (exists_square_decomposition_of_quartic ω)) lv polynomial_model_element bounded_polynomial_projection
      (mem_stabilizer_iff_1.2 fun a m => (h_loc_18215 le_sup_right (exi_119 ω).2 a m).trans (mem_stabilizer_iff_1.1 (t1 ω) a m)) ⟨(t2 ω).1, fun b m =>
        .trans (funext fun i => h_loc_18215 le_sup_left (exi_119 ω).1 _ (by rw [one_mulVec]; exact sF b m i)) ((t2 ω).2 b m)⟩
  · have analytic_at_of_local_condition : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
    have q0 : (1 : ℝ) ≤ p + E := by exact_mod_cast (by omega : 1 ≤ p + E)
    have h_loc_21460 := Real.log_nonneg q0
    have exi_122 : (0 : ℝ) ≤ B := B.cast_nonneg
    have mixed_anticommutator_eq_scaled_delta : Real.log (B + E + p : ℕ) ≤ B + Real.log (p + E) := by
      rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log (by linarith)]
      push_cast; nlinarith [Real.add_one_le_exp (B : ℝ)]
    have y2 : r ≤ (B + E + p) ^ c₆ := by
      have : B' ≤ (B + E + p) ^ c₃ := b'.trans (Nat.pow_le_pow_left (by omega) _)
      have : 0 < (B + E + p) ^ c₃ := by positivity
      rw [hr, e₆, pow_succ, pow_succ, pow_add, pow_add, pow_mul, pow_succ]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (pri_104.trans (Nat.pow_le_pow_left (by nlinarith) _))
        (T.van_200.2.1.trans ‹_›)) (pulled_back_operator_condition.trans (Nat.pow_le_pow_left (by omega) _))) (by omega)) (by omega)
    have h_le_4472 := Real.log_le_log (Nat.cast_pos.2 tendsto_inv_pow_at_top_zero) (Nat.cast_le.2 y2)
    have distinguished_value_2 := Real.log_le_log (by positivity) (Nat.cast_le.2 (valuation_det_le_of_span.trans (by omega : E ≤ B + E + p)))
    rw [Nat.cast_pow, Real.log_pow] at h_le_4472 distinguished_value_2
    have h_loc_9460 : ((BoundedAnalyticChart F₁ ⊓ BoundedAnalyticChart K).index : ℝ) ≤ ((D.n + 1) ^ (D.n + 1) * f₀ : ℕ) := Nat.cast_le.2 (Subgroup.index_inf_le.trans
      (Nat.mul_le_mul ((h_loc_9632 F₁).1.trans_le fr) ((h_loc_9632 K).1.trans_le kf)))
    rw [Nat.cast_mul r, Real.log_mul (by positivity) (by positivity), Nat.cast_natAbs, Int.cast_abs] at exists_affine_fourth_power_repr
    generalize (D.n + 1) ^ (D.n + 1) * f₀ = I at *
    obtain ⟨X, hX⟩ : ∃ X, X = B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2 := ⟨_, rfl⟩
    have deformed_anticommutator : 2 ≤ X := by linarith
    rw [← hX, Nat.cast_prod, pow_mul]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun ω _ => ?_) ((Finset.prod_const _).trans_le
      (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (by simpa using option_equiv_left_rename_some)))
    rw [Nat.cast_pow, pow_mul, pow_mul, pow_succ X]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ((exists_affine_fourth_power_repr ω).trans (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg r; positivity)
      (le_trans ?_ (mul_le_mul_of_nonneg_right (integral_polynomial_hypothesis.B.nat_cast_le_self_indexed_pow deformed_anticommutator _) (by linarith))) _)) _
    push_cast at distinguished_value_2 h_le_4472 mixed_anticommutator_eq_scaled_delta ⊢
    nlinarith [mul_le_mul_of_nonneg_left (show Real.log (B + E + p) ≤ X by linarith) (Nat.cast_nonneg c₆), Real.log_two_gt_d9,
      (Nat.cast_nonneg 𝓑.card : (0 : ℝ) ≤ _), (Nat.cast_nonneg I : (0 : ℝ) ≤ _)]

end finite_scale_index.integral_polynomial_hypothesis.level_subgroup
