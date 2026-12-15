import P.MatrixBoundsOfEntrywiseApprox_M31625

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.fin_orthonormal_basis
open Matrix finite_scale_index.L finite_scale_index.E.comm_ring_condition Finset
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100)
open E (complex_linear_map_of_rational)
open indexed_polynomial_row (recursive_degree_bound_1 local_bracket_compatibility coordinate_lift_mul_vec map_aeval_eq_zero_of_ker_le)
open finitary_prime_condition (IntegralFieldRealization growth_subalgebra rational_transform_condition_1 admissible_polynomial_family_estimate exists_factorial_unit_threshold_of_std)
open finitary_prime_condition.Ab (lie_matrix_subgroup)
open A (recursive_bound_iff_norm_le norm_mul_vec_le_of_norm_le_one norm_add_le_of_ultrametric norm_sub_le_of_ultrametric exists_ball_differentiable_scaled_chart integral_automorphism_iff)
open level_subgroup (matrix_transform_complexity padic_norm_le_of_pow_dvd norm_and_inv_norm_le_one small_range_measure_transfer)

theorem mem_of_iterate_smul_relation (ta : root_coroot_compatibility_3) (exists_uniform_fixed_space_bounds : period_lattice_pairing_1) (permuted_coordinate_valuation_gap : bounded_padic_conjugation_separation) (transcendence_basis_specialization_step : frobenius_intertwining_matrix_criterion) (adjoin_image_eq_top_of_base_change : product_locus_dimension_bound_1) (st : algebraic_ratio_approximation) (S : DerivationEmbeddingInvariance) : continuous_measure_condition_2 S := fun uniform_bound_self_adjoint_integral_matrix ty D => by
  classical
  obtain ⟨c₁, ta⟩ := level_subgroup.tor ta D
  obtain ⟨c₂, exists_uniform_fixed_space_bounds⟩ := exists_uniform_fixed_space_bounds D
  obtain ⟨c₀, hc⟩ : ∃ c₀, c₀ = (2 * D.n + 3).factorial * (scaled_mul_mem_filtration D.L ℤ).det.natAbs := ⟨_, rfl⟩
  refine ⟨c₁ + (c₁ + 2) * c₂ + 1 + c₀ + 2 * D.n, fun k y R U t B _ G p v σ E x w 𝔱 δ₀ abs_sum_le_of_forall_le h => ?_⟩
  obtain ⟨-, N₀, z, f, d₁, n0, ta⟩ := ta h
  have nm := (level_subgroup.sup_chart_eq_and_ad_mem st G h).2 _ ((ta.ker _).1.2 (ad_mul_vec_self_1 _))
  obtain ⟨projection_eq_of_bracket_eq_zero, r₀, γ, c, e', δ, mk, h_loc_10834, exists_injective_matrix_extension⟩ := h
  rw [abs_sum_le_of_forall_le] at mk
  obtain ⟨d₂, d2, d3, exists_uniform_fixed_space_bounds⟩ := exists_uniform_fixed_space_bounds 𝔱 x _ z f d₁ h_loc_10834.tor.1 ta
  obtain ⟨N₁, n1, exi_145⟩ := G.eventually_common_zero_condition.2
  obtain ⟨tg, ce, -⟩ := st D U y G.eventually_common_zero_condition.1.1
  have weyl_element_anticommutes_cartan : ∀ M, Ari_100 p M → exists_factorial_unit_threshold_of_std (w M) ∈ lie_matrix_subgroup D := fun M q => ((canonical_heights D 3).2 _ (((canonical_heights D 3).1 _).1 (h_loc_10834.cyclotomic_exponents_compatible M q).1).1).2.2
  have h1 : ∀ M, Ari_100 p M → ∀ a ∈ map_aeval_eq_zero_of_ker_le D U, pairing_condition_of_abs_det_le (w M).1 *ᵥ a ∈ map_aeval_eq_zero_of_ker_le D U := fun M q => by
    rw [← ((adjoin_image_eq_top_of_base_change D).choose_spec y U t B G (ty D U y G.eventually_common_zero_condition.1).1).2.2.1]
    refine (Submodule.span_le (p := (D.aev_100 _).comap (pairing_condition_of_abs_det_le (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (exists_injective_matrix_extension.2.2.1 M q).2 a i, _, (exists_injective_matrix_extension.2.2.1 M q).2 b j, SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (weyl_element_anticommutes_cartan M q).1 a b⟩
  obtain ⟨𝒢, hG⟩ : ∃ 𝒢 : Submonoid (growth_subalgebra D.n), ∀ g, g ∈ 𝒢 ↔ g ∈ lie_matrix_subgroup D ∧ g.1 *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t :=
    ⟨⟨⟨{g | g ∈ lie_matrix_subgroup D ∧ g.1 *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t}, fun a b => ⟨mul_mem a.1 b.1, by rw [Units.val_mul, ← mulVec_mulVec, b.2, a.2]⟩⟩,
      one_mem _, one_mulVec _⟩, fun _ => Iff.rfl⟩
  obtain ⟨𝔅, hB⟩ : ∃ 𝔅 : Set IntegralFieldRealization, ∀ l, l ∈ 𝔅 ↔ ¬ l.1 ∣ d₁ * d₂ * N₁ * c₀ * p ∧ ∃ W, EventuallyRingHom p w W ∧
    ¬ CanonicalAnticommutationRelations (2 * D.n) (translated_coordinate_estimate l (map_aeval_eq_zero_of_ker_le D U)) ((translated_coordinate_estimate l 𝔱).map W.mulVecLin) (R.ϱ l σ) := ⟨_, fun _ => Iff.rfl⟩
  have exi_138 : ∀ l ∈ 𝔅, 2 * D.n + 3 < l.1 ∧ l.1 ≠ p := fun l m => ⟨not_le.1 fun a => ((hB l).1 m).1
    (((hc ▸ (l.2.dvd_factorial.2 a).mul_right _ : l.1 ∣ c₀).mul_left _).mul_right _), fun a => ((hB l).1 m).1 (a ▸ dvd_mul_left _ _)⟩
  have key : ∀ l ∈ 𝔅, ∀ M : ℕ, 0 < M → M.Coprime l → ∃ u : rational_transform_condition_1 D.n l, (rational_matrix_prime_condition u ∧ ∀ M : ℕ, 0 < M → M.Coprime l → ∃ α ∈ 𝒢, u⁻¹ * admissible_polynomial_family_estimate l α ∈ matrices_over_subring D.n l ∧
        ∀ l' : IntegralFieldRealization, l' ≠ l → admissible_polynomial_family_estimate l' α ∈ matrices_over_subring D.n l' ∧ ‖(admissible_polynomial_family_estimate l' α).1 - 1‖ ≤ ‖(M : ℚ_[l'])‖) ∧
      (∃ s ∈ lie_matrix_subgroup D, ∃ (q : ℕ) (A : _), (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ q.Coprime (l * M) ∧ polynomial_ideal_point_set_condition q s.1 ∧ (q : ℚ) • (s.1 - 1) = (M : ℚ) • pairing_condition_of_abs_det_le A ∧
        ¬ ‖(u⁻¹ * admissible_polynomial_family_estimate l s * u).1‖ ≤ 1) ∧ ∀ N, Ari_100 p N → l.1 ^ (2 * D.n) ∣ N →
      ‖u⁻¹.1 * ((admissible_polynomial_family_estimate l (exists_factorial_unit_threshold_of_std (w N)))⁻¹.1 * complex_linear_map_of_rational (pairing_condition_of_abs_det_le (γ N)) * (admissible_polynomial_family_estimate l (exists_factorial_unit_threshold_of_std (w N))).1) * u.1‖ ≤ 1 := fun l m M M0 scaled_observable_family => by
    obtain ⟨nd, W, tez_100, partial_derivative_relations⟩ := (hB l).1 m
    obtain ⟨W', h_loc_14471, twm_100, -, -, analytic_tensor_entry⟩ := transcendence_basis_specialization_step D _ _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ projection_eq_of_bracket_eq_zero mk h_loc_10834 l (exi_138 l m).2
    obtain rfl := tensor_coordinate_mul_vec_1 tez_100 h_loc_14471 v.hp.1 projection_eq_of_bracket_eq_zero (exi_138 l m).2
    have invariant_period_coefficient := level_subgroup.mem_of_rational_bound tez_100 v.hp.1 projection_eq_of_bracket_eq_zero (exi_138 l m).2 _ fun M q => level_subgroup.rational_map_mem_trace_span (h1 M q)
    simp only [hc, l.2.dvd_mul, not_or] at nd
    obtain ⟨s, q, A, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102, dominates_ackermann_of_graded_generators⟩ := exists_uniform_fixed_space_bounds l M nd.1.1.1.2 M0 scaled_observable_family
    obtain ⟨s, rfl⟩ := (isUnit_iff_isUnit_det s).2 determinant_product_equations_of_pos.2.1.isUnit
    have inv_seven_mem_valuation_subring := transfer_of_algebraic_independent_images.1 (mem_subring_matrices_of_not_dvd determinant_product_equations_of_pos (l.2.coprime_iff_not_dvd.1 (mul_vec_eq_zero_of_det_ne_zero.of_dvd_right (dvd_mul_right _ _)).symm))
    obtain ⟨π, pj⟩ := level_subgroup.weighted_derivative_sequence (l := l) tg.1.2.1 exi_145 nd.1.1.2
    obtain ⟨r1, r2⟩ := R.lim σ γ mk l
    obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := permuted_coordinate_valuation_gap _ D.L l ⟨_, D.mem⟩ (by have := (exi_138 l m).1; omega) (by
        rw [← map_scaled_matrix (Int.castRingHom ℚ_[l]), ← RingHom.map_det, eq_intCast]
        exact (Padic.norm_int_le_one _).antisymm (not_lt.1 fun a => nd.1.2.2 (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 a))))
      _ π _ (W⁻¹ * R.ϱ l σ * W) (admissible_polynomial_family_estimate l s).1 (level_subgroup.local_condition_of_not_dvd ta nd.1.1.1.1) pj (level_subgroup.lift_mem_spanning_field nm) (level_subgroup.mul_mem_matrix_set (level_subgroup.mul_mem_matrix_set (level_subgroup.inv_mem_matrix_set twm_100) r1) twm_100)
      (integral_automorphism_iff.2 ⟨parabolic_automorphism_map (Rat.castHom ℚ_[l]) s1.1, inv_seven_mem_valuation_subring.1, _, (admissible_polynomial_family_estimate l s).mul_inv, inv_seven_mem_valuation_subring.2⟩)
      (level_subgroup.kernel_generators_eq (l := l) ta ▸ level_subgroup.standard_parameter_product_le (S := LinearMap.eqLocus (mulVecLin _) .id ⊓ LinearMap.eqLocus (mulVecLin _) .id) fun b a =>
        ⟨show (W⁻¹ * R.ϱ l σ * W) *ᵥ coordinate_lift_mul_vec b = coordinate_lift_mul_vec b by rw [← mulVec_mulVec, ← mulVec_mulVec, analytic_tensor_entry b a, mulVec_mulVec, (small_range_measure_transfer twm_100.1.1).2, one_mulVec],
          (level_subgroup.coordinate_lift_mul_vec_comm _ b).trans (congrArg coordinate_lift_mul_vec (s2 b a))⟩) (level_subgroup.kernel_generators_eq (l := l) ta ▸ dominates_ackermann_of_graded_generators) fun a => partial_derivative_relations fun b q => by
        obtain ⟨⟨b, q'⟩, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (W.mulVecLin.restrict invariant_period_coefficient) from fun _ _ e =>
          Subtype.ext (mulVec_injective_iff_isUnit.2 twm_100.1.1 (congrArg Subtype.val e))) ⟨b, q⟩
        obtain rfl : W *ᵥ b = _ := congrArg Subtype.val e
        obtain ⟨b₀, evr_100, blm_100⟩ := a b q'
        refine ⟨W *ᵥ b₀, ⟨invariant_period_coefficient _ evr_100.1, _, level_subgroup.kernel_generators_eq (l := l) ta ▸ evr_100.2, rfl⟩, ?_⟩
        rw [← mulVec_sub]
        refine (norm_mul_vec_le_of_norm_le_one (norm_and_inv_norm_le_one twm_100).1 _).trans (blm_100.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (norm_mul_vec_le_of_norm_le_one (norm_and_inv_norm_le_one twm_100).2 _)) (by positivity)))
        rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, (small_range_measure_transfer twm_100.1.1).2, one_mulVec]
    obtain ⟨u, hu⟩ := determinant_product_equations_of_fintype.isUnit_exp
    simp only [← hu, ← coe_units_inv, recursive_bound_iff_norm_le zero_le_one, recursive_bound_iff_norm_le (pow_nonneg l.1.cast_nonneg D.n)] at unit_equation_ratio_height_le
    refine ⟨u, ⟨⟨unit_equation_ratio_height_le.1, unit_equation_ratio_height_le.2.1⟩, fun M M0 scaled_observable_family => ?_⟩, ⟨s, s1, q, A, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102, unit_equation_ratio_height_le.2.2.2⟩, fun N lv exists_monic_division_degree_bound => ?_⟩
    · have analytic_at_of_local_condition : (0 : ℝ) < l.1 ^ D.n := pow_pos (Nat.cast_pos.2 l.2.pos) _
      obtain ⟨α, ⟨a1, ⟨j, a2⟩, i, A', a3⟩, le_one_sub_inv_mul, -, iterate_two_pow_le_ack⟩ := uniform_bound_self_adjoint_integral_matrix D _ y l M Z tg M0 scaled_observable_family map_zeta_ratio_inv_action determinant_product_equations_of_fintype _ (inv_pos.2 analytic_at_of_local_condition)
      obtain ⟨α, rfl⟩ := (isUnit_iff_isUnit_det α).2 a2.2.1.isUnit
      have nd : ∀ l' : IntegralFieldRealization, l' ≠ l → ∀ j, ¬ l'.1 ∣ l.1 ^ j := fun l' a j b =>
        a (Subtype.ext ((Nat.prime_dvd_prime_iff_eq l'.2 l.2).1 (l'.2.dvd_of_dvd_pow b)))
      refine ⟨α, (hG α).2 ⟨a1, le_one_sub_inv_mul _ (ce ▸ G.block_perturbation_estimate.1.1)⟩, mab_100 ?_, fun l' a => ⟨mem_subring_matrices_of_not_dvd a2 (nd l' a j), quadratic_forms_eq_sum_embeddings (by rwa [Nat.cast_pow]) (nd l' a i)⟩⟩
      rw [Units.val_mul, ← u.inv_mul, ← mul_sub, hu]
      exact (norm_mul_le_of_le unit_equation_ratio_height_le.2.1 le_rfl).trans_lt ((lt_inv_mul_iff₀ analytic_at_of_local_condition).1 (by rw [mul_one]; exact (matrix_norm_lt_iff (inv_pos.2 analytic_at_of_local_condition)).2 iterate_two_pow_le_ack))
    · obtain ⟨ω, o⟩ : ∃ ω, ω = admissible_polynomial_family_estimate l (exists_factorial_unit_threshold_of_std (w N)) := ⟨_, rfl⟩
      have def_101 : ‖ω.1‖ ≤ 1 ∧ ‖ω⁻¹.1‖ ≤ 1 ∧ ‖W - ω.1‖ ≤ ‖(N : ℚ_[l])‖ := o ▸ ⟨matrix_transform_complexity _, matrix_transform_complexity _, (recursive_bound_iff_norm_le (norm_nonneg _)).1 (tez_100 N lv)⟩
      rw [← o, show ω⁻¹.1 * complex_linear_map_of_rational (pairing_condition_of_abs_det_le (γ N)) * ω.1 = W⁻¹ * R.ϱ l σ * W + ω⁻¹.1 * ((W - ω.1) * W⁻¹ * R.ϱ l σ * W - (R.ϱ l σ * (W - ω.1) +
        (R.ϱ l σ - complex_linear_map_of_rational (pairing_condition_of_abs_det_le (γ N))) * ω.1)) by
          simp only [sub_mul, mul_sub, mul_add, (small_range_measure_transfer twm_100.1.1).1, ← mul_assoc, Units.inv_mul, one_mul]; abel, mul_add, add_mul]
      exact norm_add_le_of_ultrametric unit_equation_ratio_height_le.2.2.1 (norm_conjugate_le ⟨unit_equation_ratio_height_le.1, unit_equation_ratio_height_le.2.1⟩ (((padic_value_prime_zpow def_101.2.1 _).trans (norm_sub_le_of_ultrametric ((galois_valuation_estimate (norm_and_inv_norm_le_one twm_100).1 _).trans ((galois_valuation_estimate (norm_and_inv_norm_le_one r1).1 _).trans
        ((galois_valuation_estimate (norm_and_inv_norm_le_one twm_100).2 _).trans def_101.2.2))) (norm_add_le_of_ultrametric ((padic_value_prime_zpow (norm_and_inv_norm_le_one r1).1 _).trans def_101.2.2) ((galois_valuation_estimate def_101.1 _).trans
          ((recursive_bound_iff_norm_le (norm_nonneg _)).1 (r2 N lv.1)))))).trans ((padic_norm_le_of_pow_dvd exists_monic_division_degree_bound).trans_eq (mul_one _).symm)))
  have lie_102 : ∀ T : Finset IntegralFieldRealization, ↑T ⊆ 𝔅 → 2 ^ T.card ≤ E := fun T hT => by
    choose! u u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero using fun l (m : l ∈ T) => key l (hT m) (3 * ∏ a ∈ T.erase l, a.1 ^ (2 * D.n + 1))
      (Nat.mul_pos three_pos (prod_pos fun a _ => pow_pos a.2.pos _)) (((Nat.coprime_primes Nat.prime_three l.2).2 (by
        have := (exi_138 l (hT m)).1; omega)).mul_left (eventually_distance_bound_of_rationality (notMem_erase l T) _))
    clear key
    obtain ⟨N, hN⟩ : ∃ N, N = 3 * ∏ a ∈ T, a.1 ^ D.n := ⟨_, rfl⟩
    have lv : Ari_100 p N := hN ▸ level_subgroup.arithmetic_family_of_base v.hp.1 projection_eq_of_bracket_eq_zero (v.hp.1.coprime_iff_not_dvd.1 (eventually_distance_bound_of_rationality (l := ⟨p, v.hp.1⟩) (fun a => (exi_138 _ (hT a)).2 rfl) _).symm)
    have h_loc_6489 : Ari_100 p (N ^ 2) := ⟨pow_pos lv.1 _, lv.2.1.pow two_ne_zero, lv.2.2.pow_left _⟩
    have integral_exponent_matrix : ∀ l ∈ T, l.1 ^ D.n ∣ N := fun l m => hN ▸ (dvd_prod_of_mem (fun a : IntegralFieldRealization => a.1 ^ D.n) m).mul_left _
    obtain ⟨g, g1, g2⟩ := flat_bound_of_surjective_tests 𝒢 u T u1
    obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Submonoid (growth_subalgebra D.n), ∀ s, s ∈ 𝒮 ↔ s ∈ lie_matrix_subgroup D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ polynomial_ideal_point_set_condition d s.1 :=
      ⟨⟨⟨{s | s ∈ lie_matrix_subgroup D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ polynomial_ideal_point_set_condition d s.1}, fun ⟨a, b, _, c, d⟩ ⟨a', b', _, c', d'⟩ =>
        ⟨mul_mem a a', fun x m => by rw [Units.val_mul, ← mulVec_mulVec, b' x m, b x m], _, c.mul_left c', ideal_point_mul_left_right d d'⟩⟩,
        one_mem _, fun _ _ => one_mulVec _, 1, N.coprime_one_left, one_pos, by simp, 1, 1, by simp [pairing_condition_of_abs_det_le], by simp [pairing_condition_of_abs_det_le]⟩, fun _ => Iff.rfl⟩
    have exi_136 := homogeneous_mem_span_of_degree_gt 𝒮 u T fun l m => by
      obtain ⟨s, s1, q, A, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102, dominates_ackermann_of_graded_generators⟩ := mem_subfield_of_algebraic_sequence l m
      have exists_monic_division_degree_bound : ∀ a ∈ T, a ≠ l → a.1 ^ (2 * D.n + 1) ∣ _ := fun a b c =>
        (dvd_prod_of_mem (fun a : IntegralFieldRealization => a.1 ^ (2 * D.n + 1)) (mem_erase.2 ⟨c, b⟩)).mul_left 3
      have cartier_operator_of_perfect_field : ∀ a ∈ T, q.Coprime a := fun a b => mul_vec_eq_zero_of_det_ne_zero.of_dvd_right ((eq_or_ne a l).elim (fun e => e ▸ dvd_mul_right _ _) fun c =>
        ((dvd_pow_self _ (by omega)).trans (exists_monic_division_degree_bound a b c)).mul_left _)
      exact ⟨s, (hS s).2 ⟨s1, s2, q, hN ▸ (mul_vec_eq_zero_of_det_ne_zero.of_dvd_right ((dvd_mul_right _ _).mul_left _)).mul_right
        (Nat.Coprime.prod_right fun a b => (cartier_operator_of_perfect_field a b).pow_right _), determinant_product_equations_of_pos⟩, dominates_ackermann_of_graded_generators, fun a b c =>
          conjugate_mem_integral_matrices (u1 a b).1 (exists_monic_division_degree_bound a b c) (quadratic_forms_eq_sum_embeddings det_102 (a.2.coprime_iff_not_dvd.1 (cartier_operator_of_perfect_field a b).symm))⟩
    clear mem_subfield_of_algebraic_sequence hB transcendence_basis_specialization_step exists_uniform_fixed_space_bounds ta adjoin_image_eq_top_of_base_change st permuted_coordinate_valuation_gap
    obtain ⟨ω, o⟩ : ∃ ω, ω = exists_factorial_unit_threshold_of_std (w (N ^ 2)) := ⟨_, rfl⟩
    have def_101 : ∀ l : IntegralFieldRealization, admissible_polynomial_family_estimate l ω ∈ matrices_over_subring D.n l := fun l => o ▸ transfer_of_algebraic_independent_images.2 ⟨matrix_transform_complexity _, matrix_transform_complexity _⟩
    have lift_compatibility_of_intertwining := (hG _).1 (mul_mem ((hG ω).2 (o ▸ ⟨weyl_element_anticommutes_cartan _ h_loc_6489, (funext fun i => ((Int.castRingHom ℚ).map_mulVec _ t i).symm).trans
      (congrArg prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (exists_injective_matrix_extension.2.2.1 _ h_loc_6489).1)⟩)) g1)
    have level_subgroup_of_matrix_and_polynomial : ∀ l : IntegralFieldRealization, ‖(N : ℚ_[l])‖ * ‖(admissible_polynomial_family_estimate l (ω * g)).1‖ ≤ 1 ∧ ‖(N : ℚ_[l])‖ * ‖(admissible_polynomial_family_estimate l (ω * g))⁻¹.1‖ ≤ 1 := fun l => by
      rw [map_mul]
      by_cases m : l ∈ T
      · have k : ∀ r : ℝ, 0 ≤ r → r ≤ l.1 ^ D.n → ‖(N : ℚ_[l])‖ * r ≤ 1 := fun r a b => (mul_le_mul (padic_norm_le_of_pow_dvd (integral_exponent_matrix l m)) b a (by positivity)).trans_eq (by
          rw [Padic.norm_p, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 l.2.ne_zero), one_pow])
        exact ⟨k _ (norm_nonneg _) (derivation_bound_of_galois (inv_mem (def_101 l)) (norm_le_of_mul_right_le (inv_mem ((g2 l).1 m)) (by simpa using (u1 l m).1.1))),
          k _ (norm_nonneg _) (norm_le_of_mul_right_le (def_101 l) (derivation_bound_of_galois ((g2 l).1 m) (by simpa only [_root_.mul_inv_rev, inv_mul_cancel_right, mul_inv_cancel_right] using (u1 l m).1.2)))⟩
      · exact (transfer_of_algebraic_independent_images.1 (mul_mem (def_101 l) ((g2 l).2 m))).imp (mul_le_one₀ (finitary_prime_condition.MatrixAction.factorial_exp_bound_le_log_sum N) (norm_nonneg _)) (mul_le_one₀ (finitary_prime_condition.MatrixAction.factorial_exp_bound_le_log_sum N) (norm_nonneg _))
    obtain ⟨A₁, e1⟩ := exists_integer_matrix_of_padic_bounds fun l => (padic_norm_nat_smul N (ω * g).1).trans_le (level_subgroup_of_matrix_and_polynomial l).1
    obtain ⟨A₂, e2⟩ := exists_integer_matrix_of_padic_bounds fun l => (padic_norm_nat_smul N (ω * g)⁻¹.1).trans_le (level_subgroup_of_matrix_and_polynomial l).2
    obtain ⟨A₃, spe_100⟩ := exists_integer_matrix_of_padic_bounds (X := (ω * g)⁻¹.1 * pairing_condition_of_abs_det_le (γ (N ^ 2)) * (ω * g).1) fun l => by
      rw [map_rational_conjugation, map_mul]
      by_cases m : l ∈ T
      · have := (galois_valuation_estimate (transfer_of_algebraic_independent_images.1 ((g2 l).1 m)).1 _).trans ((padic_value_prime_zpow (transfer_of_algebraic_independent_images.1 ((g2 l).1 m)).2 _).trans (triple_sub_one_mul_eq_zero l m _ h_loc_6489 (pow_mul' l.1 _ _ ▸ pow_dvd_pow_of_dvd (integral_exponent_matrix l m) 2)))
        simpa only [← o, _root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left] using this
      · have := transfer_of_algebraic_independent_images.1 (mul_mem (def_101 l) ((g2 l).2 m))
        exact (galois_valuation_estimate this.1 _).trans ((padic_value_prime_zpow this.2 _).trans (matrix_transform_complexity _))
    have := exists_injective_matrix_extension.2.2.2 N _ lv lift_compatibility_of_intertwining.1 lift_compatibility_of_intertwining.2 ⟨lv.1, (ω * g).det_ne_zero, A₁, A₂, e1, coe_units_inv (ω * g) ▸ e2⟩
      ⟨A₃, by rw [spe_100, ← mul_assoc, Units.mul_inv_cancel_left]⟩
    rw [← card_powerset, ← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
    refine le_trans (Set.encard_le_encard fun J m => ?_) ((Set.encard_image_le
      (fun Λ : Set (transform_compatible D.n ℚ) => T.filter fun l => ¬ ∀ B ∈ Λ, ‖(u l)⁻¹.1 * complex_linear_map_of_rational B‖ ≤ 1) _).trans this)
    obtain ⟨s, s1, s2⟩ := exi_136 J (mem_powerset.1 m)
    obtain ⟨mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, d, det_102, dominates_ackermann_of_graded_generators⟩ := (hS s).1 s1
    have finite_prime_condition_of_max_valuation_diff : s.1 * pairing_condition_of_abs_det_le (w (N ^ 2))⁻¹.1 * (ω * g).1 = (s * g).1 := congrArg Units.val (show s * (exists_factorial_unit_threshold_of_std (w (N ^ 2)))⁻¹ * (ω * g) = s * g by
      rw [← o, mul_assoc, inv_mul_cancel_left])
    have integral_polynomial_hypothesis_of_aux_conditions : ∀ l, (u l)⁻¹.1 * complex_linear_map_of_rational (s * g).1 = ((u l)⁻¹ * admissible_polynomial_family_estimate l s * u l * ((u l)⁻¹ * admissible_polynomial_family_estimate l g)).1 := fun l =>
      congrArg Units.val (show (u l)⁻¹ * admissible_polynomial_family_estimate l (s * g) = _ by simp [mul_assoc])
    refine ⟨_, ⟨s.1, d, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102, dominates_ackermann_of_graded_generators, rfl⟩, Finset.ext fun l => mem_filter.trans ⟨fun a => by_contra fun b => a.2 ?_, fun a =>
      ⟨mem_powerset.1 m a, fun b => (s2 l (mem_powerset.1 m a)).2 a (norm_le_of_mul_right_le ((g2 l).1 (mem_powerset.1 m a)) (integral_polynomial_hypothesis_of_aux_conditions l ▸ b _
        ⟨1, 1, N.coprime_one_left, by rw [finite_prime_condition_of_max_valuation_diff]; simp [pairing_condition_of_abs_det_le]⟩))⟩⟩⟩
    rintro X ⟨d', A, c, e⟩
    obtain n0 | n0 := D.n.eq_zero_or_pos
    · exact (padic_inv_norm_le_of_dvd zero_le_one).2 fun i => (n0 ▸ i).elim0
    have := (galois_valuation_estimate (matrix_transform_complexity A) _).trans (transfer_of_algebraic_independent_images.1 (mul_mem ((s2 l a.1).1 b) ((g2 l).1 a.1))).1
    rwa [← integral_polynomial_hypothesis_of_aux_conditions, mul_assoc, show complex_linear_map_of_rational _ * complex_linear_map_of_rational _ = _ from (map_mul (intermediate_field_of_polynomial_hypotheses ℚ_[l]) _ _).symm, ← finite_prime_condition_of_max_valuation_diff, ← e, Nat.cast_smul_eq_nsmul, map_nsmul, mul_smul_comm,
      ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul, level_subgroup.valuation_eq_one_of_not_dvd_2 (l.2.coprime_iff_not_dvd.1
        (c.of_dvd_right ((dvd_pow_self _ n0.ne').trans (integral_exponent_matrix l a.1))).symm), one_mul] at this
  have fin : 𝔅.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i E
    (lie_102 T a).not_gt (b ▸ Nat.lt_two_pow_self)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = B + E + 2 := ⟨_, rfl⟩
  have mixed_anticommutator_eq_scaled_delta : N₀ ≤ Y ^ c₁ := n0.trans (Nat.pow_le_pow_left (by omega) _)
  have y2 : N₀ + 2 ≤ Y ^ (c₁ + 2) := by
    have := Nat.mul_le_mul_left (Y ^ c₁) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 2)
    have := Nat.pow_pos (n := c₁) (show 0 < Y by omega)
    rw [pow_add]; omega
  refine ⟨d₁ * d₂ * N₁ * c₀, fin.toFinset.image (·.1), Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ta.van_200.1 d2) exi_145.1) (hc ▸ Nat.mul_pos
    (Nat.factorial_pos _) (Int.natAbs_pos.2 fun z => killing_det_ne_zero (R := ℚ) D.mem ((Int.cast_det (scaled_mul_mem_filtration D.L ℤ)).symm.trans (by rw [z, Int.cast_zero])))), ?_,
    (Nat.pow_le_pow_right two_pos card_image_le).trans (lie_102 _ fin.coe_toFinset.le), fun l _ W a b c x m => ?_⟩
  · rw [← hY, pow_add, pow_add, pow_add, pow_add, pow_mul, pow_one]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (ta.van_200.2.1.trans mixed_anticommutator_eq_scaled_delta) (d3.trans (Nat.pow_le_pow_left y2 _))) (by omega))
      (Nat.lt_pow_self (by omega)).le).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  · obtain ⟨x₀, p, q⟩ := not_not.1 (fun k => b (mem_image.2 ⟨⟨l, Fact.out⟩, fin.mem_toFinset.2 ((hB _).2 ⟨a, W, c, k⟩), rfl⟩)) x m
    exact ⟨x₀, p, q.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) (by omega)) (norm_nonneg _))⟩
end finite_scale_index.integral_polynomial_hypothesis.fin_orthonormal_basis
