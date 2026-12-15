import P.ExistsBoundedPowerMajorant_M99922
import P.ExistsEmbeddingTranscendentalImage_M45664

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.R
open Matrix Module NumberField finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.E SiegelGeometry.scalar_extension_condition_1
open multivariate_polynomial_analytic_hypothesis (Pad_200 Ari_100 SiegelGeneratorStep)
open scoped IntermediateField
theorem _root_.PolynomialMethods.number_field_polynomial_bound.theta_polynomial_criterion (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (lv : F.CanonicalHeights_1) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (c2 : F.card_common_zeros_le_of_not_dvd) (m0 : integer_exponent_data) (integral_base_of_positive_level : multivariate_polynomial_condition_29) (t1 : polynomial_family_property_1) (local_condition_of_not_dvd : polynomial_analyticity_condition_1)
    (tendsto_padic_of_pow_dvd_sub : polynomial_approximation_condition) (S : DerivationEmbeddingInvariance) : PolynomialMethods.number_field_polynomial_bound.modular_divisibility S := by
  rintro D U₀ D' h_arg_12012 valuation_filtration_piece n block_matrix_complexity_bound pre_100 definable_vector_combination minimal_engel_le_of_mem iso ⟨c, _, core⟩ ⟨coordinate_field_const, _, canonical_theta_relation⟩
  haveI : NumberField (⊥ : Equ_100) := ⟨⟩
  have : (NumberField.discr (⊥ : Equ_100)).natAbs ≤ valuation_filtration_piece := by
    rw [discr_eq_discr_of_algEquiv _ (IntermediateField.botEquiv ℚ ℂ), discr_rat]; exact le_trans (by decide) definable_vector_combination
  obtain ⟨c₁, _, evr_100⟩ := PolynomialMethods.number_field_polynomial_bound.exists_bounded_power_majorant_1 (f := fun W => (3 * (W + (NumberField.discr (⊥ : Equ_100)).natAbs)) ^ coordinate_field_const) (b := PolynomialMethods.A 5 valuation_filtration_piece)
    (by repeat' first | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply AlgebraicFunctions.weighted_norm_bound.add | apply AlgebraicFunctions.weighted_norm_bound.mul | apply AlgebraicFunctions.weighted_norm_bound.pow) (by beta_reduce; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  obtain ⟨c₂, _, blm_100⟩ := PolynomialMethods.number_field_polynomial_bound.exists_bounded_power_majorant_1 (f := fun W => (3 * ((W + W ^ c₁ + 2) ^ c + W * W ^ c₁ + W)) ^ coordinate_field_const) (b := PolynomialMethods.A 20 valuation_filtration_piece)
    (by repeat' first | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply AlgebraicFunctions.weighted_norm_bound.add | apply AlgebraicFunctions.weighted_norm_bound.mul | apply AlgebraicFunctions.weighted_norm_bound.pow) (by beta_reduce; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  obtain ⟨c₃, _, def_100⟩ := PolynomialMethods.number_field_polynomial_bound.exists_bounded_power_majorant_1 (f := fun W => (W + W ^ c₁ + W ^ c₂ + 2) ^ c + W ^ c₁ * W ^ c₂) (b := PolynomialMethods.A 30 valuation_filtration_piece)
    (by repeat' first | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply AlgebraicFunctions.weighted_norm_bound.add | apply AlgebraicFunctions.weighted_norm_bound.mul | apply AlgebraicFunctions.weighted_norm_bound.pow) (by beta_reduce; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  obtain ⟨c₄, _, par_102⟩ := PolynomialMethods.number_field_polynomial_bound.exists_bounded_power_majorant_1 (f := fun W => W ^ c₃ * (3 * W ^ c₃ + W) ^ c₃) (b := PolynomialMethods.A 40 valuation_filtration_piece)
    (by repeat' first | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply AlgebraicFunctions.weighted_norm_bound.add | apply AlgebraicFunctions.weighted_norm_bound.mul | apply AlgebraicFunctions.weighted_norm_bound.pow) (by beta_reduce; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  refine ⟨2 * c₄, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun y hy y' hy' k η U U' t B β e e' ψ ist_101 h1 ite_101 h2 gp ex exi_145 exists_ring_maps_with_nilpotent_images transcendence_basis_specialization_step => ?_⟩
  specialize canonical_theta_relation y hy y' hy' k η U U' t B β e e' ψ ist_101 h1 ite_101 h2 gp ex exi_145 exists_ring_maps_with_nilpotent_images transcendence_basis_specialization_step
  have x0 : ∀ W : ℕ, finrank ℚ k + η + B + 2 ≤ W → finrank ℚ k ≤ W ∧ B ≤ W ∧ 2 ≤ W ∧ η ≤ W := fun W w => by
    have := h1.1
    have : (0 : ℝ) ≤ B := B.cast_nonneg
    have : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
    exact ⟨Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith), Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith),
      Nat.cast_le.1 (show ((2 : ℕ) : ℝ) ≤ _ by push_cast; linarith), by linarith⟩
  have deformed_anticommutator : (2 : ℝ) ≤ finrank ℚ k + η + B + 2 := le_add_of_nonneg_left (by have := h1.1; positivity)
  beta_reduce at canonical_theta_relation ⊢
  generalize (finrank ℚ k + η + B + 2 : ℝ) = X at canonical_theta_relation x0 deformed_anticommutator
  have norm_sq_mul_pow_le_sum_of_squares : ∀ (d : ℤ) (r W W' a : ℕ), X ≤ W → W ≤ W' → d.natAbs ≤ W' → r ≤ W' →
      (a : ℝ) ≤ (X + Real.log |(d : ℝ)| + Real.log r) ^ coordinate_field_const → a ≤ (3 * W') ^ coordinate_field_const := fun d r W W' a tez_100 twm_100 analytic_tensor_entry invariant_period_coefficient h => by
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at h
    rw [← Nat.cast_le (α := ℝ)] at twm_100 analytic_tensor_entry invariant_period_coefficient ⊢
    have := Real.log_le_self (Nat.cast_nonneg d.natAbs)
    have := Real.log_le_self (Nat.cast_nonneg r)
    exact h.trans ((pow_le_pow_left₀ (by positivity) (by push_cast; linarith) coordinate_field_const).trans_eq (Nat.cast_pow _ _).symm)
  have fx : ∀ {z} {V : RootCorootAxioms D.n} {σ u}, (∀ a ∈ V, centralizes_rational_vector D z a) → (S.C D).GaloisLevelCompatibility σ z z u → admissible_matrix_sequence V u := fun h m N p a v i =>
    t1 D _ _ _ _ m a (h _ v) N i p
  have pair : ∀ W r : ℕ, X ≤ W → r ≤ W → 0 < r → 3 ∣ r → ∃ q N, q.Coprime r ∧ N + q ≤ W ^ c₃ ∧ chart_valuation_level_condition ψ q N := fun W r tez_100 twm_100 tendsto_inv_pow_at_top_zero add_le_mul_add_div => by
    obtain ⟨analytic_tensor_entry, invariant_period_coefficient, h_le_6298, exponent_table⟩ := x0 W tez_100
    obtain ⟨p, v, E₁, P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := canonical_theta_relation ⊥ r (by simp) tendsto_inv_pow_at_top_zero
    replace p2 := (norm_sq_mul_pow_le_sum_of_squares _ r W _ (p + E₁) tez_100 le_self_add le_add_self (twm_100.trans le_self_add) (by exact_mod_cast p2)).trans (evr_100 W h_le_6298)
    obtain ⟨K, _, shifted_commutator_sandwich_eq_zero, mul_106⟩ := core y y' U U' t W β e e' ψ P ⟨⟨gp.eventually_common_zero_condition.1, gp.eventually_common_zero_condition.2.imp fun _ u => ⟨u.1.trans invariant_period_coefficient, u.2⟩⟩, gp.block_perturbation_estimate.1,
      fun i => (gp.block_perturbation_estimate.2.1 i).trans (Int.ofNat_le.2 invariant_period_coefficient), gp.block_perturbation_estimate.2.2⟩ ex (exi_145.imp fun _ u => ⟨u.1.trans invariant_period_coefficient, u.2⟩) exists_ring_maps_with_nilpotent_images
    have c1 := v.hp.1.coprime_iff_not_dvd.2 p1
    obtain ⟨x, 𝔱, δ, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, -⟩ := projection_eq_of_bracket_eq_zero 3 ⟨three_pos, dvd_rfl, (c1.coprime_dvd_right add_le_mul_add_div).symm⟩
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := (mul_106 p E₁ x 𝔱 δ v.hp.1 bracket_quadratic_form_le definable_formula_exists_arrays eva_104).1.trans (Nat.pow_le_pow_left (show _ ≤ W + W ^ c₁ + 2 by omega) c)
    obtain ⟨p', v', E₂, P', transpose_mul_form_eq_form_mul, closed_pair_orbit_bound, mul_vec_mem⟩ := canonical_theta_relation K (r * p) (shifted_commutator_sandwich_eq_zero.trans n.le_succ) (Nat.mul_pos tendsto_inv_pow_at_top_zero v.hp.1.pos)
    replace closed_pair_orbit_bound := (norm_sq_mul_pow_le_sum_of_squares _ _ W _ (p' + E₂) tez_100 le_add_self (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.trans (le_self_add.trans le_self_add)) ((Nat.mul_le_mul twm_100
      (le_self_add.trans p2)).trans (le_add_self.trans le_self_add)) (by exact_mod_cast closed_pair_orbit_bound)).trans (blm_100 W h_le_6298)
    have curve_point_vanishing_of_fiber_hypotheses := c1.mul_left (v'.hp.1.coprime_iff_not_dvd.2 transpose_mul_form_eq_form_mul).coprime_mul_right_right
    have ne : p ≠ p' := fun e => transpose_mul_form_eq_form_mul (e ▸ dvd_mul_left p r)
    have padic_value_prime_zpow := isLeast_csInf (s := {N | chart_valuation_level_condition ψ (p * p') N}) (exists_local_bound_of_lie_factor_iso lie_normalizer_reduction_1 gp.eventually_common_zero_condition.1.1 ex.1 exists_ring_maps_with_nilpotent_images _)
    generalize sInf {N | chart_valuation_level_condition ψ (p * p') N} = N at padic_value_prime_zpow
    obtain ⟨M₀, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := exists_coprime_common_cube_multiple (curve_point_vanishing_of_fiber_hypotheses.coprime_dvd_right add_le_mul_add_div) (N ^ c)
    obtain ⟨x, 𝔱, δ, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, -, definable_exists_finite_coefficient_data, -⟩ := projection_eq_of_bracket_eq_zero M₀ ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply.coprime_mul_right_right⟩
    obtain ⟨x', h_arg_1795, δ', -, normal_level_polynomial_bound, definable_determinant_product_equations, h_loc_15742, -, definable_exists_det_product⟩ := mul_vec_mem M₀ ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply.coprime_mul_left_right⟩
    replace definable_formula_exists_arrays := definable_formula_exists_arrays.le (E' := E₁ + E₂) le_self_add
    replace normal_level_polynomial_bound := normal_level_polynomial_bound.le (E' := E₁ + E₂) le_add_self
    refine ⟨p * p', N, curve_point_vanishing_of_fiber_hypotheses, le_trans (Nat.add_le_add ?_ (Nat.mul_le_mul (le_self_add.trans p2) (le_self_add.trans closed_pair_orbit_bound))) (def_100 W h_le_6298), padic_value_prime_zpow.1⟩
    obtain h | ⟨D₁, Γ, M, A, 𝒢, Y, d, R, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups, continuous_polynomial_of_lie_reduction, matrix_bound_of_auxiliary_estimates, local_valuation_bound_holds_2⟩ := (mul_106 p _ x 𝔱 δ v.hp.1 bracket_quadratic_form_le definable_formula_exists_arrays
      (eva_104.imp fun _ u => ⟨u.1.trans le_self_add, u.2⟩)).2 p' x' h_arg_1795 δ' N v'.hp.1 ne (curve_point_vanishing_of_fiber_hypotheses.coprime_dvd_right add_le_mul_add_div) normal_level_polynomial_bound
        (definable_determinant_product_equations.imp fun _ u => ⟨u.1.trans le_add_self, u.2⟩) h_loc_15742 padic_value_prime_zpow
    · exact h.trans (Nat.pow_le_pow_left (by omega) c)
    have mixed_anticommutator_eq_scaled_delta : ∀ a i, a ≤ Y ^ i → i ≤ 2 * pre_100 + 4 → (a : ℝ) ≤ Y ^ (2 * pre_100 + 4) := fun a i u w => by
      exact_mod_cast u.trans (Nat.pow_le_pow_right (by omega) w)
    have sp : ∀ {x h_arg_2064 δ}, Gal_100 D y U t (E₁ + E₂) x h_arg_2064 δ → h_arg_2064 = 𝔱 ∨ h_arg_2064 = h_arg_1795 → ∃ k' : Equ_100, FiniteDimensional ℚ k' ∧
        finrank ℚ k' ≤ Y ^ (pre_100 + 1) ∧ ∀ k'' : Equ_100, FiniteDimensional ℚ k'' → k' ≤ k'' → (finrank ℚ k'' : ℝ) ≤ Y ^ (2 * pre_100 + 4) →
          CentralFixedElement S M 𝒢 k'' (Y ^ (2 * pre_100 + 4)) x := fun T o => by
      obtain ⟨N', n1, power_growth_estimate_of_le_pow⟩ := T.reg.2.1
      obtain ⟨k₁, a1, a2, a3⟩ := iso _ _ N' T.reg.1 power_growth_estimate_of_le_pow T.tor.1.1 (T.symplectic_similitude_product_transport polynomial_continuity_2)
      have le_one_sub_inv_mul := Nat.pow_le_pow_left (show N' + 2 ≤ Y by omega) pre_100
      obtain ⟨k', iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7⟩ := minimal_prime_eq_ker_aeval S f1 lv c2 m0 integral_base_of_positive_level tendsto_padic_of_pow_dvd_sub a1 a3 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => local_valuation_bound_holds_2 _ ρ (fun _ _ => 0) r
        (o.elim (fun e => .inl fun g => e ▸ fx (centralizes_of_mem_fixed_subspace T.tor.2.1 T.tor.1.2.2) (m g))
          fun e => .inr (.inl fun g => e ▸ fx (centralizes_of_mem_fixed_subspace T.tor.2.1 T.tor.1.2.2) (m g)))
      exact ⟨k', iterate_two_pow_le_ack, iterate_ack_le_higher_ack.trans (Nat.mul_le_mul_right Y (a2.trans le_one_sub_inv_mul)), fun k'' f l =>
        a7 k'' _ f l (by exact_mod_cast mixed_anticommutator_eq_scaled_delta _ _ le_one_sub_inv_mul (by omega))⟩
    obtain ⟨k₁, _, a1, a2⟩ := sp definable_formula_exists_arrays (.inl rfl)
    obtain ⟨k₂, _, a3, le_one_sub_inv_mul⟩ := sp normal_level_polynomial_bound (.inr rfl)
    obtain ⟨ρ', m', r'⟩ := rep c2 m0 integral_base_of_positive_level tendsto_padic_of_pow_dvd_sub ite_101
    obtain ⟨k₃, _, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := minimal_prime_eq_ker_aeval S f1 lv c2 m0 integral_base_of_positive_level tendsto_padic_of_pow_dvd_sub ist_101 h1 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => local_valuation_bound_holds_2 _ ρ ρ' r (.inr (.inr ⟨r', fun g =>
      ⟨local_condition_of_not_dvd D _ _ _ _ U (m g) gp.eventually_common_zero_condition.1.1, fx (fun a u => gp.block_perturbation_estimate.1.2 a u.1 ((ad_mul_vec_eq_neg_swap _ _).trans (neg_eq_zero.2 u.2))) (m g),
        transcendence_basis_specialization_step _ _ _ (mem_stabilizer_iff_1.1 g.2) (m g) (m' g)⟩⟩))
    have a7 := mixed_anticommutator_eq_scaled_delta _ _ ((IntermediateField.finrank_sup_le (k₁ ⊔ k₂) k₃).trans ((Nat.mul_le_mul ((IntermediateField.finrank_sup_le
      k₁ k₂).trans (Nat.mul_le_mul a1 a3)) (iterate_two_pow_le_ack.trans (Nat.mul_le_mul_right Y (show _ ≤ Y by omega)))).trans_eq (by ring))) le_rfl
    have iterate_ack_six_le_ack_eight := mixed_anticommutator_eq_scaled_delta Y 1 (pow_one Y).ge (by omega)
    have hierarchy_le_of_domain_vector := number_field_polynomial_data_2 M level_subgroup_of_matrix_and_polynomial g1.2.2.1.1 lift_compatibility_of_intertwining
    obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector, ι, Y', trace_matrix_mul_vec_eq_zero, measure_bound_at_eight, measure_condition_nine⟩ := g1
    have := minimal_engel_le_of_mem D₁ _ Γ M A 𝒢 (k₁ ⊔ k₂ ⊔ k₃) x y x' p p' v v' _ Y d R ⟨f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine.trans iterate_ack_six_le_ack_eight, bracket_eq_zero_of_fixed.trans iterate_ack_six_le_ack_eight, bracket_map_of_fixed_vector.trans iterate_ack_six_le_ack_eight, ι, Y', trace_matrix_mul_vec_eq_zero,
      measure_bound_at_eight.trans iterate_ack_six_le_ack_eight, measure_condition_nine⟩ g2 (a2 _ inferInstance (le_sup_left.trans le_sup_left) a7) (iterate_ack_le_higher_ack _ _ inferInstance le_sup_right
        (exponent_table.trans (mixed_anticommutator_eq_scaled_delta W 1 (by rw [pow_one]; omega) (by omega))) a7) (le_one_sub_inv_mul _ inferInstance (le_sup_right.trans le_sup_left) a7) ne lift_compatibility_of_intertwining
      (by exact_mod_cast mixed_anticommutator_eq_scaled_delta (E₁ + E₂ + Y + p + p') 2 (by nlinarith) (by omega)) (witt_level_representation_bound definable_exists_finite_coefficient_data le_self_add hierarchy_le_of_domain_vector)
      (witt_level_representation_bound definable_exists_det_product le_add_self hierarchy_le_of_domain_vector) continuous_polynomial_of_lie_reduction matrix_bound_of_auxiliary_estimates
    rw [← pow_mul] at this
    exact absurd (by exact_mod_cast this) determinant_bounds_of_local_subgroups.not_ge
  obtain ⟨W, tez_100, twm_100, analytic_tensor_entry⟩ : ∃ W : ℕ, X ≤ W ∧ 3 ≤ W ∧ W ≤ X ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans deformed_anticommutator)
    have := Nat.le_ceil X
    exact ⟨⌈X⌉₊ + 1, by push_cast; linarith, Nat.succ_le_succ (Nat.cast_le.1 (deformed_anticommutator.trans this :)), by push_cast; nlinarith⟩
  obtain ⟨q, N, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, j, definable_exists_finite_coefficient_data⟩ := pair W 3 tez_100 twm_100 three_pos dvd_rfl
  obtain ⟨q', N', normal_level_polynomial_bound, definable_determinant_product_equations, h_loc_15742, j', definable_exists_det_product⟩ := pair (3 * W ^ c₃ + W) (3 * q) (tez_100.trans (Nat.cast_le.2 le_add_self)) (by omega)
    (Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun e => by simp [e] at bracket_quadratic_form_le)) (dvd_mul_right _ _)
  obtain ⟨a, b, h⟩ := Nat.Coprime.cast (R := ℤ) (normal_level_polynomial_bound.coprime_mul_left_right.pow j' j)
  refine ⟨N * N', ⟨Nat.mul_pos eva_104 h_loc_15742, 0, fun i l => ?_⟩, ?_⟩
  · convert ((definable_exists_det_product i l).smul (a * N)).add ((definable_exists_finite_coefficient_data i l).smul (b * N')) using 1
    have := congrArg (Int.cast (R := ℂ)) h
    simp only [Matrix.smul_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast at this ⊢
    linear_combination -(N * N' * ψ i l) * this
  · rw [pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ W.cast_nonneg analytic_tensor_entry c₄)
    exact_mod_cast (Nat.mul_le_mul (le_self_add.trans definable_formula_exists_arrays) (le_self_add.trans definable_determinant_product_equations)).trans (par_102 W (by omega))
end finite_scale_index.indexed_polynomial_row.R
