import P.SubmoduleConditionOfDegree_M23574
import P.ExistsPositiveTraceRatio_M89270
import P.DeterminantProductEquationsOfFintype_M59801
import P.ExistsUniformPeriodMatrixBound_M50383
import P.PadicComplexValuationPartialDeriv_M03807
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.T.H
open Matrix Complex SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties SiegelGeometry.finite_place_chordal_distance_properties.T IntermediateField
theorem integral_submodule_of_degree_bound (base : PolynomialMethods.FiniteVariableFamily.absolute_value_hypothesis) (pow_100 : PolynomialMethods.FiniteVariableFamily.valuation_reduction_principle) (g1 : unlikely_intersection_height_bound_2) (ht : PolynomialMethods.FiniteVariableFamily.weighted_degree_sequence_condition) : smooth_action_condition_1.polynomial_composition_condition_1 := fun g => by
  obtain ⟨c, hc, pow_100⟩ := pow_100 g
  obtain ⟨M₀, m0, bs⟩ := base g c hc
  obtain ⟨M₁, m1, ht⟩ := ht g
  obtain ⟨M₂, dot_product_singleton_words, g1⟩ := g1 g
  obtain ⟨C, en⟩ := exists_uniform_period_matrix_bound g hc
  obtain ⟨κ, cs⟩ := weighted_irreducibility_bound_1 base g hc
  refine ⟨M₀ * M₁, by positivity, fun M hM hd => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := bs M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₁, ht⟩ := ht M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨C', integral_base_of_positive_level⟩ := PolynomialMethods.FiniteVariableFamily.SiegelIntegrality.integral_base_of_positive_level nondegenerate_matrix_conditions_hold (finite_bound_of_coefficient_norm coefficient_norm_estimate base (is_term_conditional_prod coefficient_norm_estimate)) (MatrixSubmoduleGeometry.coordinate_reduction_hom MatrixSubmoduleGeometry.exists_box_divisor_of_rational_span) g M c 𝒯 b hM
  have sum_imaginary_smul_eq : IsIntegral ℚ _ := ((exponential_is_primitive_root hM).isIntegral (by positivity)).tower_top
  have exists_residue_unit_generator := PolynomialMethods.FiniteVariableFamily.EtaleSolution.transfer_definable_iff_from_distinguished_model (PolynomialMethods.FiniteVariableFamily.SiegelIntegrality.exists_unique_controlled_labelling (exponential_is_primitive_root hM) (by positivity))
  have := adjoin.finiteDimensional sum_imaginary_smul_eq
  refine ⟨(Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ) + 2) * c₁ +
    (Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ)),
    fun τ hτ N U hU hs => ?_⟩
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ ((fun A : upper_half_plane_relation g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)
  choose V v1 v2 using f1
  have hm := (Submodule.span ℝ ((fun A : upper_half_plane_relation g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)).finrank_le
  rw [← f2, ← funext v2] at hs
  clear v2 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ ((fun A : upper_half_plane_relation g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)) = m at hm V v1 hs
  have p : ModularBranchData N τ V := ⟨hτ, fun k => ⟨show _ = _ from to_real_of_int (V k) ▸ (hU _ (v1 k)).2.1, (hU _ (v1 k)).2.2⟩, fun A hA =>
    (Commute.span_left (by
      rintro _ ⟨k, rfl⟩
      rw [to_real_of_int]
      exact (real_matrix_of_int_mul_3 _ _).symm.trans ((congrArg real_matrix_of_int (hA k).symm).trans (real_matrix_of_int_mul_3 _ _))) _ hs).eq⟩
  have valuation_nat_eq_one_of_comap_eq : ∀ k l, V k * V l = V l * V k := fun k l => (hU _ (v1 k)).1 _ (v1 l)
  obtain ⟨S, s1, s2⟩ := T.count_1 (ι := Fin m × power_series_order_ideal g × power_series_order_ideal g) (C * (N + 1))
    (fun d (σ : WittCoordinateLift g) => ModularBranchData N σ fun k => Matrix.of fun i j => d (k, i, j)) fun d p q hp hq => hq.paired_splitting_comparison hp
  obtain ⟨k₁, shifted_commutator_sandwich_eq_zero, mul_106⟩ := integral_base_of_positive_level τ _ S this (mem_adjoin_simple_self _ _) fun σ _ => by
    obtain ⟨τ', u, mk, -⟩ := g1 M₂ dot_product_singleton_words dvd_rfl σ τ hτ
    obtain ⟨γ, r⟩ := pow_100 τ' mk.tgt
    obtain ⟨u', -, exists_uniform_adjoint_residual_bound⟩ := (number_field_prime_condition_16.differential_property_of_coeff_norm coefficient_norm_estimate g σ τ τ' u mk).1
    obtain ⟨V', p'⟩ := p.trdeg_of_independent_coordinate_polynomials mk.tgt exists_uniform_adjoint_residual_bound (fun n hn => (mk.mul n hn).imp fun _ h => h.2) fun φ => T.matrix_relation_of_modular_compatibility (number_field_prime_condition_16.differential_property_of_coeff_norm coefficient_norm_estimate) mk
    obtain ⟨V'', p''⟩ := p'.trdeg_of_independent_coordinate_polynomials r.1 (fun n _ => (symplectic_congruences γ n).1) (fun n _ => ⟨1, (symplectic_congruences γ n).2.1⟩) fun φ h =>
      ⟨_, exists_alg_equiv_of_fixed_values γ mk.tgt h, fun n _ => (symplectic_congruences γ n).2.2 φ⟩
    exact ⟨τ', u, γ, mk, s2 (fun q => V'' q.1 q.2.1 q.2.2) _ (fun q => en _ _ N r (p''.en _).1 (p''.en _).2 _ _) p''⟩
  obtain ⟨γ, r⟩ := pow_100 τ hτ
  obtain ⟨N', n1, power_growth_estimate_of_le_pow⟩ := cs _ m (fun k => γ.1 * V k * γ⁻¹.1) N r (fun k => ⟨exists_alg_equiv_of_fixed_values γ hτ (p.en k).1, le_of_eq_of_le (by
      rw [descent_eq_neg_trace, descent_eq_neg_trace, exists_ring_hom_extension_of_integral_injective fun n _ => congruent_at_prime_intertwine (symplectic_congruences γ n).2.1 (symplectic_congruences γ n).1 ((symplectic_congruences γ n).2.2 _) ((symplectic_congruences γ n).2.2 _)]) (p.en k).2⟩)
    (fun k l => by
      linear_combination (norm := noncomm_ring) γ.1 * (V k * T.inverse_product_iterate_bound γ * V l - V l * T.inverse_product_iterate_bound γ * V k + valuation_nat_eq_one_of_comap_eq k l) * γ⁻¹.1) (by
      rw [T.symplectic_action_mem_and_intertwine nondegenerate_matrix_conditions_hold γ hτ]
      refine Submodule.mem_comap (f := LinearMap.mulRight ℝ (real_matrix_of_int γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (real_matrix_of_int γ.1)).1
        (Submodule.span_le.2 ?_ hs)
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, (real_matrix_of_int_mul_3 _ _).trans (congrArg (· * _) (real_matrix_of_int_mul_3 _ _))⟩)
  replace n1 := (level_subgroup_of_matrix_and_polynomial nondegenerate_matrix_conditions_hold continuous_polynomial_condition_holds_1 g γ⁻¹ _).1 _ n1
  obtain ⟨l1, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr⟩ := nondegenerate_matrix_conditions_hold g
  rw [l1, l1, ← ((exists_affine_fourth_power_repr _ (exists_square_decomposition_of_quartic γ).1).2 τ hτ).2.2 _ (exists_square_decomposition_of_quartic γ⁻¹).1, ← T.germ_value_mul, T.inverse_product_iterate_bound, extension_map_one, (exi_119 τ).1] at n1
  obtain ⟨-, s, s0, hs⟩ | ⟨𝔫, X, x0, x1, deformed_anticommutator, -⟩ := ht τ k₁ N' shifted_commutator_sandwich_eq_zero n1
  · refine ⟨Function.ne_iff.2 (exists_evaluation_ne_zero_1 b hτ), s, s0, fun i => ?_⟩
    have is_compatible_lie_extension : (0 : ℝ) ≤ N := N.cast_nonneg
    have deformed_anticommutator : (2 : ℝ) ≤ N + 2 := by linarith
    have eta_100 : 0 ≤ Real.log (3 * N') := by exact_mod_cast Real.log_natCast_nonneg (3 * N')
    have y2 : Real.log (3 * N') ≤ 3 * (N + 2) ^ κ := (Real.log_le_self (by positivity)).trans (by linarith)
    have x1 := one_le_two.trans deformed_anticommutator
    suffices h : (Module.finrank ℚ k₁ : ℝ) * (3 * (N + 2) ^ κ) ≤ (N + 2) ^ (Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ)) from
      smooth_action_condition_1.P.finrank_adjoin_le_card_of_galois_labels (i := shifted_commutator_sandwich_eq_zero.2.1) (W.IntegralLinearIndependence.mono (hs i).2 ((T.up deformed_anticommutator (by positivity) ((mul_le_mul_of_nonneg_left y2 (Nat.cast_nonneg _)).trans h) _).trans
        (pow_le_pow_right₀ x1 le_self_add))) (hs i).1 (((le_mul_of_one_le_right (Nat.cast_nonneg _) (by
          linarith [one_le_pow₀ (n := κ) x1])).trans h).trans ((pow_le_pow_right₀ x1 le_add_self).trans
            ((smooth_action_condition_1.exists_separating_vanishing_polynomial _).trans (sub_le_self _ zero_le_one))))
    refine le_trans ?_ (map_pow_and_aeval_of_map_mul_right _ _ deformed_anticommutator)
    have mixed_anticommutator_eq_scaled_delta : (S.card : ℝ) ≤ (N + 2) ^ ((2 * C + 1 + 1) * (g + g) ^ 4) := by
      have : S.card ≤ ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4 := s1.trans ((Nat.pow_le_pow_left (by nlinarith) _).trans
        (Nat.pow_le_pow_right (by positivity) (by
          simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hm ⊢
          nlinarith [Nat.mul_le_mul_right ((g + g) * (g + g)) hm])))
      rw [pow_mul]
      exact le_trans (by exact_mod_cast this) (pow_le_pow_left₀ (by positivity) (map_pow_and_aeval_of_map_mul_right (2 * C + 1) 1 deformed_anticommutator) _)
    refine (mul_le_mul (Nat.cast_le.2 mul_106) le_rfl (by positivity) (by positivity)).trans ?_
    rw [pow_add]
    push_cast
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mixed_anticommutator_eq_scaled_delta C'.cast_nonneg)
      (Nat.cast_nonneg _)) (by positivity)) (by ring)
  · obtain ⟨𝔞, -, a2, a3⟩ := abel valuation_nat_eq_one_of_comap_eq hs
    have le := deformed_anticommutator.trans (((exponential_coordinate_list_holds g).2.2.2.2 τ hτ).2 𝔞 a2)
    refine absurd (eq_bot_iff.2 fun A hA => Submodule.span_le (p := ⊥).2 ?_ (x1 hA)) x0
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact a3 x (le hx) y (le hy)
end finite_scale_index.polynomial_differentiation_condition_1.T.H
