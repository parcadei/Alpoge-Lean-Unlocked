import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply incidence_update FilteredValuationUnit)

namespace prime_decomposition_condition
variable {A : MaskedCoefficientBounds} {n : ℕ} {L : ArithmeticScaleData A n}

private theorem two_le_rho (h : L.ScaleSeparationBounds) : 2 ≤ L.ρ := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.hundred_le_u_of_scale_separation.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h_loc_102 : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  exact_mod_cast h_loc_102.trans hρ

private theorem two_le_epsilon_div_ten (h : L.ScaleSeparationBounds) : 2 ≤ L.ε / 10 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.hundred_le_u_of_scale_separation.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h5 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  have h_loc_10886 : (20 : ℝ) ≤ (L.U : ℝ) ^ 25 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have key : 20 * (L.U : ℝ) ^ 5 ≤ L.S.lam := by
    calc 20 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 := by gcongr
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := hl
  rw [ArithmeticScaleData.ε, div_div, le_div_iff₀ (by positivity)]
  linarith

private theorem scale_error_le_epsilon_div_hundred (h : L.ScaleSeparationBounds) {G : ℝ} (hG : G ≤ n * L.S.κ * (L.U : ℝ) ^ 2) :
    2 * G / ((L.ρ - 1 : ℕ) : ℝ) ≤ L.ε / 100 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.hundred_le_u_of_scale_separation.1
  have hn : (n : ℝ) ≤ L.U / 10 := by
    have : ((10 * n : ℕ) : ℝ) ≤ L.U := by exact_mod_cast h.hundred_le_u_of_scale_separation.2.2
    push_cast at this
    linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := h.lam.2.2
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h_loc_9606 : (0 : ℝ) < L.S.lam := lt_of_lt_of_le (by positivity) hl
  have two := two_le_rho h
  have hc : ((L.ρ - 1 : ℕ) : ℝ) = (L.ρ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  have h_loc_102 : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have cpos : (0 : ℝ) < ((L.ρ - 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ L.ρ := by exact_mod_cast two
    rw [hc]; linarith
  have continuous_local_contribution : (L.U : ℝ) ^ 9 * L.S.lam / 2 ≤ ((L.ρ - 1 : ℕ) : ℝ) := by rw [hc]; linarith
  have h_loc_20248 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  rw [div_le_iff₀ cpos]
  calc 2 * G ≤ 2 * ((L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) * (L.U : ℝ) ^ 2) := by
        have := L.S.parameter_nonneg_4
        have : (n : ℝ) * L.S.κ ≤ (L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) :=
          mul_le_mul hn hκ this (by positivity)
        nlinarith [sq_nonneg (L.U : ℝ)]
    _ = 2 / 25 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 3 := by ring
    _ ≤ (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 4 / 200 := by
        have : 2 / 25 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 4 / 200 := by
          have : 0 ≤ (L.U : ℝ) ^ 3 := by positivity
          nlinarith
        nlinarith [sq_nonneg (L.S.lam : ℝ)]
    _ = L.ε / 100 * ((L.U : ℝ) ^ 9 * L.S.lam / 2) := by
        rw [ArithmeticScaleData.ε]; field_simp; ring
    _ ≤ L.ε / 100 * ((L.ρ - 1 : ℕ) : ℝ) := by
        have : 0 ≤ L.ε / 100 := by rw [ArithmeticScaleData.ε]; positivity
        gcongr
end prime_decomposition_condition

open prime_decomposition_condition in
theorem finite_arithmetic_bound_1 : disjoint_blocks_core_extension_condition := by
  intro h_loc_21951 h_loc_12706 h_arg_10365 h_le_3460 A n L h 𝒜 σ _ _ _ _ 𝒜' _ _ Z Z' φ w w' a y g k D e m hk exists_map_of_commuting_action hD
    rep pro_100 loc off gram_form_eq_sum card sum
  set c : ℝ≥0 := ((L.ρ - 1 : ℕ) : ℝ≥0) with h_arg_12545
  have two := two_le_rho h
  have cpos : 0 < c := by rw [h_arg_12545]; exact_mod_cast (by omega : 0 < L.ρ - 1)
  have f1 : A.type_a_weight_parity_condition (k⁻¹ • y) := exists_map_of_commuting_action.smul k⁻¹
  obtain ⟨y₃, f₃, h_arg_8350, D₃, d₃⟩ :=
    A.exists_scaled_filtration_approximation_1 (f1.prime_weight_bound_of_uniform_estimate c) (Mri_100.bounded_filtration_truncate (k⁻¹ • y) c) 1
  have scaled_pair_sum : weighted_atlas_transform.is_bounded_integral_filtration y₃ L.ρ := by
    have e1 : ⌈((1 : ℝ≥0) : ℝ) * (c : ℝ)⌉₊ + 1 = L.ρ := by
      rw [NNReal.coe_one, one_mul, h_arg_12545, NNReal.coe_natCast, Nat.ceil_natCast]
      omega
    rwa [e1] at h_arg_8350
  have hD1 : A.D (k⁻¹ • y) ≤ D := by
    have e1 := A.density_shift_smul k⁻¹ 0 y
    rw [Mri_100.scalar_action_zero] at e1
    rw [e1, NNReal.coe_inv]
    calc (k : ℝ)⁻¹ * A.D y ≤ (k : ℝ)⁻¹ * (k * D) := by gcongr
      _ = D := by field_simp
  refine ⟨g • y₃, ⟨f₃.aeval_preserves_congruence g, RealScaleEstimates.bounded_filtration_permute scaled_pair_sum g, ?_⟩, ?_⟩
  · change A.D (A.toNormalizedMeasureAction.aeval_preserves_congruence g y₃) ≤ D
    rw [A.degree_invariant_of_weight_parity g f₃]
    calc A.D y₃ ≤ (1 : ℝ≥0) * A.D ((k⁻¹ • y).prime_weight_bound_of_uniform_estimate c) := D₃
      _ ≤ A.D (k⁻¹ • y) := by rw [NNReal.coe_one, one_mul]; exact A.level_bound_antitone f1 c
      _ ≤ D := hD1
  refine (h_loc_21951 L.S).mono rep le_rfl fun P hP hR => ?_
  have hπ : 0 < L.π := h.analytic_component_size.1
  have hπ' : L.π ≤ 1 / 1000 := h.analytic_component_size.2.1
  have m1 := (h_le_3460 L.S P Z w (k • a) y (k * e) (90 * L.π) hP hR).smul k⁻¹
  rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at m1
  have prime_bound_of_valuation_reduction : ((k⁻¹ : ℝ≥0) : ℝ) * (k * e) = e := by
    rw [NNReal.coe_inv]; field_simp
  rw [prime_bound_of_valuation_reduction] at m1
  have add_le_mul_add_div : L.S.weighted_realization_estimate P Z w a y₃ (e + L.ε / 100 + 2) (90 * L.π) := by
    refine ⟨m1.1, fun E hE => ?_⟩
    have pl := h_arg_10365 L.S P w E hP m1.1 hE.1
    have exists_of_even_theta_bounds : 0 ≤ g_of_lefschetz_and_symmetric_operators L.S a 0 := Real.sqrt_nonneg _
    have h_le_2082 : g_of_lefschetz_and_symmetric_operators L.S a 0 ^ 2 ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by
      have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
      have local_test_mul_left : 0 ≤ (n : ℝ) * L.S.κ := mul_nonneg n.cast_nonneg L.S.parameter_nonneg_4
      calc g_of_lefschetz_and_symmetric_operators L.S a 0 ^ 2 ≤ (√(n * L.S.κ) * ∑ x, (a x : ℝ)) ^ 2 :=
            pow_le_pow_left₀ exists_of_even_theta_bounds (h_loc_12706 L.S a 0).2.1 2
        _ = n * L.S.κ * (∑ x, (a x : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt local_test_mul_left]
        _ ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by gcongr
    have h_le_4546 : dist ((L.S.field_range_le_of_ratios_generate w a P E).prime_weight_bound_of_uniform_estimate c) (L.S.field_range_le_of_ratios_generate w a P E) ≤ L.ε / 100 := by
      refine (pl.clip a c cpos).trans ?_
      have := scale_error_le_epsilon_div_hundred h h_le_2082
      rwa [h_arg_12545, NNReal.coe_natCast]
    have d1 : dist (A.map_105 P y₃) (A.map_105 P ((k⁻¹ • y).prime_weight_bound_of_uniform_estimate c)) ≤ 2 := by
      refine ((A.dist_map_to_residue_field_le P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      simpa only [one_smul] using d₃
    have d2 : dist (A.map_105 P ((k⁻¹ • y).prime_weight_bound_of_uniform_estimate c)) ((L.S.field_range_le_of_ratios_generate w a P E).prime_weight_bound_of_uniform_estimate c) ≤ e := by
      rw [A.map_prime_weight_bound]
      refine ((Mri_100.lipschitz_scaled_projection c).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact m1.2 E hE
    linarith [dist_triangle (A.map_105 P y₃) (A.map_105 P ((k⁻¹ • y).prime_weight_bound_of_uniform_estimate c)) (L.S.field_range_le_of_ratios_generate w a P E),
      dist_triangle (A.map_105 P ((k⁻¹ • y).prime_weight_bound_of_uniform_estimate c)) ((L.S.field_range_le_of_ratios_generate w a P E).prime_weight_bound_of_uniform_estimate c) (L.S.field_range_le_of_ratios_generate w a P E)]
  have mul_pow_add_sq_le := (h_le_3460 L.S P Z w a y₃ _ _ hP add_le_mul_add_div).mab_100 y₃ _ L.π (by rw [dist_self, zero_add])
    (by linarith)
  obtain ⟨E, hE⟩ := pro_100 P hP
  have polynomial_comparison := (h_le_3460 L.S P Z w a y₃ _ _ hP mul_pow_add_sq_le).reset Z' φ w' g L.π (100 * L.π) loc ⟨E, hE⟩ off
    gram_form_eq_sum (by linarith)
  have h_le_4703 : 0 ≤ L.S.exists_uniform_approximation_exponent (L.π + L.π + 100 * L.π) := by
    unfold SubobjectIntervalQuotient.exists_uniform_approximation_exponent; positivity
  have h_loc_24585 := h.analytic_component_size.2.2.2.2.2 (L.π + L.π + 100 * L.π) (by linarith) (by linarith)
  have h_loc_17128 : (Fintype.card 𝒜' : ℝ) ≤ L.N := by exact_mod_cast card
  have step : (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * L.S.exists_uniform_approximation_exponent (L.π + L.π + 100 * L.π) ≤
      L.U * L.N * L.S.exists_uniform_approximation_exponent (L.π + L.π + 100 * L.π) := by
    have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
    gcongr
  have e2 := two_le_epsilon_div_ten h
  refine (h_le_3460 L.S P Z' w' a (g • y₃) _ _ hP polynomial_comparison).mab_100 (g • y₃) (e + L.ε / 2) _
    (by rw [dist_self, zero_add]; linarith) le_rfl

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
