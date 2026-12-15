module

public import P.ExistsChartDenominatorOutsidePrime_M30363
public import P.TruncatedTransformImaginary_M50667
public import P.BoundedOfCompactlySupportedVariation_M99978
public import P.TruncatedTransformMeanSquare_M35945
public import P.IntervalIntegrableMulContinuous_M64099
public import P.FieldTowerDerivationPropertyOfUniformi_M06171
public import P.LatticeWeightSumNonneg_M27915
public import P.ExistsShiftedIntegralConstants_M90937
public import P.ExistsUniformApproximationConstants_M32764
public import P.SubOneLeExpMul_M45707

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem FiniteComplexExpansion.specialization_ring_condition (D : FiniteComplexExpansion sh) (hq : shift_family_condition sh) (h_loc_20222 : com_125.measure_profile_condition sh)
    (h0 : ∑ σ : G, D.exists_aeval_compatible_specialization 0 σ = 0) (γ : ℝ) : complex_character_condition (D.exists_aeval_compatible_specialization γ) := by
  by_contra hγ
  obtain ⟨ψ, hψ, κ, hκ, OrthogonalParitySystem, T1, hT⟩ := D.exists_shifted_integral_constants h0 hγ
  obtain ⟨C0, analytic_geometry, h_arg_9903⟩ := exists_uniform_approximation_constants hq h_loc_20222 γ ψ hψ
  obtain ⟨FilteredCoefficientConditions, mem_of_coeff_mem⟩ := truncated_transform_mean_square (G := G)
  have hA : 0 ≤ D.complex_expansion_weight :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun σ _ => norm_nonneg _
  obtain ⟨family_projection_1, h_lt_505, h_arg_14504⟩ := ennreal_quadratic_bound hκ D.complex_expansion_weight OrthogonalParitySystem hA
  have h_loc_14981 : 0 < 1 + |γ| := by positivity
  obtain ⟨e2, intertwine_transformed_operator, h_le_7861⟩ :=
    D.truncated_transform_integrand_estimate (family_projection_1 / (4 * (C0 * (1 + |γ|)) ^ 2)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 4 (1 / e2))
  have h_loc_21061 : (4 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have h_lt_203 : (0 : ℝ) < m := by linarith
  have h_le_1907 : 4 ≤ m := by exact_mod_cast h_loc_21061.le
  have h_loc_16139 : 1 / (m : ℝ) ≤ e2 := by
    have h1 : 1 / e2 < m := lt_of_le_of_lt (le_max_right _ _) hm
    rw [div_lt_iff₀ intertwine_transformed_operator] at h1
    rw [div_le_iff₀ h_lt_203]
    linarith
  obtain ⟨e1, he1, h_arg_6764⟩ := D.truncated_transform_integrand_estimate (family_projection_1 / (4 * (C0 * m) ^ 2)) (by positivity)
  have h_lt_1188 : 0 < min e1 (1 / (4 * (m : ℝ))) := lt_min he1 (by positivity)
  obtain ⟨K0, A', C1, hK⟩ := h_arg_9903 m (min e1 (1 / (4 * (m : ℝ)))) h_le_1907 h_lt_1188 (min_le_right _ _)
  obtain ⟨val_166, h_loc_5678⟩ := shifted_average_integral_bound h_loc_20222 K0
  obtain ⟨ε, hε, h_loc_5674, δ, hδ, adjoint_relation_of_local_coordinates, h_arg_6895, hfin⟩ :=
    integral_cutoff_bounds hκ OrthogonalParitySystem A' C1 ((|val_166| + 1 / (2 * Real.pi) * |FilteredCoefficientConditions|) * C0)
  obtain ⟨T, h_loc_10516, F, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1, h_loc_6618, hF0, dimension_eq_1, h_mem_1416, hPi, hP1, hP2, h_loc_13741⟩ :=
    hK ε δ (max adjoint_relation_of_local_coordinates T1) hε h_loc_5674 hδ
  have adj_101 : adjoint_relation_of_local_coordinates ≤ T := le_trans (le_max_left _ _) h_loc_10516
  have pol_110 : T1 ≤ T := le_trans (le_max_right _ _) h_loc_10516
  obtain ⟨h_loc_3347, h_loc_15676⟩ := hfin T adj_101
  have h_loc_18580 : 0 < T := by linarith
  have h_le_2112 : 2 * ε * T ≤ T := by
    have h2 : 2 * ε ≤ 1 := by linarith
    calc 2 * ε * T ≤ 1 * T := mul_le_mul_of_nonneg_right h2 h_loc_18580.le
      _ = T := one_mul T
  obtain ⟨hint, ⟨δ0, prime_bound_le, h_diff⟩, h_le_7113⟩ := hT T (2 * ε * T) pol_110 h_loc_3347 h_le_2112
  set u0 := 2 * ε * T with hu0
  set pair_indexed_matrix := integral_cutoff u0 T with weight_le
  have h_le_3142 : 0 ≤ pair_indexed_matrix := by
    rw [weight_le]
    unfold integral_cutoff
    have : 0 ≤ T / u0 := div_nonneg h_loc_18580.le (by linarith)
    exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  set submodule_bound_of_compatible_valuations := interval_log_integral T (integral_transform_1 F) * paired_integrals_eq_diagonal T (integral_transform_1 F) / Fintype.card G with h_ne_zero_432
  have h_lt_214 : 0 < min (min δ0 (1 / 4)) (1 / (T * (|submodule_bound_of_compatible_valuations| + 1))) :=
    lt_min (lt_min prime_bound_le (by norm_num)) (by positivity)
  set δ' := min (min δ0 (1 / 4)) (1 / (T * (|submodule_bound_of_compatible_valuations| + 1))) with h_arg_14514
  have parameter_le : δ' ≤ δ0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have h_le_3859 : δ' ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have h_le_523 : δ' ≤ 1 := by linarith
  have h_le_154 : δ' * T * |submodule_bound_of_compatible_valuations| ≤ 1 := by
    have h1 : δ' ≤ 1 / (T * (|submodule_bound_of_compatible_valuations| + 1)) := min_le_right _ _
    have h2 : δ' * (T * (|submodule_bound_of_compatible_valuations| + 1)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at h1
    have h3 : 0 ≤ δ' * T := by positivity
    nlinarith [abs_nonneg submodule_bound_of_compatible_valuations]
  have hE := D.integral_transform_sum_eq h_loc_20222 h_loc_18580 h_lt_214 h_le_3859 h_loc_6618
  have h_le_7967 := h_loc_5678 T δ' F h_loc_18580 h_lt_214.le h_loc_6618 hF0
  have h_loc_4049 := mem_of_coeff_mem T δ' F h_loc_18580 h_lt_214 h_le_3859 h_loc_6618
  have h_loc_5310 := paired_integral_transform_le h_loc_18580.le h_lt_214.le h_loc_6618 hF0
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h_le_38 : Real.exp (-(δ' * T)) * submodule_bound_of_compatible_valuations ≤
      (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ') * u))) *
        (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ') * u)) / Fintype.card G := by
    rw [h_ne_zero_432, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h_loc_5310 hG.le
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := sub_one_le_exp_mul (x := δ' * T) (r := submodule_bound_of_compatible_valuations) (by positivity) h_le_154
  have h_le_3669 : 0 ≤ ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 :=
    Finset.sum_nonneg fun τ _ =>
      intervalIntegral.integral_nonneg h_loc_18580.le fun u _ => sq_nonneg _
  have hM1 : 0 ≤ C0 * m * pair_indexed_matrix := by positivity
  have h_loc_24285 := h_arg_6764 (min e1 (1 / (4 * (m : ℝ)))) (C0 * m * pair_indexed_matrix) T δ' scaled_corrections_mem_valuation_subring h_lt_1188 (min_le_left _ _)
    hM1 h_lt_214 h_le_523 (fun τ t => hP1 τ t)
  have hM2 : 0 ≤ C0 * (1 + |γ|) * pair_indexed_matrix := by positivity
  have h_loc_11132 := h_le_7861 (1 / (m : ℝ)) (C0 * (1 + |γ|) * pair_indexed_matrix) T δ' BinaryPolynomial_1 (by positivity) h_loc_16139 hM2
    h_lt_214 h_le_523 (fun τ t => ⟨by rw [mul_one_div]; exact (hP2 τ t).1, (hP2 τ t).2⟩)
  have tangent_size_one_of_height_axioms : family_projection_1 / (4 * (C0 * m) ^ 2) * (C0 * m * pair_indexed_matrix) ^ 2 = family_projection_1 / 4 * pair_indexed_matrix ^ 2 := by
    field_simp
  have rat_norm_inv_two_le_one : family_projection_1 / (4 * (C0 * (1 + |γ|)) ^ 2) * (C0 * (1 + |γ|) * pair_indexed_matrix) ^ 2 = family_projection_1 / 4 * pair_indexed_matrix ^ 2 := by
    field_simp
  rw [tangent_size_one_of_height_axioms] at h_loc_24285
  rw [rat_norm_inv_two_le_one] at h_loc_11132
  have h_loc_8148 : D.expansion_error_measure T δ' (scaled_corrections_mem_valuation_subring + BinaryPolynomial_1) ≤
      2 * ENNReal.ofReal (family_projection_1 / 4 * pair_indexed_matrix ^ 2) + 2 * ENNReal.ofReal (family_projection_1 / 4 * pair_indexed_matrix ^ 2) :=
    le_trans (D.error_measure_add_le (fun τ => (hPi τ).1) (fun τ => (hPi τ).2)) (by gcongr)
  have h_loc_12230 := h_le_7113 δ' h_lt_214 h_le_523
  have exists_ad_nilpotent_eigenvector_of_row_pairings := h_arg_14504 pair_indexed_matrix _ _ h_loc_12230 h_loc_8148
  have hne1 : D.expansion_error_measure T δ' (target γ ψ u0 T) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_loc_12230
  have hne2 : D.expansion_error_measure T δ' (scaled_corrections_mem_valuation_subring + BinaryPolynomial_1) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top]) h_loc_8148
  have h_lt_1145 : F = target γ ψ u0 T + (scaled_corrections_mem_valuation_subring + BinaryPolynomial_1) := by
    funext τ u
    simp only [Pi.add_apply]
    rw [h_mem_1416 τ u]
    ring
  have h_loc_8102 := D.expansion_error_add_bound (P := scaled_corrections_mem_valuation_subring + BinaryPolynomial_1) h_lt_214 hint (fun τ => (hPi τ).1.add (hPi τ).2) hne1 hne2
  rw [← h_lt_1145] at h_loc_8102
  have h_le_5444 : D.expansion_error T δ' F ≤ -(κ * pair_indexed_matrix ^ 2) + OrthogonalParitySystem * (pair_indexed_matrix + u0) + κ / 4 * pair_indexed_matrix ^ 2 := by
    have h1 := (abs_le.mp h_loc_8102).2
    have h2 := h_diff δ' h_lt_214 parameter_le
    linarith
  have h_loc_10413 : 0 < 1 / (2 * Real.pi) := by positivity
  have hA1 := mul_le_mul_of_nonneg_left h_loc_4049 h_loc_10413.le
  have hA2 := mul_le_mul_of_nonneg_left h_le_5444 h_loc_10413.le
  have hS : val_166 * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) +
      1 / (2 * Real.pi) * (FilteredCoefficientConditions * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) ≤
      (|val_166| + 1 / (2 * Real.pi) * |FilteredCoefficientConditions|) * C0 * u0 := by
    have e1 : val_166 * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) ≤ |val_166| * (C0 * u0) :=
      le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) h_le_3669)
        (mul_le_mul_of_nonneg_left dimension_eq_1 (abs_nonneg _))
    have e2 : FilteredCoefficientConditions * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) ≤ |FilteredCoefficientConditions| * (C0 * u0) :=
      le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) h_le_3669)
        (mul_le_mul_of_nonneg_left dimension_eq_1 (abs_nonneg _))
    have spe_100 := mul_le_mul_of_nonneg_left e2 h_loc_10413.le
    linarith
  have s1 : submodule_bound_of_compatible_valuations - 1 + 1 / (2 * Real.pi) * -(FilteredCoefficientConditions * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) -
      1 / (2 * Real.pi) * (-(κ * pair_indexed_matrix ^ 2) + OrthogonalParitySystem * (pair_indexed_matrix + u0) + κ / 4 * pair_indexed_matrix ^ 2) ≤
      shifted_integral_error sh 0 T δ' (integral_transform_1 F) := by
    rw [hE]
    linarith [h_le_38, parabolic_lie_automorphism_exp_of_nilpotent_ad, hA1, hA2]
  have s2 : 1 / (2 * Real.pi) * (3 / 4 * κ) * pair_indexed_matrix ^ 2 ≤ 1 + 1 / (2 * Real.pi) * OrthogonalParitySystem * (pair_indexed_matrix + u0) +
      (shifted_function_average sh K0 T (integral_transform_1 F) - submodule_bound_of_compatible_valuations) +
      (val_166 * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) +
        1 / (2 * Real.pi) * (FilteredCoefficientConditions * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2)) := by
    linarith [s1, h_le_7967]
  linarith [s2, h_loc_13741, hS, h_loc_15676]

end ExtendedRiemannHypothesis_1
