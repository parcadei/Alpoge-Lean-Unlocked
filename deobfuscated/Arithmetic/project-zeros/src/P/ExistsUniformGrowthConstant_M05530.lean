module
public import P.EqZeroOfGridVanishing_M91130
public import P.WeightedProductBound_M66799
public import P.ResidueMeasureOfGalois_M86618
public import P.LocalExponentSumSubCorrection_M52190
public import P.UltrascaleBoundsAnti_M01033
public import P.PrimeParameterGrowthBound_M10148

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.FiniteEntropy

open ExtendedRiemannHypothesis_1.Base com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open Classical

theorem exists_uniform_growth_constant : ∀ C₀ C PeriodGrowthBounds : ℝ, 0 < C₀ → 0 < C → ∃ C' : ℝ, 0 < C' ∧ ∀ ϑ A : ℝ, 0 < ϑ → ∀ K : ℕ,
    ∃ c₀ : ℕ, ∀ (ce : ℕ) (B : ℝ), ∃ x₁ : ℝ,
    ∀ (x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η ε Θ U β : ℝ) (n κ rational_matrix_point_condition N q q₁ : ℕ) [NeZero q] [NeZero q₁],
      x₁ ≤ x → FiniteEntropy_1.UltrascalePowerBounds ce c₀ B x sc h → ε = (n : ℝ) ^ (-(2 * C₀ + 8)) → κ = ⌈ε⁻¹ ^ 2⌉₊ →
      x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → n ≤ sc.n → sc.n ≤ 2000 * n →
      x ≤ Θ → Θ ^ c₀ ≤ sc.T → Real.log rational_matrix_point_condition ≤ PeriodGrowthBounds * n * Real.log n →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
      1 ≤ N → Θ ^ (2 * K) ≤ N → (N : ℝ) ≤ Θ ^ (2 * K + 1) →
      RootScaleBounds w sc h η β n (Fin κ) q q₁ (fun α => root_enumeration_certificate_at_scale η n α.2) ⌊Real.log ε / η⌋
        (C * h * Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log rational_matrix_point_condition + n + Real.log (κ * n)))
        (Θ ^ K) (C * sc.T ^ (-(49 / 50 : ℝ)))
        (Real.sqrt (Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log ε⁻¹ + 2)) + (C * n ^ 3 * Real.sqrt (ε * κ) + C * prime_power_residue_family_condition.neg_mul_error_bound sc 9))
        (3 * sc.n * Real.log sc.Y) U (Θ ^ (-(max A 0)))
        ((C * n ^ 3 * Real.sqrt (ε * κ) + C * prime_power_residue_family_condition.neg_mul_error_bound sc 9) / Real.sqrt (Fintype.card (Fin κ × Fin (n + 1))))
        (sc.T ^ (1 / 1000 : ℝ)) 2 0 →
    Nonempty (RootScaleBounds w sc h η β n (Fin κ × Fin N) q q₁
        (root_enumeration_certificate η n) ⌊Real.log ε / η⌋
        (C' * h * Fintype.card (residue_configuration κ N n) * n ^ 2 * Real.log n)
        ((n : ℝ) ^ 2 * Real.sqrt (Fintype.card (residue_configuration κ N n)))
        (sc.T ^ (-(4 / 5 : ℝ)))
        (Real.sqrt (C' * Fintype.card (residue_configuration κ N n) * n * Real.log n))
        (3 * sc.n * Real.log sc.Y) U (x ^ (-A)) ((n : ℝ) ^ (-C₀))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ)))) := by
  intro C₀ C PeriodGrowthBounds hC₀ hC
  refine ⟨ExtendedRiemannHypothesis_1.Base.LogarithmicScale.period_growth_scale C₀ C PeriodGrowthBounds, ExtendedRiemannHypothesis_1.Base.LogarithmicScale.growth_constant_pos_1 hC₀ hC, ?_⟩
  intro ϑ A theta_pos_1 K
  refine ⟨ExtendedRiemannHypothesis_1.Base.LogarithmicScale.logarithmic_count_bound_1 C₀ K, ?_⟩
  intro ce B
  refine ⟨ExtendedRiemannHypothesis_1.Base.LogarithmicScale.period_growth_threshold C₀ C PeriodGrowthBounds ϑ B, ?_⟩
  intro x w sc h η ε Θ U β n κ rational_matrix_point_condition N q q₁ _ _ hx hS hε hκ hxn hnx _ _ le_theta_1 theta_pow_le_scale_1 log_size_le _ _ hN1 hN2 size_le_theta_pow I
  have H : ExtendedRiemannHypothesis_1.Base.LogarithmicScale.ScaleSeparationBounds_1 C₀ C PeriodGrowthBounds ϑ B K ce x sc h ε Θ n κ rational_matrix_point_condition N :=
    ExtendedRiemannHypothesis_1.Base.LogarithmicScale.ultrascale_estimate hC₀ hC theta_pos_1 hx hS hε hκ hxn hnx le_theta_1 theta_pow_le_scale_1 log_size_le hN1 hN2 size_le_theta_pow
  have h_loc_3537 : ((Fintype.card (Fin κ × Fin (n + 1)) : ℕ) : ℝ) = (κ : ℝ) * (n + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hM : ((Fintype.card (residue_configuration κ N n) : ℕ) : ℝ) = (κ : ℝ) * N * (n + 1) := by
    simp [residue_configuration, Fintype.card_prod, Fintype.card_fin]
  rw [h_loc_3537] at I
  rw [hM]
  have hδ : 0 ≤ Θ ^ (-(max A 0)) := Real.rpow_nonneg (by linarith [H.one_le_theta]) _
  have hδ₁ : 0 ≤ (C * n ^ 3 * Real.sqrt (ε * κ) + C * prime_power_residue_family_condition.neg_mul_error_bound sc 9) / Real.sqrt ((κ : ℝ) * (n + 1)) :=
    div_nonneg (add_nonneg (mul_nonneg (mul_nonneg hC.le (by positivity)) (Real.sqrt_nonneg _))
      (mul_nonneg hC.le H.error_bound_nonneg)) (Real.sqrt_nonneg _)
  have h_le_389 : (Θ ^ K) ^ 2 ≤ (N : ℝ) := by rw [← pow_mul, mul_comm]; exact hN2
  obtain ⟨I₁, -⟩ := ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.RootScaleBounds.weighted_product_bound_2 H.ultrascale_step_estimate N hN1 H.le_iff_of_bounded_relation H.nat_cast_le_scale H.log_cost_le_time_sq h_le_389 H.one_le_sqrt_add_errors hδ hδ₁ I
  obtain ⟨I₂, -⟩ := ExtendedRiemannHypothesis_1.Base.RootScaleBounds.mono I₁ H.prime_parameter_growth_bound H.weighted_sum_le_of_margin H.valuation_derivation_change_le H.analytic_bound_of_coeff_vanishing le_rfl le_rfl
    (H.neg_max_rpow_le A) H.normalized_error_le_neg_rpow H.twice_card_le_scale_power H.mul_zero_le_inv_sqrt
  exact ⟨I₂⟩

end ExtendedRiemannHypothesis_1.Base.FiniteEntropy
