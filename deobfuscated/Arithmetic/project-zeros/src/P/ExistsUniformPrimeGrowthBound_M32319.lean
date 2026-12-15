module

public import P.ResidueCellEstimate_M85243
public import P.ExistsUniformWeightPowerBound_M38826
public import P.LocalExponentSumSubCorrection_M52190
public import P.NegMulErrorBound_M48366
public import P.ExistsLogScale_M30836
public import P.IndepOfInvariantPairs_M89592
public import P.SmoothPresentationScaleEstimate_M35045
public import P.ConeSumLeAdd_M69272

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem prime_scale_exp_bound (hS : galois_field_measure_condition) :
    ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → nonnegative_function_family_bound m a → (∀ j μ, a j μ ≤ 1) → g.is_ball_bound a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendsto_centered_value_log i) →
    ∀ (q : ℕ) [NeZero q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
      ∃ ζ : ExtendedRiemannHypothesis_1.ResidueCellEstimate w sc q a, ∀ X : characteristic_locus → ZMod q, siegel_uniformization_1 X →
        |isi_100 (ζ.Y X) ^ 2 - profile_comparison sc.n a a| ≤ 1 / sc.T ∧
          |matrix_family_bilinear_form (ζ.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) - weight_family_integral sc.n a| ≤ 1 / sc.T ∧
          w.WeightedFiberEstimate (ζ.Y X) sc.G sc.G (1 / sc.T) := by
  obtain ⟨cS, hSt⟩ := LogarithmicWeights_1.smooth_presentation_large_modulus_estimate hS
  obtain ⟨coordinate_transform, h_loc_11024⟩ := LogarithmicWeights_1.smooth_presentation_scale_estimate hS
  obtain ⟨cN, h_loc_4948⟩ := LogarithmicWeights_1.smooth_presentation_power_modulus_bound hS
  obtain ⟨pre_100, hIn⟩ := LogarithmicWeights_1.exists_refined_ultrascale hS (coordinate_transform + cN)
  refine ⟨cS + coordinate_transform + pre_100, ?_⟩
  intro w sc g hR hG q₀ hq₀ h_loc_12004 l L h_loc_18130 hL a m hm hst hle hon h_mem_156 q _ hq h_loc_3603
  have h_loc_4613 : LogarithmicWeights_1.SmoothHomogeneousPresentation (cS + coordinate_transform + pre_100) sc g q₀ l L m a q :=
    ⟨hR, hG, hq₀, h_loc_12004, h_loc_18130, hL, hm, hst, hle, hon, h_mem_156, hq, h_loc_3603⟩
  obtain ⟨polynomial_matrix_identity, h_lt_1240, h_arg_3291, h_le_7418, Q₀, _, h_monic_37, h_arg_8854, h_le_8335, ⟨J₀⟩⟩ := hIn w sc g q₀ l L m a q (h_loc_4613.mono (by omega))
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have scaled_box_comparison : ∀ X : characteristic_locus → ZMod q, siegel_uniformization_1 X → ∃ B₀ : characteristic_locus → ZMod Q₀, siegel_uniformization_1 (exi_114 B₀ X) := by
    intro X hX
    obtain ⟨E, hE, hi⟩ := exists_independent_subset_rank_bound (ZMod Q₀) hX.1
    exact ⟨E, uniform_pair_iff.2 ⟨hE, hX, hi⟩⟩
  refine ⟨{ toInv_100 := Inv_100.proj (LogarithmicWeights_1.eventually_exists_prime_measure_data J₀ q), cell := ?_ }, ?_⟩
  · intro Q _ hQ h_loc_2990 J B X hBX
    have h_loc_17905 : siegel_uniformization_1 (exi_114 B X) := hBX
    obtain ⟨B₀, hB₀⟩ := scaled_box_comparison X (uniform_pair_iff.1 h_loc_17905).2.1
    show dist _ ((Inv_100.proj (LogarithmicWeights_1.eventually_exists_prime_measure_data J₀ q)).Y X ⊞₂ _) ≤ _
    rw [Inv_100.proj_coordinate_eq _ B₀ X hB₀, LogarithmicWeights_1.valuation_matrix_add_bound]
    have h1 := hSt w sc g q₀ l L m a q (h_loc_4613.mono (by omega)) Q hQ h_loc_2990 J B X h_loc_17905
    have h2 := h_loc_11024 (coordinate_transform + cN) (by omega) w sc g q₀ l L m a q (h_loc_4613.mono (by omega)) polynomial_matrix_identity h_lt_1240 h_arg_3291 Q hQ h_loc_2990
      Q₀ h_monic_37 h_le_8335 J J₀ B B₀ X h_loc_17905 hB₀
    have h3 : dist (filtration_level_condition_bounded_filtration_map X (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B)
        (filtration_level_condition_bounded_filtration_map X (J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤ 3 / (4 * sc.T) := by
      refine (dist_translate_scaled_sum _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h2
    have h4 : (4 * sc.T)⁻¹ + 3 / (4 * sc.T) ≤ 1 / sc.T := by
      have adj_101 : 0 < sc.T := by linarith
      have : (4 * sc.T)⁻¹ + 3 / (4 * sc.T) = 1 / sc.T := by field_simp; ring
      exact this.le
    exact (dist_triangle _ _ _).trans ((add_le_add h1 h3).trans h4)
  · intro X hX
    obtain ⟨B₀, hB₀⟩ := scaled_box_comparison X hX
    show |isi_100 ((Inv_100.proj (LogarithmicWeights_1.eventually_exists_prime_measure_data J₀ q)).Y X) ^ 2 - _| ≤ _ ∧
      |matrix_family_bilinear_form ((Inv_100.proj (LogarithmicWeights_1.eventually_exists_prime_measure_data J₀ q)).Y X) _ - _| ≤ _ ∧
      w.WeightedFiberEstimate ((Inv_100.proj (LogarithmicWeights_1.eventually_exists_prime_measure_data J₀ q)).Y X) _ _ _
    rw [Inv_100.proj_coordinate_eq _ B₀ X hB₀, LogarithmicWeights_1.valuation_matrix_add_bound]
    have hA1 : 1 ≤ (LogarithmicWeights_1.laurent_coefficient_map sc (coordinate_transform + cN) polynomial_matrix_identity h_lt_1240).T := by show (1 : ℝ) ≤ 4 * sc.T; linarith
    have h_loc_7919 : (q : ℝ) * (LogarithmicWeights_1.laurent_coefficient_map sc (coordinate_transform + cN) polynomial_matrix_identity h_lt_1240).T ^ cN ≤ Q₀ :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1 (by omega)) (by positivity)).trans h_arg_8854
    obtain ⟨hn, hip, y, hy, hd⟩ := h_loc_4948 w _ g q₀ l L m a q (h_arg_3291.mono (by omega)) Q₀ h_loc_7919 h_le_8335 J₀ B₀ X hB₀
    have h_loc_10516 : 1 / (LogarithmicWeights_1.laurent_coefficient_map sc (coordinate_transform + cN) polynomial_matrix_identity h_lt_1240).T ≤ 1 / sc.T := by
      show 1 / (4 * sc.T) ≤ 1 / sc.T
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have h_le_5658 : (LogarithmicWeights_1.laurent_coefficient_map sc (coordinate_transform + cN) polynomial_matrix_identity h_lt_1240).G ^ 10 ≤ sc.G := by
      show (max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10))) ^ 10 ≤ sc.G
      rcases le_total (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) with h | h
      · rw [max_eq_right h, LogarithmicWeights_1.tenth_root_pow_ten (by linarith [sc.cubic_splitting_bound])]
      · rw [max_eq_left h]; exact h_le_7418
    replace hy := hy.mono h_le_5658 h_le_5658
    exact ⟨hn.trans h_loc_10516, hip.trans h_loc_10516, y, hy, hd.trans h_loc_10516⟩

theorem exists_uniform_prime_growth_bound (hS : galois_field_measure_condition) :
    ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → nonnegative_function_family_bound m a → (∀ j μ, a j μ ≤ 1) → g.is_ball_bound a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendsto_centered_value_log i) →
    ∀ (q : ℕ) [NeZero q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
      ∃ ζ : ExtendedRiemannHypothesis_1.ResidueCellEstimate w sc q a, ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ResidueMomentBounds ζ := by
  obtain ⟨c, hc⟩ := prime_scale_exp_bound hS
  refine ⟨c, ?_⟩
  intro w sc g hR hG q₀ hq₀ h_loc_12004 l L h_loc_18130 parabolic_lie_automorphism_exp_of_nilpotent_ad a m hm ha harnack_imaginary_part hon h_mem_156 q _ hq hlq
  obtain ⟨ζ, hζ⟩ := hc w sc g hR hG q₀ hq₀ h_loc_12004 l L h_loc_18130 parabolic_lie_automorphism_exp_of_nilpotent_ad a m hm ha harnack_imaginary_part hon h_mem_156 q hq hlq
  exact ⟨ζ, ⟨fun X hX => (hζ X hX).1, fun X hX => (hζ X hX).2.1, fun X hX => (hζ X hX).2.2⟩⟩

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization
