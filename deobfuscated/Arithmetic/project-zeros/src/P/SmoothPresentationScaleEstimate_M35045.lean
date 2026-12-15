module

public import P.SmoothHomogeneousPresentation_M40442
public import P.PrimeIntervalExponentialBound_M70164
public import P.ResiduePairBound_M72195
public import P.ExistsCommonNumberFieldExtension_M76407
public import P.WeightedErrorEstimate_M73763

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.LogarithmicWeights_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem smooth_presentation_scale_estimate (hS : galois_field_measure_condition) :
    ∃ c : ℕ, ∀ k : ℕ, c ≤ k →
      ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      SmoothHomogeneousPresentation c sc g q₀ l L m a q →
      ∀ (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹),
      SmoothHomogeneousPresentation k (laurent_coefficient_map sc k hG he) g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T / 2 →
      ∀ (Q₀ : ℕ) [NeZero Q₀], (q : ℝ) * (laurent_coefficient_map sc k hG he).T ^ 10 ≤ Q₀ →
        Real.log Q₀ ≤ (laurent_coefficient_map sc k hG he).T / 2 →
      ∀ (J : w.InvariantPairApproximation sc Q a) (J₀ : w.InvariantPairApproximation (laurent_coefficient_map sc k hG he) Q₀ a) (B : characteristic_locus → ZMod Q) (B₀ : characteristic_locus → ZMod Q₀)
        (X : characteristic_locus → ZMod q), siegel_uniformization_1 (exi_114 B X) → siegel_uniformization_1 (exi_114 B₀ X) →
        dist (filtration_level_condition_bounded_filtration_map X (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B))
          (filtration_level_condition_bounded_filtration_map X (J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀)) ≤ 3 / (4 * sc.T) := by
  obtain ⟨cF, hF⟩ := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.prime_interval_exponential_bound hS 6
  obtain ⟨tot_100, hC⟩ := MeasureMass.exists_common_number_field_extension hS
  refine ⟨cF + tot_100, fun k hk w sc g q₀ l L m a q _ h_loc_4613 hG he h_arg_3291 Q _ hQ h_loc_2990 Q₀ _ h_monic_37 h_le_8335 J J₀ B B₀ X
    hBX h_le_7499 => ?_⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have integral_base_eq : (laurent_coefficient_map sc k hG he).T = 4 * sc.T := rfl
  have tan_101 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h_lt_421 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_lt_460 : (0 : ℝ) < Q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₀)
  have hip : matrix_family_bilinear_form (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤ (sc.T ^ 6)⁻¹ := by
    obtain ⟨hR, hco_100, hq₀, h_loc_12004, h_loc_18130, hL, hm, hst, hle, hon, h_mem_156, hq, -⟩ :=
      h_loc_4613.mono (show cF ≤ cF + tot_100 by omega)
    exact hF w sc g hR hco_100 q₀ hq₀ h_loc_12004 l L h_loc_18130 hL a m hm hst hle hon h_mem_156 q hq Q hQ h_loc_2990 J B X hBX
  have h_le_7020 : matrix_family_bilinear_form (J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀) ≤ (sc.T ^ 6)⁻¹ := by
    obtain ⟨hR, hco_100, hq₀, h_loc_12004, h_loc_18130, hL, hm, hst, hle, hon, h_mem_156, hq, -⟩ :=
      h_arg_3291.mono (show cF ≤ k by omega)
    refine (hF w _ g hR hco_100 q₀ hq₀ h_loc_12004 l L h_loc_18130 hL a m hm hst hle hon h_mem_156 q hq Q₀ h_monic_37 h_le_8335 J₀ B₀ X
      h_le_7499).trans ?_
    rw [integral_base_eq]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ adj_101.le (by linarith) 6)
  obtain ⟨S, Q₂, h_arg_8320, hST, h_loc_16074, h_mem_2110, h_loc_20916, h_arg_6754, h_loc_23159, ⟨J₂⟩, ⟨J', hJ'⟩, ⟨J₀', h_loc_18033⟩⟩ :=
    hC k (by omega) w sc g q₀ l L m a q (h_loc_4613.mono (by omega)) hG he h_arg_3291 Q h_loc_2990 Q₀ h_le_8335 J J₀
  haveI := h_arg_8320
  obtain ⟨D, hD, h_loc_20039⟩ := Ari_102.PrimeLocalAnalysis.exists_independent_subset_rank_bound (ZMod Q₂) hBX.1
  obtain ⟨D₀, h_loc_8654, h_arg_13584⟩ := Ari_102.PrimeLocalAnalysis.exists_independent_subset_rank_bound (ZMod Q₂) h_le_7499.1
  have h_ne_zero_1243 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
  have hQ' : (q : ℝ) * sc.T ^ 10 ≤ Q₀ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ adj_101.le (by rw [integral_base_eq]; linarith) 10) tan_101) h_monic_37
  have h_loc_1783 : 4 * (q : ℝ) ≤ Q := by nlinarith
  have h_loc_17997 : 4 * (q : ℝ) ≤ Q₀ := by nlinarith
  have hr : (q : ℝ) / Q ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ h_lt_421, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hQ
  have hr₀ : (q : ℝ) / Q₀ ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ h_lt_460, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hQ'
  obtain ⟨hU, h_le_8100⟩ := ResidueExponentialBounds.residue_pair_bound_1 J' J₂ hBX hD h_loc_20039 h_loc_20916 h_loc_23159 h_loc_1783 (o := (sc.T ^ 6)⁻¹)
    (by rw [hJ']; exact hip)
  obtain ⟨hU₀, h_arg_12314⟩ := ResidueExponentialBounds.residue_pair_bound_1 J₀' J₂ h_le_7499 h_loc_8654 h_arg_13584 h_arg_6754 h_loc_23159 h_loc_17997 (o := (sc.T ^ 6)⁻¹)
    (by rw [h_loc_18033]; exact h_le_7020)
  rw [hJ', hST] at h_le_8100
  rw [h_loc_18033, hST] at h_arg_12314
  have hn := LogReciprocalBounds.weighted_error_estimate hT S.ramification_index_pos.le h_loc_16074 S.tau_pos.le h_mem_2110 (div_nonneg tan_101 h_lt_421.le) hr le_rfl
    (Real.log_natCast_nonneg Q) (by linarith)
  have hn₀ := LogReciprocalBounds.weighted_error_estimate hT S.ramification_index_pos.le h_loc_16074 S.tau_pos.le h_mem_2110 (div_nonneg tan_101 h_lt_460.le) hr₀ le_rfl
    (Real.log_natCast_nonneg Q₀) (by rw [integral_base_eq] at h_le_8335; linarith)
  have e1 := Inv_100.measure_eq_filtered_pair (eventually_exists_prime_measure_data J₂ q) _ X hU
  have e2 := Inv_100.measure_eq_filtered_pair (eventually_exists_prime_measure_data J₂ q) _ X hU₀
  rw [valuation_matrix_add_bound] at e1 e2
  have h1 := h_le_8100.trans hn
  have h2 := h_arg_12314.trans hn₀
  rw [← e1] at h1
  rw [← e2] at h2
  have h3 := (dist_triangle_right _ _ _).trans (add_le_add h1 h2)
  have h4 : 3 / (8 * sc.T) + 3 / (8 * sc.T) = 3 / (4 * sc.T) := by
    rw [← add_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  linarith

end ExtendedRiemannHypothesis_1.LogarithmicWeights_1
