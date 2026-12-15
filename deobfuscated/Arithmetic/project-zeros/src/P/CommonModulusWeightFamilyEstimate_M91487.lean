module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.CommonModulusWeightBound_M36345
public import P.GeometricFiberWeightLeFour_M36238
public import P.ScaleErrorBound_M33074
public import P.ScaledNegativeErrorLeOne_M88966
public import P.HeightBoundOfDegreewiseEstimate_M71475
public import P.ExistsBoundedProjectiveScaling_M83858

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem common_modulus_weight_family_estimate (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 → 0 ≤ valuation_range →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, valuation_range * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
    (∀ (α : NormalizedWeightCoordinates κ m) (Q₀ : ℕ) [NeZero Q₀], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₀ →
      Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.InvariantPairApproximation sc Q₀ (normalized_ball_weight g i₀ kl linear_approximation_filter α))) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ X : characteristic_locus → EquivariantDomainMap 𝓔 N, siegel_uniformization_1 X →
      5 * κ * (rational_matrix_point_condition m : ℝ) * (recursive_weight_bound - ε) - prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤
        matrix_family_bilinear_form ((lattice_span_locus_mono (w := w) 𝓔 N ϖ R).Y X) ((combine_invariant_families 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100).Y X) := by
  obtain ⟨Co, co, ho⟩ := common_modulus_family_estimate hH
  obtain ⟨ExtendedAuxiliaryPolynomialBounds, h_loc_20631, hw⟩ := common_modulus_radius_estimate hH
  obtain ⟨degree_bound_of_mem_box_1, valuation_extension_of_approximation, abv_100⟩ := common_modulus_weight_bound hH
  obtain ⟨cs, hs⟩ := scaled_negative_error_le_one (degree_bound_of_mem_box_1 + Co) Co
  obtain ⟨is_valuation_admissible, ci, hi⟩ := exists_common_modulus_approximation_1 hH (co + h_loc_20631 + valuation_extension_of_approximation)
  refine ⟨Co + ExtendedAuxiliaryPolynomialBounds + degree_bound_of_mem_box_1 + is_valuation_admissible, co + h_loc_20631 + valuation_extension_of_approximation + ci + cs, ?_⟩
  generalize h_loc_13171 : Co + ExtendedAuxiliaryPolynomialBounds + degree_bound_of_mem_box_1 + is_valuation_admissible = C
  generalize h_arg_12545 : co + h_loc_20631 + valuation_extension_of_approximation + ci + cs = c
  intro w sc g hE ε Θ r κ m N lie_103 ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range h_mem_1343 h_loc_15062 h_loc_9917 Q h_ne_zero_368 h_loc_3705 h_le_3344 J h_loc_23296 R hR1 h_le_389
    X hX
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_theta]
  have h_mem_2083 := hE.one_le_beta_mul_scale
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_le_1699 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ pol_110) hE.log_terms_le_fractional_powers.2.2.2.1
  have h_loc_22088 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) h_le_1699
  obtain ⟨R', sc', Q', h_loc_24509, h_le_2760, h_loc_1580, hle_121, hω, hT, hG, hn, h_loc_19363, h_arg_7941, h_le_1634, h_arg_9519, ⟨J'⟩, ⟨K⟩, B, hB⟩ :=
    hi w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega)) h_loc_23296 valuation_range h_loc_15062
  have hfo : denominator_growth_condition ((g.β * sc.T) ^ co) Q' := h_loc_19363.mono (pow_le_pow_right₀ h_mem_2083 (by omega))
  have hfw : denominator_growth_condition ((g.β * sc.T) ^ h_loc_20631) Q' := h_loc_19363.mono (pow_le_pow_right₀ h_mem_2083 (by omega))
  have h_loc_6684 : denominator_growth_condition ((g.β * sc.T) ^ valuation_extension_of_approximation) Q' := h_loc_19363.mono (pow_le_pow_right₀ h_mem_2083 (by omega))
  obtain ⟨hle, h_le_2655, h_loc_6260⟩ := ho w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter
    (hS.mono (by omega) (by omega)) 𝓔 hinj valuation_range h_mem_1343 h_loc_15062 R
    (le_trans (weight_mul_pow_mono ϖ h_le_5806 (by omega)) hR1) h_le_389 R' h_le_2760 h_loc_1580 sc' (hle_121.mono (by omega)) hω hT hG hn Q'
    hfo h_arg_9519 (fun i => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_2083 (by omega)) h_loc_9917) (h_arg_7941 i)) K
  have hwit := hw w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega)) R'
    h_le_2760 h_loc_1580 sc' (hle_121.mono (by omega)) hω hT hG hn Q' hfw h_arg_9519 K J' B hB
  have h_loc_7491 := abv_100 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega)) 𝓔 hinj
    valuation_range h_mem_1343 h_loc_15062 Q (fun i => le_trans (scale_pow_mono_1 sc h_loc_9917 (by omega)) (h_loc_3705 i)) h_le_3344 J Q'
    (fun i => le_trans (scale_pow_mono_1 sc h_loc_9917 (by omega)) (le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) h_loc_22088 _) h_loc_9917) (h_arg_7941 i))) h_arg_9519 h_loc_6684 J' _ _ _ hle X B hX hB
  have exists_bounded_automorphy_factor_1 := scaled_dimension_lower_bound ε κ m hS.ε_pos hS.epsilon_le_one_div_hundred hS.kappa_eq_ceil_inv_sq hS.one_le_m
  have eval2_smul_of_is_homogeneous := hs sc Θ hS.hundred_le_theta (le_trans (pow_le_pow_right₀ h_le_5806 (by omega)) hS.theta_pow_le_scale)
  have he0 := error_bound_nonneg sc 5
  have h_le_3914 := error_bound_nonneg sc 6
  have e1 := mul_le_mul_of_nonneg_left h_le_2655 he0
  have e2 := mul_le_mul_of_nonneg_left h_loc_6260 he0
  ring_nf at h_loc_7491 hwit exists_bounded_automorphy_factor_1 eval2_smul_of_is_homogeneous e1 e2 ⊢
  linarith

end ExtendedRiemannHypothesis_1.Filter
