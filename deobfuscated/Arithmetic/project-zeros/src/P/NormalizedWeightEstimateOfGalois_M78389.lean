module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.FourHundredLeRpow_M97492
public import P.ExistsCommonModulusFamilyBounds_M84702
public import P.ExistsCommonModulusFamilyBound_M59508
public import P.HeightBoundOfDegreewiseEstimate_M71475

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem normalized_weight_estimate_of_galois (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, valuation_range * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
      (𝓔.Nonempty → |FiniteIndexData.specialized_height_data (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100) ^ 2 -
            ∑ α : NormalizedWeightCoordinates κ m, profile_comparison sc.n (normalized_ball_weight g i₀ kl linear_approximation_filter α) (normalized_ball_weight g i₀ kl linear_approximation_filter α)| ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6) ∧
        FiniteIndexData.specialized_height_data (FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 ∧
        ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
        (∀ (α : NormalizedWeightCoordinates κ m) (Q₂ : ℕ) [NeZero Q₂], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ →
          Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.InvariantPairApproximation sc Q₂ (normalized_ball_weight g i₀ kl linear_approximation_filter α))) →
        ∀ ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc N₁ (normalized_ball_weight g i₀ kl linear_approximation_filter α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
          Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := N₁)) (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)
            (Inv_100.wei_100 fun α => (ζ α).toInv_100) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  obtain ⟨PeriodGrowthBounds, cn, hn⟩ := exists_common_modulus_region_bounds hH
  obtain ⟨has_scaled_derivative_denominators, cc, hc⟩ := exists_common_modulus_family_bounds hH
  obtain ⟨SubspaceDivisorData, cl, hl⟩ := exists_common_modulus_family_bound hH
  refine ⟨PeriodGrowthBounds + has_scaled_derivative_denominators + SubspaceDivisorData, cn + cc + cl, ?_⟩
  generalize h_loc_13171 : PeriodGrowthBounds + has_scaled_derivative_denominators + SubspaceDivisorData = C
  generalize h_arg_12545 : cn + cc + cl = c
  intro w sc g hE ε Θ r κ m N lie_103 ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range h_mem_1343 h_loc_15062 Q h_ne_zero_368 h_loc_3705 h_le_3344 J
  refine ⟨fun eva_108 => hn w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega)) 𝓔 eva_108 hinj valuation_range
      h_mem_1343 h_loc_15062 Q (fun i => valuation_range_pow_le_of_le sc (Nat.cast_nonneg _) (by omega) (h_loc_3705 i)) h_le_3344 J,
    hc w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega)) 𝓔 hinj valuation_range
      h_mem_1343 h_loc_15062 Q (fun i => valuation_range_pow_le_of_le sc (Nat.cast_nonneg _) (by omega) (h_loc_3705 i)) h_le_3344 J, ?_⟩
  intro N₁ h_ne_zero_1081 hN₁ hN₁' h_loc_23296 ζ hζ
  exact hl w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega)) 𝓔 hinj valuation_range
    h_mem_1343 h_loc_15062 Q (fun i => valuation_range_pow_le_of_le sc (Nat.cast_nonneg _) (by omega) (h_loc_3705 i)) h_le_3344 J N₁ hN₁
    (le_trans (scale_product_mono sc hS.ε_pos (by omega) (by omega)) hN₁') h_loc_23296 ζ hζ

end ExtendedRiemannHypothesis_1.Filter
