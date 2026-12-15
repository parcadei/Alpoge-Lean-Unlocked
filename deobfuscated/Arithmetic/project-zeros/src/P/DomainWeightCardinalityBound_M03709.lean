module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.EquivariantDomainMapBijective_M63548
public import P.ExistsNormalizedCoordinateBound_M98279

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem domain_weight_cardinality_bound : ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ {κ m N : ℕ} [NeZero N] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (valuation_range : ℝ),
      (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) →
      (κ : ℝ) * (m + 1) * (1 + Real.log valuation_range) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], denominator_growth_condition ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ b : ℤ, |(b : ℝ)| * valuation_range * (g.β * sc.T) ^ c ≤ Q (Fin.last m) →
    ∀ (n' : ℕ) (𝒥 : Set ℝ) (J : ∀ i, w.InvariantPairApproximation sc (Q i) (Cone.pri_103 n' (𝒥.indicator 1))) (v : marked_geometric_fiber),
      v = some (-1) ∨ v = some (-2) ∨ v = none →
      Le (scale_valuation_representation (𝓔 := 𝓔) (N := N) b) (siegel_family_of_pair_approximations (κ := κ) J v) (invariant_family_of_fiber m v (domain_weight_vector 𝓔 N)) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  exact ResidueCountingMeasure.exists_domain_weight_range_bound

theorem exists_common_modulus_weight_bound : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := N₁)) (lattice_span_locus_mono (w := w) 𝓔 N ϖ R) (Inv_100.differential_height_data_of_coordinates_2 (5 * m : ℝ≥0))
        (prime_power_residue_family_condition.neg_mul_error_bound sc 6) := by
  exact ResidueSums_1.exists_normalized_coordinate_bound

end ExtendedRiemannHypothesis_1.Filter
