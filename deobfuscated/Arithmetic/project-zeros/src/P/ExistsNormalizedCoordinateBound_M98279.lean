module

public import P.RationalMatrixAlgebraConditions_M09698
import P.InvariantSiegelFamilyExt_M73920
import P.HeightBoundOfDegreewiseEstimate_M71475
import P.SquareCornerBoundsZero_M60358
import P.ExistsUniformCommonModulusApproximatio_M51699
import P.ExistsCommonModulusApproximation_M48300
import P.ScaleLeCommonModulus_M60762

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ResidueSums_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem exists_normalized_coordinate_bound : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := N₁)) (lattice_span_locus_mono (w := w) 𝓔 N ϖ R) (Inv_100.differential_height_data_of_coordinates_2 (5 * m : ℝ≥0))
        (prime_power_residue_family_condition.neg_mul_error_bound sc 6) := by
  obtain ⟨C₁, c₁, h_loc_11894⟩ := exists_matrix_scale_constants
  obtain ⟨c₂, hfl⟩ := ResidueClassMeasure_1.exists_common_modulus_threshold
  obtain ⟨C₃, c₃, combine_arithmetic_bounds⟩ := MatrixMeasure_2.exists_uniform_common_modulus_approximation
  obtain ⟨c₄, h_arg_12684⟩ := ModularWitness.exists_common_modulus_approximation
  obtain ⟨h_loc_8047, hfac⟩ := WittCoordinateRelations.scale_le_common_modulus (C₁ + 1)
  refine ⟨C₁ + C₃, c₁ + c₂ + c₃ + c₄ + h_loc_8047, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter h_loc_18029 𝓔 hinj valuation_range h_loc_7091 h_loc_15062 R hR1 h_le_389 N₁ _ hN₁
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith [h_loc_18029.hundred_le_theta]
  obtain ⟨h_le_3822, hlo_101⟩ := hfac _ (by omega) sc g hE ε Θ r κ m N ϖ i₀ kl linear_approximation_filter _ h_loc_18029
  have h_loc_18456 : Θ ^ c₁ ≤ sc.T := (h_loc_18029.mono le_rfl (by omega : c₁ ≤ c₁ + c₂ + c₃ + c₄ + h_loc_8047)).theta_pow_le_scale
  have h_loc_20691 : (ϖ : ℝ) * Θ ^ C₁ ≤ R := le_trans (weight_mul_pow_mono ϖ h_le_5806 (by omega)) hR1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_le_5806) h_loc_18456
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have h_loc_19816 : (1 : ℝ≥0) ≤ ϖ := by
    have h : (1 : ℝ) ≤ ϖ := le_trans pol_110 h_le_3822
    exact_mod_cast h
  have hz : ∀ v, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N))) ((R : ℝ) / ϖ) (sc.T)⁻¹ := fun v =>
    combine_arithmetic_bounds _ (by omega) w sc g hE ε Θ r κ m N ϖ i₀ kl linear_approximation_filter _ h_loc_18029 (by omega) 𝓔 hinj valuation_range h_loc_7091 h_loc_15062 R hR1 v
  have hp := h_arg_12684 _ (by omega) w sc g hE ε Θ r κ m N ϖ i₀ kl linear_approximation_filter _ h_loc_18029 N₁
  have hle : ∀ v, Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := N₁)) (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N)) (Inv_100.differential_height_data_of_coordinates_2 (m : ℝ≥0))
      (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := fun v =>
    hfl _ (by omega) w sc g hE ε Θ r κ m N ϖ i₀ kl linear_approximation_filter _ h_loc_18029 𝓔 hinj valuation_range h_loc_7091 h_loc_15062 N₁ hN₁ v
  have key := h_loc_11894 w sc g (hE.mono (by omega)) Θ h_loc_18029.hundred_le_theta h_loc_18456 ϖ R h_loc_19816 h_loc_20691 h_le_389
    (twist_equivariant_map (𝓔 := 𝓔) (N₁ := N₁)) (fun v => invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N)) (m : ℝ≥0) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) hle
    (error_bound_nonneg sc 5) h_le_3822 (sc.T)⁻¹ (inv_nonneg.mpr adj_101.le) (by rw [inv_mul_cancel₀ adj_101.ne']) hz hp
  refine Le.hei_100 key ?_
  push_cast at hlo_101
  linarith

end ExtendedRiemannHypothesis_1.Filter.ResidueSums_1
