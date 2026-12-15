module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.CubicSplittingHeightData_M71756
public import P.SquareCornerBoundsMap_M16091
public import P.ResidueConditionMono_M52460
public import P.EntropyOfPowerBounds_M32286

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2.FiniteWeightedSums

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

theorem rescale_affine_relations_1 {P : RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AffineRelationSystem m k₀ k₁) (θ : ℝ≥0) : (rescale_root_certificate P θ).AffineRelationSystem m k₀ k₁ := by
  obtain ⟨hanti, hle, house_zero_2, hsupp⟩ := hP
  refine ⟨fun k i j hij => min_le_min_right _ (hanti k hij), fun j k => (min_le_left _ _).trans (hle j k),
    fun j k hj => by simp [rescale_root_certificate, house_zero_2 j k hj], fun j k eva_108 => hsupp j k ?_⟩
  intro h0
  apply eva_108
  simp [rescale_root_certificate, h0]

theorem affine_relation_scale_root {P : RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AffineRelationSystem m k₀ k₁) (θ : ℝ≥0) : (root_certificate_sub_const P θ).AffineRelationSystem m k₀ k₁ := by
  obtain ⟨hanti, hle, house_zero_2, hsupp⟩ := hP
  refine ⟨fun k i j hij => tsub_le_tsub_right (hanti k hij) _, fun j k => tsub_le_self.trans (hle j k),
    fun j k hj => by simp [root_certificate_sub_const, house_zero_2 j k hj], fun j k eva_108 => hsupp j k ?_⟩
  intro h0
  apply eva_108
  simp [root_certificate_sub_const, h0]

theorem rescaled_intervals_eq_min (P : RootEnumerationCertificate) (θ : ℝ≥0) (h η : ℝ) :
    (rescale_root_certificate P θ).concatenate_intervals h η = fun j μ => min (P.concatenate_intervals h η j μ) θ := by
  funext j μ
  unfold RootEnumerationCertificate.concatenate_intervals rescale_root_certificate
  split_ifs <;> simp

theorem concatenate_intervals_scale (P : RootEnumerationCertificate) (θ : ℝ≥0) (h η : ℝ) :
    (root_certificate_sub_const P θ).concatenate_intervals h η = fun j μ => P.concatenate_intervals h η j μ - θ := by
  funext j μ
  unfold RootEnumerationCertificate.concatenate_intervals root_certificate_sub_const
  split_ifs <;> simp

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2.FiniteWeightedSums
