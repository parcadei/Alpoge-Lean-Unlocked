module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ResidueMeasureOfGalois_M86618
public import P.MemBallIntervalIff_M72078

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeLogBounds_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.SignedPairingIdentities

open Classical

theorem root_enumeration_apply (g : FiniteSetWithZeroAndFinset) (h η ε₁ : ℝ) (r κ : ℕ) (hr : 1 ≤ r) (hη : g.η = η) (hε : 0 < ε₁)
    (congruent_one_pow : ε₁ ≤ 1 / 10) (hβ : g.β * Real.exp ((⌈Real.log ε₁⁻¹ / η⌉₊ : ℝ) * η) = h) (k : Fin κ) (l : Fin (r + 1)) :
    (root_enumeration_1 r η ⌊Real.log ε₁ / η⌋ l).concatenate_intervals h η =
      finite_ball_weight_3 g ⌈Real.log ε₁⁻¹ / η⌉₊ ⌈Real.log ε₁⁻¹ / η⌉₊ ⌈Real.log 2 / η⌉₊ ((k, l) : NormalizedWeightCoordinates κ r) := by
  have hlt_103 : 0 < η := hη ▸ g.inv_sq_pos
  have h_le_3447 : η ≤ 1 / 50 := hη ▸ g.scale_eq_4
  have hh : 0 < h := hβ ▸ mul_pos g.beta_condition (Real.exp_pos _)
  have hpos : 0 ≤ Real.log ε₁⁻¹ / η :=
    div_nonneg (Real.log_nonneg ((one_le_inv₀ hε).mpr (by linarith))) hlt_103.le
  have hfl : ⌊Real.log ε₁ / η⌋ = -((⌈Real.log ε₁⁻¹ / η⌉₊ : ℕ) : ℤ) := by
    have exh_100 : Real.log ε₁ / η = -(Real.log ε₁⁻¹ / η) := by rw [Real.log_inv]; ring
    rw [exh_100, Int.floor_neg, Int.natCast_ceil_eq_ceil hpos]
  have hce : ⌈Real.log 2 / η⌉ = ((⌈Real.log 2 / η⌉₊ : ℕ) : ℤ) :=
    (Int.natCast_ceil_eq_ceil (div_nonneg (Real.log_nonneg (by norm_num)) hlt_103.le)).symm
  generalize exists_compatible_local_transform : ⌈Real.log ε₁⁻¹ / η⌉₊ = kl at hβ hfl ⊢
  generalize h_loc_10353 : ⌈Real.log 2 / η⌉₊ = linear_approximation_filter at hce ⊢
  have hβ' : g.β = h * Real.exp (-((kl : ℝ) * η)) := by
    rw [← hβ, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hnt : finite_ball_weight_3 g kl kl linear_approximation_filter ((k, l) : NormalizedWeightCoordinates κ r) =
      finite_ball_weight_3 (Base.finite_ball_parameters h η hh hlt_103 h_le_3447 kl linear_approximation_filter) kl kl linear_approximation_filter ((k, l) : NormalizedWeightCoordinates κ r) := by
    unfold finite_ball_weight_3 FiniteSetWithZeroAndFinset.tendsto_centered_value_log
    rw [hβ', hη]
    rfl
  rw [hnt, Base.root_enumeration_concatenate hh hlt_103 h_le_3447 kl linear_approximation_filter]
  congr 1
  funext j k'
  simp only [root_enumeration_1, Base.indexed_root_enumeration_certificate, hfl, hce, Nat.sub_sub]

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeLogBounds_1
