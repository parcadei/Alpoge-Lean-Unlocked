module

public import P.NegMulErrorBound_M48366
public import P.DivScaleLeError_M64267
public import P.OrderedPairApproximationScaleBound_M02454
public import P.LiftingDegreeDecomposition_M02878

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {a b : ℕ → ℝ → ℝ≥0}

theorem residue_shift_bound (hab : ∀ m μ, a m μ ≤ b m μ) {Q Q' : ℕ} [NeZero Q] [NeZero Q'] (J : w.InvariantPairApproximation sc Q a)
    (J' : w.InvariantPairApproximation sc Q' b) (hQ : (Q' : ℝ) * sc.T ^ 4 ≤ Q) (hT : modular_divisibility_data_condition_1 sc) (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (residue_shift_2 Q Q') J.toEquivariantApproximation.toInv_100 J'.toEquivariantApproximation.toInv_100 (neg_mul_error_bound sc 1) := by
  exact ModularDensity.residue_shift_le hab J J' hQ hT

theorem invariant_pair_scale_comparison (hab : ∀ m μ, a m μ ≤ b m μ) {Q q : ℕ} [NeZero Q] [NeZero q] (J : w.InvariantPairApproximation sc Q a)
    (h_arg_14195 : w.InvariantPairApproximation sc Q b)
    {Q₂ : ℕ} [NeZero Q₂] (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_le_3885 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (h_arg_3066 : w.InvariantPairApproximation sc Q₂ a)
    {ζ : ResidueCellEstimate w sc q b} (hζ : ResidueMomentBounds ζ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : modular_divisibility_data_condition_1 sc) :
    Le (residue_shift_2 Q q) J.toEquivariantApproximation.toInv_100 ζ.toInv_100 (neg_mul_error_bound sc 1) := by
  exact FlatUltrafilter.ordered_pair_approximation_scale_bound hab J h_arg_14195 hQ₂ h_le_3885 h_arg_3066 hζ hQ h_loc_21966 hT

theorem exists_uniform_pair_approximation_bound : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {a b : ℕ → ℝ → ℝ≥0},
    (∀ m μ, a m μ ≤ b m μ) → ∀ {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q] (_J : w.InvariantPairApproximation sc Q a)
    (_J' : w.InvariantPairApproximation sc Q b) {Q₂ : ℕ} [NeZero Q₂] (h_arg_3066 : w.InvariantPairApproximation sc Q₂ a) {ζ : ResidueCellEstimate w sc q a} {ζ' : ResidueCellEstimate w sc q' b}, ResidueMomentBounds ζ → ResidueMomentBounds ζ' →
    (q' : ℝ) * sc.T ^ c ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → modular_divisibility_data_condition_1 sc →
    Le (residue_shift_2 q q') ζ.toInv_100 ζ'.toInv_100 (neg_mul_error_bound sc 2) := by
  exact ResidueUltralimit.exists_pair_approximation_exponent

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition
