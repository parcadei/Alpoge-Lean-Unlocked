module
public import P.BoxApproximationBound_M48670
public import P.ExLeExpMul_M88908
import P.EventuallyScaleEstimateOfLiftAndShadow_M65488
import P.PrimePowerModulusComparison_M34938

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ} (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem lie_factor_of_residue_measure {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, residue_measure_condition_2 d n C₀ j a c → LieFactorIsomorphism d n C₀ j a' C' :=
  ProjectiveKobayashiChain.exists_rescaled_parameter_bounds hA h₀ hj a'
theorem triple_place_of_lie_factor {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, LieFactorIsomorphism d n C₀ j a c → triple_place_condition d n C₀ j a' C' :=
  ProjectiveKobayashiChain.prime_power_modulus_comparison hA h₀ hj a'
theorem residue_measure_of_triple_place {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ,
      triple_place_condition d n C₀ j a c → residue_measure_condition_2 d n C₀ j a c → CoprimeSumHypotheses d n C₀ j a' C' :=
  ProjectiveKobayashiChain.exists_admissible_scale_index hA h₀ hj a'
theorem residue_measure_succ_of_coprime_sum {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, CoprimeSumHypotheses d n C₀ j a c → residue_measure_condition_2 d n C₀ (j + 1) a' C' :=
  ProjectiveKobayashiChain.exists_auxiliary_scale hA h₀ hj a'
set_option linter.unusedSectionVars false in
theorem residue_measure_base (a : ℕ) : residue_measure_condition_2 d n C₀ 0 a 0 :=
  ProjectiveKobayashiChain.residue_measure_zero hA a

end Ari_102.PrimeLocalAnalysis
