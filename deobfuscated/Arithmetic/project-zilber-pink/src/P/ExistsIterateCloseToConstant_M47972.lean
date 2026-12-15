module
public import P.FlatUltrafilterModel_M04735

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

def local_divisor_measure {A : DenseRationalPlaceSystem} (ν : DenseRationalPlaceSystem.LocalDivisorSpaces A) : ℝ := ∑ ℓ ∈ ν.supp, Real.log ℓ * dist (ν.n ℓ) ProjectiveKobayashiChain.o

def polynomial_sum_bound {A : DenseRationalPlaceSystem} (ν : DenseRationalPlaceSystem.LocalDivisorSpaces A) (y : A.M.F) : ℝ := ∑ ℓ ∈ ν.supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)

def exists_uniform_approximation_exponent (τ T : ℝ) : ℝ := √(Real.binEntropy τ + τ * T)

def exists_iterate_close_to_constant {K : Type} [Field K] (W : NormalizedMeasureAction K) {ι : Type} [Fintype ι] {Γ : ι → Type} (Z : ∀ j, characteristic_locus → Γ j)
    (t : ι → ℝ≥0) : W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun j => t j • witt_lift_matrix_condition W (Z j)

end com_125
