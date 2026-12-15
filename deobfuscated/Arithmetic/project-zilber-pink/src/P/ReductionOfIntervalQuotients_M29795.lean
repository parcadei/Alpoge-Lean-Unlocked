module

public import P.ExistsIterateCloseToConstant_M15952

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def reduction_of_interval_quotients (T : ∀ l : Λ, SubobjectIntervalQuotient D n η l) (a : Λ × Fin n → ℝ≥0) : ReductionCompatible W n := fun E =>
  prime_power_fiber_scaling_finset_sum Finset.univ fun q : Λ × Fin n => a q • (T q.1).G (q.2 + 1) E

def cutoff_reduction (D : CommonMeasureFamily W) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) : ReductionCompatible W n :=
  residue_profile_mem D n fun _ => 1 - ∑ l ∈ Λ, window_indicator η l

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
