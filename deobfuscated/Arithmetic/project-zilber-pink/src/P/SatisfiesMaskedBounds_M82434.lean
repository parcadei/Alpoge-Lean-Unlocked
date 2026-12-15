module

public import P.FlatUltrafilterModel_M04735

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis

def satisfies_masked_bounds (A : DenseRationalPlaceSystem) (u : A.M.F) : Prop := ∃ x : configuration_space prime_measure_index, x.EventualResidueModel ∧ A.F x = u

def masked_coefficient_condition_1 (A : DenseRationalPlaceSystem) : Prop :=
  ∀ (ℓ : Nat.Primes) (x x' : configuration_space prime_measure_index), x.EventualResidueModel → x'.EventualResidueModel →
    dist ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (A.F x)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (A.F x')) = dist (A.F x).exists_maximal_ideal_of_valuation (A.F x').exists_maximal_ideal_of_valuation

end com_125
