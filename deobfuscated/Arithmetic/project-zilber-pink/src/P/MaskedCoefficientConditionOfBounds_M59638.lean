module
public import P.DistLeOfRareResidueError_M33057

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def satisfies_masked_bounds (h : MaskedCoefficientBounds L) (u : h.W.M.F) : Prop := ∃ x : configuration_space prime_measure_index, x.EventualResidueModel ∧ h.W.F x = u

def masked_coefficient_condition_1 (h : MaskedCoefficientBounds L) : Prop :=
  ∀ (p : PadicComplexValuation L) (x x' : configuration_space prime_measure_index), x.EventualResidueModel → x'.EventualResidueModel →
    dist ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (h.W.F x)) ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (h.W.F x')) = dist (h.W.F x).exists_maximal_ideal_of_valuation (h.W.F x').exists_maximal_ideal_of_valuation

theorem masked_coefficient_condition_of_bounds (h : MaskedCoefficientBounds L) : masked_coefficient_condition_1 h := fun p _ _ hx hx' =>
  h.dist_eq_coordinate_dist p hx hx'

end com_125.Field.Quantitative_1
