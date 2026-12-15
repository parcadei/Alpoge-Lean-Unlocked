module
public import P.DistLeOfRareResidueError_M33057
public import P.WeightedFiberEstimate_M51880
public import P.ExistsIterateCloseToConstant_M47972

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def polynomial_sum_bound {h : MaskedCoefficientBounds L} (ν : h.LocalDivisorSpaces) (y : h.W.M.F) : ℝ :=
  ∑ p ∈ ν.supp, h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b y (ν.n p)

end com_125.Field.Quantitative_1
