module
public import P.RelativeDifferentialPointData_M26888

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def residue_coordinates (p : PadicComplexValuation L) {w : FlatUltrafilterModel L} {N : ℕ} (Z : characteristic_locus → mem_of_coordinate_extension w.D N) : characteristic_locus → prime_field_alg_closure p.1.P :=
  fun o => p.1.ι (w.conjugate_integer_family 1 Z o)

end com_125.Field.Quantitative_1.subspace_bound_condition
