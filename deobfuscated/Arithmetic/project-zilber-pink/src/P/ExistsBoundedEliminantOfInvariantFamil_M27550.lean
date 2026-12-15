module
public import P.ExistsMaximalIdealOfValuation_M25131

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.PlaceMeasure_8
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

def exists_bounded_eliminant_of_invariant_family (ν : h.LocalDivisorSpaces) (s : Finset (PadicComplexValuation L)) (u : ∀ p : PadicComplexValuation L, (h.A.res p.1.P).M.F) (S : h.W.M.Sub Unit) : ℝ :=
  h.finite_model_statistic S + ∑ p ∈ ν.supp, h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).T.relative_subobject_weight ((h.exists_alg_closed_valuation_extension p).disjoint_average_norm_dist_bounds S) (ν.n p).pt.1 +
    ∑ p ∈ s, h.log_place_weight p * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((h.res p).red S)) (u p)

end com_125.Field.PlaceMeasure_8
