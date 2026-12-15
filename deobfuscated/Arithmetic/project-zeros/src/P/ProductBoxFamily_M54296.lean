module

public import P.CombineResidueCoordinatesSpec_M58629

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

variable {w : com_125.FlatUltrafilterModel} {Pl h_arg_11590 σ : Type} [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)

def product_box_family {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, Inv_100 w (ZMod (Q α))) (u : ℤ) (N : σ → ℕ)
    [∀ α, NeZero (N α)] : Inv_100 w (Box Q × Box N) :=
  FiniteIndexData.square_corner_bounds_map 1 Prod.fst (FiniteIndexData.exi_108 (fun V : Box Q × Box N => combine_residue_families_1 V.1 V.2) combine_residue_coordinates_spec (siegel_family_product e J u))

end ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasure_2
