module
public import P.FilteredPairCompatible_M28274
public import P.WeightedFiberEstimateOfEntropy_M11483
public import P.ExistsIterateCloseToConstant_M47972

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace com_125.Field.Quantitative_1.FinitePlaceWeight
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

theorem uniformization_family {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    {V : ∀ α, characteristic_locus → Θ α} (hV : siegel_uniformization_1 fun o α => V α o) (a : κ) : siegel_uniformization_1 (V a) :=
  (joint_iff_marginals_and_independence.mp hV).1 a

theorem indep_coordinate_of_indep_family {Γ₁ : Type} {W₁ : characteristic_locus → Γ₁} {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type}
    [∀ α, Fintype (Θ α)] {V : ∀ α, characteristic_locus → Θ α} (hV : siegel_uniformization_1 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) (a : κ) :
    Indep (V a) (exi_114 W₁ fun o (β : {β : κ // β ≠ a}) => V β.1 o) := by
  have hsplit : siegel_uniformization_1 (exi_114 (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv hV (Equiv.piSplitAt a Θ)
  have h' : Indep (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o := (uniform_pair_iff.mp hsplit).2.2
  have h : Indep W₁ (exi_114 (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o) :=
    (hVW.mono (fun ω ω' hω => Prod.ext (congrFun hω a) (funext fun β => congrFun hω β.1))
      (FiniteMeasureModels.random_variable_relation_refl W₁)).symm
  exact (h.indep_pair_reassoc h').2

end com_125.Field.Quantitative_1.FinitePlaceWeight
