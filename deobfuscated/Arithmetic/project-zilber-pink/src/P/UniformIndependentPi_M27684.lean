module
public import P.FilteredPairCompatible_M28274
public import P.LocalUniformIndependentFamily_M28603
public import P.BoundedParameterSetFinsetSumCharacter_M87467
public import P.WeightedFiberEstimateOfEntropy_M11483
public import P.ExistsIterateCloseToConstant_M47972

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem uniform_independent_pi (p : PadicComplexValuation L) {Γ₁ : Type} {W₁ : characteristic_locus → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ] [DecidableEq κ]
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, characteristic_locus → Θ α} (hV : siegel_uniformization_1 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : mem_polar_cone_1 Λ) (h_loc_24272 : PrimeLocalAnalysis.bou_100 W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, characteristic_locus → Γ α} (hE : ∀ α, observable_relation (E α) W₁) (h_loc_24041 : joint_observable_condition E) (s : κ → ℝ≥0) :
    (w.exists_alg_closed_valuation_extension p).b (Λ ⊞₂ witt_lift_matrix_condition w.W fun o α => V α o)
        ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (com_125.exists_iterate_close_to_constant w.W (fun α => exi_114 (E α) (V α)) s)) ≤
      (w.exists_alg_closed_valuation_extension p).b Λ ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (com_125.exists_iterate_close_to_constant w.W E s)) +
        ∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α)) := by
  have h1 := NumberFieldMeasure_13.local_uniform_independent_family w p hW₁ hV hVW hΛ h_loc_24272 hE h_loc_24041 s
  have h2 := NumberFieldMeasure_13.independent_uniform_local_extension w p hW₁ hV hVW hΛ h_loc_24272 hE h_loc_24041 s
  linarith

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
