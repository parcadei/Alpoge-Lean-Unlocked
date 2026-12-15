module
public import P.FiniteBallBoundMono_M92117
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.PrimePowerLiftConditionReindex_M74183

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.FieldDistribution
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {c c₂ cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA is_term_binary_apply : κ → ℕ} {S : κ → ValuativeRankOneBounds g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)}
  {V : ∀ α, characteristic_locus → Θ α} {Ps : Finset (PadicComplexValuation L)}

theorem uniform_iterated_ratio_family {ι : Type} [Fintype ι] [DecidableEq ι] {C : ι → Type} [∀ γ, Fintype (C γ)]
    {iterated_ratio_closure : ∀ γ, characteristic_locus → C γ} (h : siegel_uniformization_1 fun o γ => iterated_ratio_closure γ o) {f : κ → ι} (hf : Function.Injective f) :
    siegel_uniformization_1 fun o α => iterated_ratio_closure (f α) o := by
  classical
  have h₀ := FiniteMeasureModels.siegel_uniformization_comp_equiv h (Equiv.piEquivPiSubtypeProd (fun γ => γ ∈ Set.range f) C)
  have h₁ := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h₀
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv h₁ (Equiv.piCongrLeft' (fun b : Set.range f => C b.1) (Equiv.ofInjective f hf).symm)

open Classical in
theorem valuative_scale_family_estimate (U : ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps) :
    letI := U.lv.h_arg_7989; siegel_uniformization_1 (fun o γ => U.lv.normalization_eq γ o) := by
  letI := U.lv.h_arg_7989
  exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 U.lv.local_measure_condition_8

open Classical in
theorem injective_coordinate_family_bound (U : ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps) {f : κ → local_coordinate_family κ Ps sc.n}
    (hf : Function.Injective f) : letI := U.lv.h_arg_7989; siegel_uniformization_1 (fun o α => U.lv.normalization_eq (f α) o) := by
  letI := U.lv.h_arg_7989
  exact uniform_iterated_ratio_family (iterated_ratio_closure := fun γ => U.lv.normalization_eq γ) (valuative_scale_family_estimate U) hf

open Classical in
theorem finsupp_dual_coordinate_relation (U : ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps) (ω : ℕ) [NeZero ω] :
    letI := U.lv.h_arg_7989; ∃ W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω, siegel_uniformization_1 (fun o => ((fun γ => U.lv.normalization_eq γ o), (fun α => W α o))) := by
  letI := U.lv.h_arg_7989
  obtain ⟨E, hE, hI⟩ := Ari_102.PrimeLocalAnalysis.exists_independent_subset_rank_bound (κ → mem_of_coordinate_extension w.D ω) (valuative_scale_family_estimate U).1
  exact ⟨fun α o => E o α, uniform_pair_iff.2 ⟨valuative_scale_family_estimate U, hE, hI.symm⟩⟩

end com_125.Field.Quantitative_1.subspace_bound_condition.FieldDistribution
