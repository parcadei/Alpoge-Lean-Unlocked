module
public import P.FlatUltrafilterModel_M04735
import P.ExpectIndicatorEqCardRatio_M75172

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {Γ Δ : Type}

theorem joint_event_card_estimate [Fintype Γ] [Fintype Δ] [Nonempty Γ] [Nonempty Δ] [DecidableEq Γ] [DecidableEq Δ]
    {V : characteristic_locus → Γ × Δ} (hV : Loc V) {τ τ₀ : ℝ}
    (h_loc_11455 : ∀ A : Finset (Γ × Δ), thi_100 (fun o => V o ∈ A) ≤ A.card / Fintype.card (Γ × Δ) + τ)
    {Ê : characteristic_locus → Γ} (h_loc_23810 : siegel_uniformization_1 Ê) (h₀ : thi_100 (fun o => Ê o ≠ (V o).1) ≤ τ₀) :
    ∃ Z : characteristic_locus → Δ, siegel_uniformization_1 (exi_114 Ê Z) ∧ thi_100 (fun o => Z o ≠ (V o).2) ≤ τ + τ₀ :=
  FiniteSelection.approximate_uniform_projection_bound hV h_loc_11455 h_loc_23810 h₀

theorem image_event_card_bound {α : Type} [Fintype α] [Fintype Γ] [DecidableEq Γ] {T : characteristic_locus → α} (hT : siegel_uniformization_1 T)
    (φ : α → Γ) {G : Set α} (hφ : Set.InjOn φ G) (hc : Fintype.card Γ ≤ Fintype.card α) (A : Finset Γ) :
    thi_100 (fun o => φ (T o) ∈ A) ≤ A.card / Fintype.card Γ + thi_100 (fun o => T o ∉ G) :=
  FiniteSelection.image_probability_le_card_ratio hT φ hφ hc A

end com_125
