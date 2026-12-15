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

def sum_observable_family {κ : Type} {Γ Θ : κ → Type} (E : ∀ α, characteristic_locus → Γ α) (V : ∀ α, characteristic_locus → Θ α) :
    ∀ j : κ ⊕ κ, characteristic_locus → Sum.elim Γ Θ j
  | .inl α => E α
  | .inr α => V α

theorem independent_siegel_family_extension {Γ₁ : Type} {W₁ : characteristic_locus → Γ₁} {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type}
    [∀ α, Fintype (Θ α)] {V : ∀ α, characteristic_locus → Θ α} (hV : siegel_uniformization_1 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Γ : κ → Type} {E : ∀ α, characteristic_locus → Γ α} (hE : ∀ α, observable_relation (E α) W₁)
    (h_loc_24041 : joint_observable_condition E) : joint_observable_condition (sum_observable_family E V) := by
  obtain ⟨h_loc_10340, -⟩ := joint_iff_marginals_and_independence.mp hV
  have h_loc_15241 : Indep (fun o α => V α o) (fun o α => E α o) :=
    hVW.mono (fun _ _ h => h) (fun ω ω' h => funext fun α => hE α ω ω' h)
  refine ⟨fun j => ?_, fun c => ?_⟩
  · cases j with
    | inl α => exact h_loc_24041.1 α
    | inr α => exact (h_loc_10340 α).1
  · have exi_115 : (fun ω => ∀ j, sum_observable_family E V j ω = c j) = fun ω =>
        (fun α => V α ω) = (fun α => c (.inr α)) ∧ (fun α => E α ω) = (fun α => c (.inl α)) := by
      funext ω
      apply propext
      constructor
      · intro h
        exact ⟨funext fun α => h (.inr α), funext fun α => h (.inl α)⟩
      · rintro ⟨h1, h2⟩ j
        cases j with
        | inl α => exact congrFun h2 α
        | inr α => exact congrFun h1 α
    have h_loc_16582 : thi_100 (fun ω => (fun α => E α ω) = (fun α => c (.inl α))) =
        ∏ α, thi_100 (fun ω => E α ω = c (.inl α)) := by
      rw [← h_loc_24041.2 (fun α => c (.inl α))]
      congr 1
      funext ω
      exact propext funext_iff
    have h_loc_13578 : thi_100 (fun ω => (fun α => V α ω) = (fun α => c (.inr α))) =
        ∏ α, thi_100 (fun ω => V α ω = c (.inr α)) := by
      have bounded_field_representation_one : ∀ α, thi_100 (fun ω => V α ω = c (.inr α)) = 1 / Fintype.card (Θ α) :=
        fun α => (h_loc_10340 α).2 (c (.inr α))
      rw [hV.2 (fun α => c (.inr α)), Finset.prod_congr rfl fun α _ => bounded_field_representation_one α, Fintype.card_pi]
      simp only [one_div, Nat.cast_prod, Finset.prod_inv_distrib]
    show thi_100 (fun ω => ∀ j, sum_observable_family E V j ω = c j) = ∏ j, thi_100 (fun ω => sum_observable_family E V j ω = c j)
    rw [exi_115, h_loc_15241.2.2 (fun α => c (.inr α)) (fun α => c (.inl α)), Fintype.prod_sum_type, h_loc_13578, h_loc_16582, mul_comm]
    rfl

end com_125.Field.Quantitative_1.FinitePlaceWeight
