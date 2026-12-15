module
public import P.FiltrationSumTranslate_M92599
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.EventuallyNormSubFderivLeSecondVariabl_M49789

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem trace_observable_equivalence {Z : characteristic_locus → Γ} {E : characteristic_locus → Δ} (int_109 : siegel_uniformization_1 Z) (hE : siegel_uniformization_1 E) (h : observable_relation E Z) :
    ∃ (m : ℕ) (Y : characteristic_locus → Fin m), Indep E Y ∧ observable_relation (exi_114 E Y) Z ∧ observable_relation Z (exi_114 E Y) := by
  classical
  have hs : Function.Surjective Z := siegel_uniformization_1.surjective int_109
  set f : Γ → Δ := fun a => E (Function.surjInv hs a) with hf
  have h_loc_19097 : ∀ ω, E ω = f (Z ω) := fun ω => h _ _ (Function.surjInv_eq hs (Z ω)).symm
  have hΓ : 0 < Fintype.card Γ := Fintype.card_pos_iff.2 ⟨Z (Classical.arbitrary characteristic_locus)⟩
  have hΔ : 0 < Fintype.card Δ := Fintype.card_pos_iff.2 ⟨E (Classical.arbitrary characteristic_locus)⟩
  have hlo_133 : ∀ d, Fintype.card {a // f a = d} * Fintype.card Δ = Fintype.card Γ := by
    intro d
    have h1 : thi_100 (fun ω => E ω = d) = 1 / Fintype.card Δ := hE.2 d
    have h_loc_24996 : (fun ω => E ω = d) = fun ω => f (Z ω) = d := funext fun ω => by rw [h_loc_19097 ω]
    rw [h_loc_24996, uniform_event_pullback_eq int_109 (fun a => f a = d), complex_function_condition_2.thi_100] at h1
    rw [Fintype.card_subtype]
    have h_loc_13802 : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast hΓ
    have h_loc_23720 : (0 : ℝ) < Fintype.card Δ := by exact_mod_cast hΔ
    rw [div_eq_div_iff h_loc_13802.ne' h_loc_23720.ne', one_mul] at h1
    exact_mod_cast h1
  set m := Fintype.card Γ / Fintype.card Δ
  have hm : ∀ d, Fintype.card {a // f a = d} = m := fun d => Nat.eq_div_of_mul_eq_left hΔ.ne' (hlo_133 d)
  let e : ∀ d, {a // f a = d} ≃ Fin m := fun d => Fintype.equivFinOfCardEq (hm d)
  let Φ : Γ ≃ Δ × Fin m :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd Δ (Fin m)))
  have hΦ : ∀ a, (Φ a).1 = f a := fun a => rfl
  refine ⟨m, fun ω => (Φ (Z ω)).2, ?_, ?_, ?_⟩
  · have hp : exi_114 E (fun ω => (Φ (Z ω)).2) = fun ω => Φ (Z ω) := by
      funext ω
      exact Prod.ext (by rw [hΦ]; exact h_loc_19097 ω) rfl
    have hu : siegel_uniformization_1 (exi_114 E fun ω => (Φ (Z ω)).2) := by
      rw [hp]
      exact FiniteMeasureModels.siegel_uniformization_comp_equiv int_109 Φ
    exact (uniform_pair_iff.1 hu).2.2
  · intro ω ω' hω
    have : E ω = E ω' := h _ _ hω
    simp only [exi_114, Prod.mk.injEq]
    exact ⟨this, by rw [hω]⟩
  · intro ω ω' hω
    simp only [exi_114, Prod.mk.injEq] at hω
    apply Φ.injective
    refine Prod.ext ?_ hω.2
    rw [hΦ, hΦ, ← h_loc_19097, ← h_loc_19097]
    exact hω.1

end com_125.Cone
