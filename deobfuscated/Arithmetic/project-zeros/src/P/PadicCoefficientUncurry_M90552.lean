module

public import P.Eval2PderivSumSmulMap_M00513
public import P.NegMulErrorBound_M48366
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.ModularDistribution_5

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

theorem padic_coefficient_uncurry {Γ₀ h_loc_24364 : Type} [Fintype Γ₀] [Fintype h_loc_24364] {f : Γ₀ → h_loc_24364 → Γ₀}
    (hf : ∀ d, Function.Bijective fun a => f a d) : padic_coefficient_condition (fun p : Γ₀ × h_loc_24364 => f p.1 p.2) := by
  intro c
  have e : {p : Γ₀ × h_loc_24364 // f p.1 p.2 = c} ≃ h_loc_24364 :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨(((hf d).2 c).choose, d), ((hf d).2 c).choose_spec⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, hp⟩
        apply Subtype.ext
        exact Prod.ext ((hf d).1 (((hf d).2 c).choose_spec.trans hp.symm)) rfl
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem le_of_analytic_bounds {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {act : Γ → Δ → Γ} {act' : Γ' → Δ' → Γ'} {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ S Λ e τ : ℝ}
    (h : Le act ξ y δ) (hξ : dist_le_of_observable_family_close ξ S Λ e) (h_le_4907 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (g₁ : Γ' → Γ) (hg₁ : padic_coefficient_condition g₁) (g₂ : Δ' → Δ) (hg₂ : padic_coefficient_condition g₂)
    (h_loc_16211 : ∀ d, Function.Bijective fun a => act' a d)
    (hU : ∀ (P : characteristic_locus → Γ') (R : characteristic_locus → Δ'), siegel_uniformization_1 (fun o => (P o, R o)) →
      siegel_uniformization_1 (fun o => (g₁ (P o), g₂ (R o))))
    (hw : ∀ (P : characteristic_locus → Γ') (R : characteristic_locus → Δ'), siegel_uniformization_1 (fun o => (P o, R o)) →
      thi_100 (fun o => g₁ (act' (P o) (R o)) ≠ act (g₁ (P o)) (g₂ (R o))) ≤ τ) :
    Le act' (exi_108 g₁ hg₁ ξ) (exi_108 g₂ hg₂ y) (δ + e + Λ * int_to_lex_product τ S) := by
  refine ⟨h_loc_16211, fun P R hPR => ?_⟩
  have h_le_5470 := hU P R hPR
  have h1 := h.2 (fun o => g₁ (P o)) (fun o => g₂ (R o)) h_le_5470
  have hX1 : siegel_uniformization_1 fun o => act (g₁ (P o)) (g₂ (R o)) :=
    uniformization_comp_1 (padic_coefficient_uncurry h.1) (fun o => (g₁ (P o), g₂ (R o))) h_le_5470
  have hX2 : siegel_uniformization_1 fun o => g₁ (act' (P o) (R o)) :=
    uniformization_comp_1 hg₁ _ (uniformization_comp_1 (padic_coefficient_uncurry h_loc_16211) (fun o => (P o, R o)) hPR)
  have hm := hξ _ _ hX2 hX1 τ h_le_4907 hτ1 (hw P R hPR)
  show dist (ξ.Y (fun o => g₁ (P o)) ⊞₂ y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => g₁ (act' (P o) (R o))) ⊞₂ y.Y (fun o => g₂ (R o))) ≤ δ + e + Λ * int_to_lex_product τ S
  have h3 := MetricCone.dist_translate_scaled_sum (ξ.Y (fun o => act (g₁ (P o)) (g₂ (R o)))) (y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => g₁ (act' (P o) (R o)))) (y.Y (fun o => g₂ (R o)))
  rw [dist_self, add_zero] at h3
  linarith [dist_triangle (ξ.Y (fun o => g₁ (P o)) ⊞₂ y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => act (g₁ (P o)) (g₂ (R o))) ⊞₂ y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => g₁ (act' (P o) (R o))) ⊞₂ y.Y (fun o => g₂ (R o))),
    dist_comm (ξ.Y (fun o => act (g₁ (P o)) (g₂ (R o)))) (ξ.Y (fun o => g₁ (act' (P o) (R o))))]

end ExtendedRiemannHypothesis_1.complex_period_condition.ModularDistribution_5
