module

public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteIndexData.FiniteModelMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {Γ Γ' Δ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Δ]

theorem coefficient_condition_prod_id {A B Y : Type} [Fintype A] [Fintype B] [Fintype Y] {f : A → B}
    (hf : padic_coefficient_condition f) : padic_coefficient_condition (Prod.map f (id : Y → Y)) := by
  rintro ⟨s, y⟩
  let e : {p : A × Y // Prod.map f id p = (s, y)} ≃ {a // f a = s} :=
    { toFun := fun p => ⟨p.1.1, congrArg Prod.fst p.2⟩
      invFun := fun a => ⟨(a.1, y), by simp [a.2]⟩
      left_inv := fun p => by
        obtain ⟨⟨a, y'⟩, hp⟩ := p
        have hy : y' = y := congrArg Prod.snd hp
        subst hy
        rfl
      right_inv := fun a => rfl }
  rw [Nat.card_congr e, Fintype.card_prod, Fintype.card_prod, ← mul_assoc, hf s]

theorem equivariant_bijection_transfer {act : Γ → Δ → Γ} {act' : Γ' → Δ → Γ'} {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ : ℝ}
    (h : Le act ξ y δ) {f : Γ' → Γ} (hf : padic_coefficient_condition f) (hbij : ∀ d, Function.Bijective fun a => act' a d)
    (hcomm : ∀ a d, f (act' a d) = act (f a) d) : Le act' (exi_108 f hf ξ) y δ := by
  refine ⟨hbij, fun A X h_le_5470 => ?_⟩
  have hU : siegel_uniformization_1 fun o => (f (A o), X o) := siegel_uniformization_1.comp h_le_5470 (coefficient_condition_prod_id (Y := Δ) hf)
  have h3 := h.2 (fun o => f (A o)) X hU
  show dist (ξ.Y (fun o => f (A o)) ⊞₂ y.Y X) (ξ.Y (fun o => f (act' (A o) (X o))) ⊞₂ y.Y X) ≤ δ
  simp only [hcomm]
  exact h3

theorem invariant_family_comparison_zero {Θ : Type} [Fintype Θ] {act : Γ → Δ → Γ}
    (hbij : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (hφ : ∀ a d, φ (act a d) = φ a) :
    Le act (square_corner_bounds_map ρ φ (exists_bounded_local_ideal_expansion : Inv_100 w Γ)) (exists_bounded_local_ideal_expansion : Inv_100 w Δ) 0 := by
  refine ⟨hbij, fun A X _ => ?_⟩
  have hY : (square_corner_bounds_map ρ φ (exists_bounded_local_ideal_expansion : Inv_100 w Γ)).Y (fun o => act (A o) (X o)) = (square_corner_bounds_map ρ φ (exists_bounded_local_ideal_expansion : Inv_100 w Γ)).Y A := by
    show (exists_bounded_local_ideal_expansion : Inv_100 w Γ).Y (fun o => act (A o) (X o)) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => φ (act (A o) (X o))) =
      (exists_bounded_local_ideal_expansion : Inv_100 w Γ).Y A ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => φ (A o))
    simp only [hφ]
    rfl
  rw [hY, dist_self]

end ExtendedRiemannHypothesis_1.FiniteIndexData.FiniteModelMeasure
