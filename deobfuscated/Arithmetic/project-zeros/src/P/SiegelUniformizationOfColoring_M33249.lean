module

public import P.SmallRangeSequence_M22798

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticIndexPositivity
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily

variable {D : Type} [Fintype D] [DecidableEq D]

theorem siegel_uniformization_of_coloring {Θ Γ : Type} [Fintype Θ] [DecidableEq Θ] [Fintype Γ] [DecidableEq Γ] (W : characteristic_locus → Θ)
    (hW : siegel_uniformization_1 W) (h : Θ → Γ) (hH : siegel_uniformization_1 (fun o => h (W o))) :
    ∃ (Ξ : Type) (_ : Fintype Ξ) (C : Θ → Ξ), siegel_uniformization_1 (exi_114 (fun o => h (W o)) (fun o => C (W o))) ∧
      Function.Injective (fun θ => (h θ, C θ)) := by
  classical
  have hlo_133 : ∀ c : Γ, Fintype.card {t // h t = c} * Fintype.card Γ = Fintype.card Θ := by
    intro c
    have h1 := FiniteMeasureModels.uniform_event_pullback_eq hW (fun t => h t = c)
    rw [hH.2 c] at h1
    simp only [complex_function_condition_2.thi_100] at h1
    have hG : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos_iff.2 ⟨c⟩
    have hT : (Fintype.card Θ : ℝ) ≠ 0 := by
      intro h0
      rw [h0, div_zero] at h1
      exact (one_div_pos.2 hG).ne' h1
    have h2 : (Fintype.card {t // h t = c} : ℝ) * Fintype.card Γ = Fintype.card Θ := by
      field_simp at h1
      rw [h1, mul_comm, Fintype.card_subtype]
      convert rfl
    exact_mod_cast h2
  have hk : ∀ c : Γ, Fintype.card {t // h t = c} = Fintype.card Θ / Fintype.card Γ := fun c =>
    (Nat.div_eq_of_eq_mul_left (Fintype.card_pos_iff.2 ⟨c⟩) (hlo_133 c).symm).symm
  let e : Θ ≃ Γ × Fin (Fintype.card Θ / Fintype.card Γ) :=
    (Equiv.sigmaFiberEquiv h).symm.trans
      ((Equiv.sigmaCongrRight fun c => Fintype.equivFinOfCardEq (hk c)).trans
        (Equiv.sigmaEquivProd _ _))
  have he : ∀ θ, (e θ).1 = h θ := fun θ => rfl
  refine ⟨Fin (Fintype.card Θ / Fintype.card Γ), inferInstance, fun θ => (e θ).2, ?_, ?_⟩
  · have hU := FiniteMeasureModels.siegel_uniformization_comp_equiv hW e
    convert hU using 1
    funext o
    exact Prod.ext (he (W o)).symm rfl
  · intro a b hab
    apply e.injective
    exact Prod.ext ((he a).trans ((congrArg Prod.fst hab).trans (he b).symm)) (congrArg Prod.snd hab)

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticIndexPositivity

end
