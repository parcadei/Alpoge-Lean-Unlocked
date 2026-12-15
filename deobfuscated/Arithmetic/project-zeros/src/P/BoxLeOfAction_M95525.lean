module

public import P.PadicCoefficientPrecompEquiv_M65327
public import P.SquareCornerBounds_M08298
public import P.CombineResidueFamilies_M10520
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.ResidueClasses

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

theorem box_le_of_action {Γ₁ Γ₂ Θ : Type} [Fintype Γ₁] [Fintype Γ₂] [Fintype Θ] {act : Γ₂ → Θ → Γ₂}
    (L : Inv_100 w Γ₁) {R : Inv_100 w Γ₂} {y : Inv_100 w Θ} {β : ℝ} (h : Le act R y β) :
    Le (fun p c => (p.1, act p.2 c)) (Inv_100.box L R) y β := by
  have hb : ∀ c, Function.Bijective fun p : Γ₁ × Γ₂ => (p.1, act p.2 c) := fun c =>
    Function.Bijective.prodMap Function.bijective_id (h.1 c)
  have h0 : Le (fun p c => (p.1, act p.2 c)) (exi_108 Prod.fst (fst_satisfies_prime_condition (Φ := Γ₂)) L) (exists_bounded_local_ideal_expansion : Inv_100 w Θ) 0 := by
    refine ⟨hb, fun A X _ => ?_⟩
    simp [exi_108, Inv_100.exi_108, exists_bounded_local_ideal_expansion]
  have h1 : Le (fun p c => (p.1, act p.2 c)) (exi_108 Prod.snd (snd_projection_condition (Φ := Γ₁)) R) y β := by
    refine ⟨hb, fun A X h_le_5470 => ?_⟩
    have hu : siegel_uniformization_1 fun o => ((A o).2, X o) :=
      uniformization_comp_1 (snd_projection_condition (Φ := Γ₁)) _
        (uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv (Equiv.prodAssoc Γ₁ Γ₂ Θ)) _ h_le_5470)
    exact h.2 (fun o => (A o).2) X hu
  have h2 := le_of_square_corner_bounds (lintegral_le_of_exceptional_set h0 h1) (y' := y) (e := 0) (fun X _ => by simp [add, Inv_100.combine_siegel_families, exists_bounded_local_ideal_expansion])
  exact family_le_mono h2 (by simp)

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.ResidueClasses
