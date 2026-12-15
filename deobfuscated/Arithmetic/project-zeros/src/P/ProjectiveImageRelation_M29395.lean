module
public import P.SquareCornerBounds_M08298
public import P.IndepCoordRestrict_M21759

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteIndexData.FiniteMassLowerBound

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

private theorem action_pair_uniformization {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d)
    {A : characteristic_locus → Γ} {X : characteristic_locus → Δ} (h : siegel_uniformization_1 fun o => (A o, X o)) :
    siegel_uniformization_1 fun o => (act (A o) (X o), X o) := by
  have hf : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, rfl⟩
    rintro ⟨a, d⟩ ⟨a', d'⟩ hh
    simp only [Prod.mk.injEq] at hh ⊢
    obtain ⟨h1, rfl⟩ := hh
    exact ⟨(hb d).1 h1, rfl⟩
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv h (Equiv.ofBijective _ hf)

theorem projective_image_relation {act : Γ → Δ → Γ} {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ) (θ : ℝ≥0) :
    Le act (global_bound_of_projective_image θ ξ) (global_bound_of_projective_image θ y) δ := by
  refine ⟨h.1, fun A X h_le_5470 => ?_⟩
  have h_loc_16997 := action_pair_uniformization h.1 h_le_5470
  have e1 := FiniteIndexData.parameter_sum_bound θ ξ y A X h_le_5470
  have e2 := FiniteIndexData.parameter_sum_bound θ ξ y (fun o => act (A o) (X o)) X h_loc_16997
  have ist_101 := (Inv_100.bounded_uniform_parameter ξ y _ h_le_5470).parameter_condition_of_local h_le_5470.1
  have ite_101 := (Inv_100.bounded_uniform_parameter ξ y _ h_loc_16997).parameter_condition_of_local h_loc_16997.1
  show dist (mat_100 w.A.toNormalizedMeasureAction θ (ξ.Y A) ⊞₂ mat_100 w.A.toNormalizedMeasureAction θ (y.Y X))
      (mat_100 w.A.toNormalizedMeasureAction θ (ξ.Y fun o => act (A o) (X o)) ⊞₂ mat_100 w.A.toNormalizedMeasureAction θ (y.Y X)) ≤ δ
  rw [← e1, ← e2]
  exact (dist_local_mean_le ist_101 ite_101 θ).trans (h.2 A X h_le_5470)

end ExtendedRiemannHypothesis_1.FiniteIndexData.FiniteMassLowerBound
