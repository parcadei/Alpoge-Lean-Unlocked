module
public import P.SquareCornerBounds_M08298

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteTypeMeasure_2

open com_125 Ari_102 MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem finite_index_bounds_mono {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {y : Inv_100 w Γ} {R R' o : ℝ} (h : wit_102 y R o)
    (hR : R ≤ R') : wit_102 y R' o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, hd⟩

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteTypeMeasure_2
