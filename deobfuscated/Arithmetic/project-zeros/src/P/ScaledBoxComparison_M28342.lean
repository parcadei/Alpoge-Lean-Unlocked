module
public import P.FiniteMeasureScaleBounds_M03453

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

theorem scaled_box_comparison {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q₂ Q measure_index_size : ℕ} [NeZero Q₂] [NeZero Q] [NeZero measure_index_size]
    (B' : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q) (Z : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size)
    (hU : siegel_uniformization_1 fun o => (B' o, Z o)) :
    ∃ A : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂, siegel_uniformization_1 fun o => (A o, (B' o, Z o)) := by
  obtain ⟨E, hE, hI⟩ := Ari_102.PrimeLocalAnalysis.exists_independent_subset_rank_bound (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂) hU.1
  exact ⟨E, uniform_pair_iff.2 ⟨hE, hU, hI⟩⟩

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures
