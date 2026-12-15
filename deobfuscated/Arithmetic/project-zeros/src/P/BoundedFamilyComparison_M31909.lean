module

public import P.HypersurfacePresentationInr_M57269
public import P.SquareCornerBounds_M08298

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace LocalMeasures_1

theorem distance_sum_bound {X σ : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (u v : σ → X) (l : List σ) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun k => dist (u k) (v k)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

theorem bounded_family_comparison {X σ : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (s : Finset σ) (u v : σ → X) :
    dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  exact distance_sum_bound u v s.toList

theorem siegel_uniformization_inl {α β Γ Φ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype Γ]
    [Fintype Φ] (Z : characteristic_locus → (α ⊕ β → Γ) × Φ) (int_109 : siegel_uniformization_1 Z) : siegel_uniformization_1 fun o a => (Z o).1 (Sum.inl a) := by
  have h₁ := ExtendedRiemannHypothesis_1.FiniteIndexData.uniformization_comp_1 ExtendedRiemannHypothesis_1.FiniteIndexData.fst_satisfies_prime_condition Z int_109
  have h₂ := ExtendedRiemannHypothesis_1.FiniteIndexData.uniformization_comp_1 (ExtendedRiemannHypothesis_1.FiniteIndexData.uniform_fibers_of_equiv (Equiv.sumArrowEquivProdArrow α β Γ)) _ h₁
  exact ExtendedRiemannHypothesis_1.FiniteIndexData.uniformization_comp_1 ExtendedRiemannHypothesis_1.FiniteIndexData.fst_satisfies_prime_condition _ h₂

end LocalMeasures_1

end ExtendedRiemannHypothesis_1
