module

public import P.PrimeConditionChangePoint_M58295

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.ExtendedMeasure

open Ari_102

theorem bounded_of_tendsto {T : Closed_1} {x : ℕ → T.toCommensurableSublatticeFamily.X} {x₀ : T.toCommensurableSublatticeFamily.X}
    (hx : Tendsto x atTop (𝓝 x₀)) {φ : ℝ} (hb : ∀ k, T.Bounded_1 (x k).pt.1 φ) :
    T.Bounded_1 x₀.pt.1 φ := by
  have hd : Tendsto (fun k => ENNReal.ofReal (dist (x k) x₀)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_iff_dist_tendsto_zero.mp hx)
  have hrel : ∀ k, T.rel (x k).pt.1 x₀.pt.1 ≤ ENNReal.ofReal (dist (x k) x₀) ∧
      T.rel x₀.pt.1 (x k).pt.1 ≤ ENNReal.ofReal (dist (x k) x₀) := fun k =>
    ⟨(ENNReal.le_ofReal_iff_toReal_le (CommensurableSublatticeFamily.rel_ne_top_of_generic_fiberwise (x k).pt x₀.pt) dist_nonneg).mpr
        (Closed_1.rel_to_real_le_dist (x k) x₀),
      (ENNReal.le_ofReal_iff_toReal_le (CommensurableSublatticeFamily.rel_ne_top_of_generic_fiberwise x₀.pt (x k).pt) dist_nonneg).mpr
        (by rw [dist_comm]; exact Closed_1.rel_to_real_le_dist x₀ (x k))⟩
  constructor
  · apply T.strict
    refine le_antisymm (ge_of_tendsto' hd fun k => ?_) zero_le
    calc T.rel (T.exists_uniform_valuation_bound_of_is_algebraic φ T.o) x₀.pt.1
        ≤ T.rel (T.exists_uniform_valuation_bound_of_is_algebraic φ T.o) (x k).pt.1 + T.rel (x k).pt.1 x₀.pt.1 :=
          RelativeSubmoduleMeasure.rel_triangle_1 _ _ _ _
      _ = T.rel (x k).pt.1 x₀.pt.1 := by rw [T.ree_100 (hb k).1, zero_add]
      _ ≤ _ := (hrel k).1
  · apply T.strict
    refine le_antisymm (ge_of_tendsto' hd fun k => ?_) zero_le
    calc T.rel x₀.pt.1 (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) T.o)
        ≤ T.rel x₀.pt.1 (x k).pt.1 + T.rel (x k).pt.1 (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) T.o) :=
          RelativeSubmoduleMeasure.rel_triangle_1 _ _ _ _
      _ = T.rel x₀.pt.1 (x k).pt.1 := by rw [T.ree_100 (hb k).2, add_zero]
      _ ≤ _ := (hrel k).2

end ExtendedRiemannHypothesis_1.Sub_100.ExtendedMeasure
