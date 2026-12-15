import P.EvaluationLogHeightSum_M91223

noncomputable section
namespace w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth

namespace has_height_bound

theorem valuation_indicator {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) (p : Prop) [Decidable p] :
    z.val (if p then (1 : K) else 0) = if p then 1 else 0 := by
  split_ifs
  · simp only [w_arith.V.FieldValuedPoint.val, z.A.one_mem, ↓reduceDIte]
    exact z.φ.map_one
  · simp only [w_arith.V.FieldValuedPoint.val, z.A.zero_mem, ↓reduceDIte]
    exact z.φ.map_zero

end has_height_bound

theorem height_bound_2 : has_height_bound := by
  intro F _ 𝒢 κ γ e y he hy
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨l, hl⟩ := hy i
  have h := congrFun hg l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row, Germ.exists_complementary_rank_minor,
    Matrix.of_apply, Function.comp_apply, hl, 𝒢.dual, he.eq_iff, has_height_bound.valuation_indicator] at h
  simpa [he.eq_iff, hi] using h

end w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
