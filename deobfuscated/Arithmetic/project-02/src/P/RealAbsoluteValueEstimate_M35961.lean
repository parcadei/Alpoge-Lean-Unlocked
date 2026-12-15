import P.PowMulMemOfSpanMulLe_M04593
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem finite_grid_zero_set (cl : Bou_101) (or : ideal_growth_bound) {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K]
    {X : Frame k K} {s : ℕ} {b : Fin s → k} (hb : PolynomialIdentityWitness X b) (L : ℕ) : (eq_zero_of_grid_vanishing X b L).Finite := by
  obtain ⟨-, -, -, h, -⟩ := or k K X s b hb
  refine (Set.finite_iUnion fun t : Fin s × Fin s × Fin (L + 1) => h (b t.1 + (t.2.2 : ℕ) * (b t.2.1 - b t.1))).subset ?_
  rintro y ⟨h1, -, i, j, l, hl, h2⟩
  exact Set.mem_iUnion.mpr ⟨(i, j, ⟨l, by omega⟩), h2 ▸ cl.field_extension_condition_31 k K y _ h1⟩

theorem real_absolute_value_estimate : local_height_condition_17 := by
  intro cl or k K _ _ _ _ X s b hb L
  obtain ⟨M, Q, -, hQ⟩ := (finite_grid_zero_set cl or hb L).fin_param
  exact ⟨M, Q, hQ⟩

end w_arith.ValuedFieldExtensions_5.Data_1
