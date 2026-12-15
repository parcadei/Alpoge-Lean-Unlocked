module
public import P.IntermediateFieldPolynomialCondition_M82164

@[expose] public section

noncomputable section

namespace w_arith.IntegralWeierstrassModels_2

open NumberField IsDedekindDomain

private theorem with_zero_log_comparisons {a : WithZero (Multiplicative ℤ)} (ha : a ≠ 0) :
    (a ≤ 1 ↔ WithZero.log a ≤ 0) ∧ (a = 1 ↔ WithZero.log a = 0) ∧
      (a < 1 ↔ WithZero.log a < 0) := by
  have h := WithZero.exp_log ha
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← h, ← WithZero.exp_zero]
    exact WithZero.exp_le_exp
  · conv_lhs => rw [← h, ← WithZero.exp_zero]
    exact WithZero.exp_inj
  · conv_lhs => rw [← h, ← WithZero.exp_zero]
    exact WithZero.exp_lt_exp

theorem finite_place_valuation_iff_order : valuation_comparisons_iff_order_sign := by
  intro F _ _ v x hx
  have wed_100 : v.valuation F x ≠ 0 := by simpa using hx
  obtain ⟨h1, h2, h3⟩ := with_zero_log_comparisons wed_100
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩ <;> simp [finite_place_order]

end w_arith.IntegralWeierstrassModels_2
