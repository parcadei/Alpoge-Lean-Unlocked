import P.BinaryFormShearLaws_M99866

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial NumberField IsDedekindDomain

namespace ridout_polynomial_reduction_1

variable {F : Type} [Field F] [NumberField F]

theorem int_valuation_add_nat_mul_le (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    v.intValuation (x + j * y) ≤ max (v.intValuation x) (v.intValuation y) := by
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [map_mul]
  exact mul_le_of_le_one_left' (v.intValuation_le_one _)

theorem max_int_valuation_add_mul (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    max (v.intValuation (x + j * y)) (v.intValuation y) = max (v.intValuation x) (v.intValuation y) := by
  refine le_antisymm (max_le (int_valuation_add_nat_mul_le v j x y) (le_max_right _ _)) (max_le ?_ (le_max_right _ _))
  have h := int_valuation_add_nat_mul_le v j (x + j * y) (-y)
  rw [Valuation.map_neg] at h
  simpa using h

end ridout_polynomial_reduction_1

open ridout_polynomial_reduction_1 in
theorem ridout_polynomial_reduction : ridout_polynomial_reduction_1 := by
  intro hS F _ _ q G j x y
  have com_102 := (hS (𝓞 F) (j : 𝓞 F) G).2.1 x y
  unfold binary_eval_weight
  simp only [com_102, max_int_valuation_add_mul]

end w_arith.ridout_form_condition
