module
public import P.TopDifferentialForm_M06618

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open NumberField

theorem field_polynomial_transfer : number_field_polynomial_condition_2 := by
  refine ⟨?_, fun b hb h => hb ?_⟩
  · simp [w_arith.translated_modular_norm.number_field_log_bound]
  · have h' : ((b : 𝓞 ℚ) : ℚ) = 0 := by rw [h]; rfl
    exact_mod_cast h'

end w_arith.FinitePolynomialEstimates
