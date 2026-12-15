import P.ExistsChartForParameterFiber_M53953
import P.LogHeightLeSumLogHeight_M49236

noncomputable section

namespace w_arith.ExtensionMatrices.PolynomialHeight

open NumberField Height Module AbcStatement_1

variable {ι F : Type} [Field F] [NumberField F]

theorem archimedean_height_estimate_1 [Finite ι] (y : ι → F) (a b : ι) : logHeight₁ (y a / y b) ≤ logHeight y := by
  rw [logHeight₁_div_eq_logHeight]
  have h := logHeight_comp_le ![a, b] y
  have e : y ∘ ![a, b] = ![y a, y b] := by
    funext i
    fin_cases i <;> simp
  rwa [e] at h

theorem log_height_le_sum_1 [Fintype ι] (t : ι → F) : logHeight t ≤ ∑ a, logHeight₁ (t a) := by
  have h := w_arith.V.Bounded_1.log_height_le_sum_log_height (t ∘ (Fintype.equivFin ι).symm)
  rw [logHeight_comp_equiv] at h
  exact h.trans_eq (Equiv.sum_comp (Fintype.equivFin ι).symm fun a => logHeight₁ (t a))

theorem log_height_eq_finrank_mul_height_1 (x : F) : logHeight₁ x = finrank ℚ F * ht x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  unfold ht
  rw [mul_comm]
  exact (div_mul_cancel₀ _ hd.ne').symm

end w_arith.ExtensionMatrices.PolynomialHeight
