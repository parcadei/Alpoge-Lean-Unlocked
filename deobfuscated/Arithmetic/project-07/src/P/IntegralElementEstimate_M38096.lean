module
public import P.WeightedCoordinateSumNonneg_M40328
public import P.MulHeightAlgebraMapEqPowFinrank_M91097
public import P.ArchimedeanHeightEstimate_M02847

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial w_arith.V AbcStatement_1 Corollaries_1.Curves_1

theorem integral_element_estimate : padic_coordinate_height_condition := by
  obtain ⟨C, hC, h⟩ := weighted_coordinate_height_bound
  refine ⟨C, hC, fun F _ _ a b x y hy hΔ => ⟨weighted_coordinate_sum_nonneg a b x, (h F a b x y hy hΔ).1,
    fun u hu => weighted_coordinate_sum_scale hu a b x, (h F a b x y hy hΔ).2, fun E _ _ f => ?_⟩⟩
  have h := normalized_log_height_comp f ![x ^ 6, a ^ 3, b ^ 2]
  have hf : f ∘ ![x ^ 6, a ^ 3, b ^ 2] = ![f x ^ 6, f a ^ 3, f b ^ 2] := by
    ext i; fin_cases i <;> simp
  rw [hf] at h
  simp only [weighted_coordinate_sum]
  rw [mul_comm (12 : ℝ), mul_comm (12 : ℝ), ← div_div, ← div_div, h]

end Corollaries_1.Integral
