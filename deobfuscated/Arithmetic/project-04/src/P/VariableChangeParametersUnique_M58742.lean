module
public import P.IsScalarMatrix_M39924

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open Corollaries_1 AbcStatement_1 NumberField Module Matrix
open scoped MatrixGroups Classical

theorem variable_change_parameters_unique {K : Type} [Field K] [CharZero K] {V W : WeierstrassCurve K}
    (hc₄ : V.c₄ ≠ 0) (h_loc_21644 : V.c₆ ≠ 0) {C C' : WeierstrassCurve.VariableChange K} (h : C • V = W)
    (h' : C' • V = W) : (C'.u : K) ^ 2 = (C.u : K) ^ 2 ∧ C'.r = C.r := by
  have h_loc_12429 : C • V = C' • V := h.trans h'.symm
  have h4 := congrArg WeierstrassCurve.c₄ h_loc_12429
  have abv_100 := congrArg WeierstrassCurve.c₆ h_loc_12429
  have h2 := congrArg WeierstrassCurve.b₂ h_loc_12429
  simp only [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_c₆,
    WeierstrassCurve.variableChange_b₂, Units.val_inv_eq_inv_val] at h4 abv_100 h2
  have hx0 : ((C.u : K)⁻¹) ≠ 0 := inv_ne_zero C.u.ne_zero
  have hy0 : ((C'.u : K)⁻¹) ≠ 0 := inv_ne_zero C'.u.ne_zero
  have finite_prime_condition_of_max_valuation_diff : ((C.u : K)⁻¹) ^ 4 = ((C'.u : K)⁻¹) ^ 4 := mul_right_cancel₀ hc₄ h4
  have eval_zero_combination_eq_sq : ((C.u : K)⁻¹) ^ 6 = ((C'.u : K)⁻¹) ^ 6 := mul_right_cancel₀ h_loc_21644 abv_100
  have e2 : ((C.u : K)⁻¹) ^ 2 = ((C'.u : K)⁻¹) ^ 2 := by
    refine mul_right_cancel₀ (pow_ne_zero 4 hx0) ?_
    calc ((C.u : K)⁻¹) ^ 2 * ((C.u : K)⁻¹) ^ 4 = ((C.u : K)⁻¹) ^ 6 := by ring
      _ = ((C'.u : K)⁻¹) ^ 6 := eval_zero_combination_eq_sq
      _ = ((C'.u : K)⁻¹) ^ 2 * ((C'.u : K)⁻¹) ^ 4 := by ring
      _ = ((C'.u : K)⁻¹) ^ 2 * ((C.u : K)⁻¹) ^ 4 := by rw [finite_prime_condition_of_max_valuation_diff]
  refine ⟨?_, ?_⟩
  · rw [inv_pow, inv_pow, _root_.inv_inj] at e2
    exact e2.symm
  · rw [e2] at h2
    have hb := mul_left_cancel₀ (pow_ne_zero 2 hy0) h2
    have h12 : (12 : K) ≠ 0 := by norm_num
    exact mul_left_cancel₀ h12 (by linear_combination -hb)

end Corollaries_1.SubspaceDegree
