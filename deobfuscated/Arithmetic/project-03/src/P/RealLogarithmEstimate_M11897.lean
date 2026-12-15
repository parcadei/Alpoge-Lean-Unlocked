module
public import P.PolynomialAtlasIndexCondition_M01166

public section

namespace w_arith.scalar_extension_condition_1.FramePoleData

theorem real_logarithm_estimate_1 : place_family_condition := by
  intro s x R hs hs1 hx hR
  have hL : Real.log s < 0 := Real.log_neg hs hs1
  set y := Real.log x / Real.log s with hy
  have hyR : |y| ≤ R := by
    rw [hy, abs_div, div_le_iff₀ (abs_pos.mpr hL.ne)]
    exact hR
  have hfl := Int.floor_le y
  have hlt := Int.lt_floor_add_one y
  have ten_101 : 0 < s ^ (-⌊y⌋) := zpow_pos hs _
  have exh_100 : Real.log (x * s ^ (-⌊y⌋)) = Real.log x - ⌊y⌋ * Real.log s := by
    rw [Real.log_mul hx.ne' ten_101.ne', Real.log_zpow]
    push_cast
    ring
  have hxy : Real.log x = y * Real.log s := by
    rw [hy, div_mul_cancel₀ _ hL.ne]
  refine ⟨⌊y⌋, ?_, ?_, ?_⟩
  · rw [abs_le] at hyR ⊢
    constructor
    · exact Int.le_floor.mpr (by push_cast; linarith)
    · exact_mod_cast hfl.trans hyR.2
  · rw [← Real.log_le_log_iff hs (mul_pos hx ten_101), exh_100, hxy]
    nlinarith
  · rw [← Real.log_nonpos_iff (mul_pos hx ten_101).le, exh_100, hxy]
    nlinarith

end w_arith.scalar_extension_condition_1.FramePoleData
