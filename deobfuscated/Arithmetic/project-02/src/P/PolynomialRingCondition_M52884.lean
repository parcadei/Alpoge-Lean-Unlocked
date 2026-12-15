import P.SumSqNormInnerMatrixMulVecEq_M26794

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module NumberField DynamicalSetting_1
open scoped Classical

namespace polynomial_ring_condition_1

def nonarchimedean_rpow (v : AbsoluteValue base_field ℝ) (wed_100 : IsNonarchimedean v) (s : ℝ) (hs : 0 < s) :
    AbsoluteValue base_field ℝ where
  toFun x := v x ^ s
  map_mul' x y := by
    simp only [map_mul]
    exact Real.mul_rpow (v.nonneg x) (v.nonneg y)
  nonneg' x := Real.rpow_nonneg (v.nonneg x) s
  eq_zero' x := by
    rw [Real.rpow_eq_zero (v.nonneg x) hs.ne']
    exact v.eq_zero
  add_le' x y := by
    have h1 : v (x + y) ^ s ≤ (max (v x) (v y)) ^ s :=
      Real.rpow_le_rpow (v.nonneg _) (wed_100 x y) hs.le
    have h2 : (max (v x) (v y)) ^ s ≤ v x ^ s + v y ^ s := by
      rcases le_total (v x) (v y) with h | h
      · rw [max_eq_right h]
        linarith [Real.rpow_nonneg (v.nonneg x) s]
      · rw [max_eq_left h]
        linarith [Real.rpow_nonneg (v.nonneg y) s]
    exact h1.trans h2

theorem nonarchimedean_rpow_apply (v : AbsoluteValue base_field ℝ) (wed_100 : IsNonarchimedean v) (s : ℝ) (hs : 0 < s)
    (x : base_field) : nonarchimedean_rpow v wed_100 s hs x = v x ^ s := rfl

end polynomial_ring_condition_1

theorem polynomial_ring_condition_1 : compatible_ring_elements := by
  intro F _ _ _ v l hA
  obtain ⟨wed_100, t, ht, h_ne_zero_17⟩ := hA
  refine ⟨polynomial_ring_condition_1.nonarchimedean_rpow v wed_100 t⁻¹ (inv_pos.mpr ht), fun a => ?_, fun a => ?_⟩
  · rw [polynomial_ring_condition_1.nonarchimedean_rpow_apply, h_ne_zero_17 a]
    exact Real.rpow_rpow_inv (AbsoluteValue.nonneg _ a) ht.ne'
  · rw [polynomial_ring_condition_1.nonarchimedean_rpow_apply]
    conv_lhs => rw [← Real.one_rpow t⁻¹]
    exact Real.rpow_le_rpow_iff (v.nonneg a) zero_le_one (inv_pos.mpr ht)

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
