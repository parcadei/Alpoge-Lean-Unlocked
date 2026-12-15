module
public import P.IsDedekindBound_M41487

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open AbcStatement_1

private theorem height_rat_cast (F : Type) [Field F] [NumberField F] (q : ℚ) :
    ht (q : F) = Real.log (Height.mulHeight₁ q) := by
  rw [← eq_ratCast (algebraMap ℚ F) q, height_algebra_map, ht, Module.finrank_self, Nat.cast_one,
    div_one, Height.logHeight₁_eq_log_mulHeight₁]

theorem rat_cast_height_parameter_bounds : arithmetic_place_condition_1 := by
  intro F _ _ q g
  have hpos : 0 < Height.mulHeight₁ q := zero_lt_one.trans_le (Height.one_le_mulHeight₁ q)
  rw [height_rat_cast]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (Real.log_le_log hpos (rational_parameter_condition.rational_parameter_iff_height_le.mp h)).trans
      (Real.log_le_self (Nat.cast_nonneg g))
  · rw [rational_parameter_condition.rational_parameter_iff_height_le, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_le_iff_le_exp hpos] at h
    refine h.trans ?_
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) g

end Corollaries_1.NumberFieldPolynomials_4
