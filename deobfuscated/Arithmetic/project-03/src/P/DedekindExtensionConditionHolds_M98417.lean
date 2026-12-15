module
public import P.NormalizedPlaceMeasure_M38663

@[expose] public section

namespace w_arith.AbelianHeights_1

open NumberField Module

theorem dedekind_extension_condition_holds_7 : dedekind_extension_condition_7 := by
  intro F L _ _ _ _ _
  have h_loc_3154 :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hn : 0 < finrank F L := Module.finrank_pos
  have h_loc_10630 : 0 < finrank ℚ F := Module.finrank_pos
  have hN : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot))
  have hDF : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have h_loc_21774 : finrank ℚ L = finrank ℚ F * finrank F L := (Module.finrank_mul_finrank ℚ F L).symm
  have h_loc_16514 : |(discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) * |(discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, h_loc_3154]
    push_cast
    ring
  have h_loc_8655 : Real.log |(discr L : ℝ)| = Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)))
      + finrank F L * Real.log |(discr F : ℝ)| := by
    rw [h_loc_16514, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h_le_5243 : 0 ≤ Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L))) :=
    Real.log_natCast_nonneg _
  have h_loc_7831 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast h_loc_10630
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  rw [h_loc_8655, h_loc_21774]
  push_cast
  rw [div_le_div_iff₀ h_loc_7831 (mul_pos h_loc_7831 hn')]
  nlinarith [mul_nonneg h_le_5243 h_loc_7831.le]

end w_arith.AbelianHeights_1
