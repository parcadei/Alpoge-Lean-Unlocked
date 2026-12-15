module
public import P.NumberFieldExtensionProperty_M49231

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Asymptotics Filter

theorem eventual_finite_prime_estimate : prime_cardinality_bound_2 := by
  intro hpos h_loc_18314
  obtain ⟨C, hC⟩ := h_loc_18314 (1 / 6480) (by norm_num)
  refine ⟨hpos, fun X => ?_, ?_⟩
  · rcases le_total 1 X with hX | hX
    · exact (hC X hX).1
    · exact (hC 1 le_rfl).1.subset fun κ ⟨E, hE, hΔ, hN⟩ => ⟨E, hE, hΔ, hN.trans hX⟩
  · have h_le_3747 : (fun X : ℝ => X ^ (-(1 / 6480 : ℝ))) =o[atTop] fun _ => (1 : ℝ) :=
      (isLittleO_one_iff ℝ).2 (tendsto_rpow_neg_atTop (by norm_num))
    have hbound : (fun X : ℝ => ((szpiro_height_ball X).ncard : ℝ) -
        local_exponent_euler_product_constant * X ^ ((5 : ℝ) / 6)) =O[atTop]
        fun X : ℝ => X ^ (-(1 / 6480 : ℝ)) * X ^ ((5 : ℝ) / 6) := by
      refine IsBigO.of_bound C ((eventually_ge_atTop 1).mono fun X hX => ?_)
      have h_loc_24386 : 0 < X := zero_lt_one.trans_le hX
      have he : -(1 / 6480 : ℝ) + 5 / 6 = 5 / 6 - 1 / 3240 + 1 / 6480 := by norm_num
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Real.rpow_add h_loc_24386, he,
        abs_of_pos (Real.rpow_pos_of_pos h_loc_24386 _)]
      exact (hC X hX).2
    exact hbound.trans_isLittleO <| by
      simpa only [one_mul] using
        (h_le_3747.mul_isBigO (isBigO_refl (fun X : ℝ => X ^ ((5 : ℝ) / 6)) atTop)).const_mul_right
          hpos.ne'

end Corollaries_1.ConductorCount_1
