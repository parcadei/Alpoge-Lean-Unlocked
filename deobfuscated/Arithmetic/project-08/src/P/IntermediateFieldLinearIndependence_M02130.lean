module

public import P.SequenceBound_M61491
import P.HeightMulLe_M31838

public section

namespace Corollaries_1.ArithmeticHeights_1

open AbcStatement_1 Corollaries_1.DedekindExtensions_1

private lemma cross_ratio_inversion {K : Type} [Field K] {a b c z : K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (bounded_integral_weighted_coeff : z ≠ c) :
    z = c + (c - b) / (product_expansion_of_local_factors a b c z * ((a - b) / (a - c)) - 1) := by
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h_le_8098 : a - c ≠ 0 := sub_ne_zero.mpr hac
  have h_le_7033 : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have h_ne_zero_473 : z - c ≠ 0 := sub_ne_zero.mpr bounded_integral_weighted_coeff
  have hw : product_expansion_of_local_factors a b c z * ((a - b) / (a - c)) - 1 = (c - b) / (z - c) := by
    unfold product_expansion_of_local_factors
    field_simp
    ring
  rw [hw, div_div_cancel₀ h_le_7033]
  ring

theorem intermediate_field_linear_independence_2 : local_factor_product_height_bound := by
  intro K _ _ a b c z hab hac hbc bounded_integral_weighted_coeff
  set w := product_expansion_of_local_factors a b c z
  set v := w * ((a - b) / (a - c))
  have wed_100 := height_mul_le_2 w ((a - b) / (a - c))
  have hd := height_div_le_2 (a - b) (a - c)
  have hv1 : ht (v - 1) ≤ ht v + Real.log 2 := by
    simpa [height_singleton_le] using height_sub_le_1 v 1
  have hq : ht ((c - b) / (v - 1)) ≤ ht (c - b) + ht (v - 1) := height_div_le_2 _ _
  have hz : ht z ≤ ht c + ht ((c - b) / (v - 1)) + Real.log 2 := by
    rw [cross_ratio_inversion hab hac hbc bounded_integral_weighted_coeff]
    exact ht_add_le _ _
  have hab' := height_sub_le_1 a b
  have h_le_8098 := height_sub_le_1 a c
  have h_le_7033 := height_sub_le_1 c b
  have ha := ht_nonneg_of_number_field a
  have hb := ht_nonneg_of_number_field b
  have hc := ht_nonneg_of_number_field c
  have exh_100 := Real.log_two_lt_d9
  linarith

end Corollaries_1.ArithmeticHeights_1
