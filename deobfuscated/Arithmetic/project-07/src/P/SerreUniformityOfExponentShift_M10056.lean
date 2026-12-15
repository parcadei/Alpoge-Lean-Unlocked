import P.SerreUniformityRatAbove_M51732
import P.FiniteValuationNeOne_M53374

open w_arith.siegel_family_valued_extension_condition.matrix_subgroup_condition

theorem w_arith.siegel_family_valued_extension_condition.matrix_subgroup_condition.serre_uniformity_of_exponent_shift {k l : ℕ} (hk : 12 * 5 + 90 = k) (hl : k + 11 = l) :
    SerreUniformityRatAbove_1 (2 ^ 2 ^ l) ∧ uniformity_bound_condition (2 ^ 2 ^ l) :=
  uniform_level_bound_and_curve_relation hk hl

theorem serre_uniformity_explicit_bound : SerreUniformityRatAbove_1 (2 ^ 2 ^ 161) :=
  (serre_uniformity_of_exponent_shift (k := 150) (l := 161) (by norm_num) (by norm_num)).1

theorem explicit_uniformity_bound : uniformity_bound_condition (2 ^ 2 ^ 161) :=
  (serre_uniformity_of_exponent_shift (k := 150) (l := 161) (by norm_num) (by norm_num)).2
