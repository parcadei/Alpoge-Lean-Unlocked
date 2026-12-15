module
public import P.PolynomialLogBound_M17103

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
open Polynomial w_arith.FiniteIndexFilters.ExplicitInequalities_1

theorem natural_parameter_estimate_of_log_growth (hE : polynomial_log_bound_1) (hL : logarithmic_growth_condition_1) (hP : polynomial_log_condition) :
    natural_parameter_estimate := by
  intro T hT f hsep H n hH a b hab eva_108
  have h_loc_1568 : (0 : ℝ) ≤ (AbcStatement_1.naturalRadical_1 (b * Corollaries_1.differential_exactness f a b).natAbs : ℝ) := Nat.cast_nonneg _
  rcases le_or_gt f.natDegree 1 with hd | hd
  · have hK : (1 : ℝ) ≤ (recursive_parameter_bound_2 T f.natDegree H n : ℝ) := by
      unfold recursive_parameter_bound_2
      exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
    calc max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1))
        ≤ (AbcStatement_1.naturalRadical_1 (b * Corollaries_1.differential_exactness f a b).natAbs : ℝ) := hL f hd n a b eva_108
      _ ≤ (recursive_parameter_bound_2 T f.natDegree H n : ℝ) *
            (AbcStatement_1.naturalRadical_1 (b * Corollaries_1.differential_exactness f a b).natAbs : ℝ) := le_mul_of_one_le_left h_loc_1568 hK
  · calc max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1))
        ≤ Real.exp (((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * T (f.natDegree + 1) n * (1 + Real.log H)) *
            (AbcStatement_1.naturalRadical_1 (b * Corollaries_1.differential_exactness f a b).natAbs : ℝ) := hE T hT f hsep hd H n hH a b hab eva_108
      _ ≤ (recursive_parameter_bound_2 T f.natDegree H n : ℝ) *
            (AbcStatement_1.naturalRadical_1 (b * Corollaries_1.differential_exactness f a b).natAbs : ℝ) :=
        mul_le_mul_of_nonneg_right (hP f.natDegree H (T (f.natDegree + 1) n) n) h_loc_1568

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
