module
public import P.PolynomialLogBound_M17103

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
open Polynomial w_arith.FiniteIndexFilters.ExplicitInequalities_1

theorem polynomial_estimate_of_log_growth (hE : polynomial_log_bound_1) (hL : logarithmic_growth_condition_1) (hM : exp_log_le_pow) :
    polynomial_integer_estimate := by
  intro T hT q n f hsep hq H hle_122 hH a b hab eva_108
  subst hq
  have h_loc_1568 : (0 : ℝ) ≤ (AbcStatement_1.naturalRadical_1 (b * Corollaries_1.differential_exactness f a b).natAbs : ℝ) := Nat.cast_nonneg _
  unfold polynomial_iteration_bound
  rcases le_or_gt f.natDegree 1 with hd | hd
  · have bounded_field_representation_one : (1 : ℝ) ≤ (H : ℝ) ^ (3 * f.natDegree * T (f.natDegree + 1) n) :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ H))
    calc _ ≤ (AbcStatement_1.naturalRadical_1 (b * Corollaries_1.differential_exactness f a b).natAbs : ℝ) := hL f hd n a b eva_108
      _ = 1 * (AbcStatement_1.naturalRadical_1 (b * Corollaries_1.differential_exactness f a b).natAbs : ℝ) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right bounded_field_representation_one h_loc_1568
  · calc _ ≤ _ := hE T hT f hsep hd H n hH a b hab eva_108
      _ ≤ _ := mul_le_mul_of_nonneg_right (hM f.natDegree H (T (f.natDegree + 1) n) n hle_122) h_loc_1568

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
