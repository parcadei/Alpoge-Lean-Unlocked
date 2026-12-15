module
public import P.FiniteEvaluationCondition_M00949

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1

theorem integer_bound_of_modular_roots (hR : roots_mod_pow_bound) (hO : finite_evaluation_condition) : finite_polynomial_bound_7 := by
  intro f H k hsep exists_weighted_homogeneous_monic_relation hH hk d hd
  have exists_normalized_moment_derivative : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd.ne_zero
  have hρ : (polynomial_complexity f (d ^ k) : ℝ) ≤
      (polynomial_height_complexity_bound f.natDegree H k : ℝ) * (f.natDegree : ℝ) ^ d.primeFactors.card := by
    exact_mod_cast hR f H k hsep exists_weighted_homogeneous_monic_relation hH hk d hd
  have hω : (f.natDegree : ℝ) ^ d.primeFactors.card ≤
      (two_parameter_polynomial_degree_bound f.natDegree 100 : ℝ) * (d : ℝ) ^ (1 / (100 : ℝ)) := by
    have h := hO f.natDegree 100 d (by norm_num) exists_normalized_moment_derivative
    simpa only [Nat.cast_ofNat] using h
  calc (polynomial_complexity f (d ^ k) : ℝ)
      ≤ (polynomial_height_complexity_bound f.natDegree H k : ℝ) * (f.natDegree : ℝ) ^ d.primeFactors.card := hρ
    _ ≤ (polynomial_height_complexity_bound f.natDegree H k : ℝ) * ((two_parameter_polynomial_degree_bound f.natDegree 100 : ℝ) * (d : ℝ) ^ (1 / (100 : ℝ))) :=
        mul_le_mul_of_nonneg_left hω (Nat.cast_nonneg _)
    _ = ((polynomial_height_complexity_bound f.natDegree H k * two_parameter_polynomial_degree_bound f.natDegree 100 : ℕ) : ℝ) * (d : ℝ) ^ (1 / (100 : ℝ)) := by
        push_cast; ring

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
