module
public import P.IdealHeightCondition_M68782

public section

namespace Corollaries_1

open Polynomial

theorem binary_polynomial_field_criterion : separable_derivative_bezout_condition := by
  intro R K _ _ _ _ _ f hf
  obtain ⟨a, b, hab⟩ := hf
  obtain ⟨s, hs, hsa⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) a
  obtain ⟨t, ht, denominator_mul_height_le_prod⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) b
  refine ⟨C t * IsLocalization.integerNormalization (nonZeroDivisors R) a,
    C s * IsLocalization.integerNormalization (nonZeroDivisors R) b, s * t,
    mul_ne_zero (nonZeroDivisors.ne_zero hs) (nonZeroDivisors.ne_zero ht), ?_⟩
  apply map_injective (algebraMap R K) (IsFractionRing.injective R K)
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hsa, denominator_mul_height_le_prod, ← derivative_map,
    Algebra.smul_def, Polynomial.algebraMap_apply, map_mul]
  linear_combination (C (algebraMap R K s) * C (algebraMap R K t)) * hab

end Corollaries_1
