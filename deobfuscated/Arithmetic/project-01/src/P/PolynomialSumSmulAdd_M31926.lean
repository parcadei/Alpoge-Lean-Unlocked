module
public import P.AbsoluteValueOfGaloisModel_M55297

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests
open Polynomial

namespace galois_model_extension_condition

theorem polynomial_sum_smul_add {d : ℕ} (c : ℚ) (u u' : Fin d → ℚ) :
    (∑ i, C ((c • u + u') i) * X ^ (i : ℕ)) =
      c • (∑ i, C (u i) * X ^ (i : ℕ)) + ∑ i, C (u' i) * X ^ (i : ℕ) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, C_add, C_mul, add_mul, Finset.sum_add_distrib,
    Finset.smul_sum, smul_eq_C_mul, mul_assoc]

end galois_model_extension_condition

theorem dedekind_extension_condition_holds_11 : galois_model_extension_condition := by
  intro F _ _ d x₀ c u u'
  simp only [w_arith.One.finsum_over_fiber_eq_base_add_ite]
  rw [galois_model_extension_condition.polynomial_sum_smul_add, map_add, map_smul, map_add, map_smul, Algebra.smul_def, eq_ratCast]
  ring

end w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests
