module
public import P.PolynomialLocalCondition_M36394

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
open NumberField

theorem number_field_prime_condition_32 : constant_coeff_ne_zero_of_norm_not_dvd := by
  intro F _ _ d p _ σ x height_bound_prod hx i
  have hN : ((Algebra.norm ℤ x : ℤ) : Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) ≠ 0 := by
    rwa [Ne, CharP.intCast_eq_zero_iff (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) p]
  have hc : WittVector.constantCoeff (∏ j, σ j x) ≠ 0 := by
    rw [height_bound_prod x, map_intCast]
    exact hN
  rw [map_prod, Finset.prod_ne_zero_iff] at hc
  simpa [WittVector.constantCoeff_apply] using hc i (Finset.mem_univ i)

end w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
