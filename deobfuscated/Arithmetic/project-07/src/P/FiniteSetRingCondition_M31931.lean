module
public import P.LogDerivativeOneSubMonomial_M42823
public import P.ModularExpansionCondition_M70882

@[expose] public section

namespace Corollaries_1

open PowerSeries

theorem finite_set_ring_condition : power_series_euler_product_derivative := by
  intro A _ ι s a k e u hk hu
  rw [unit_series_derivative_identity, log_derivative_prod_zpow]
  congr 1
  ext n
  simp only [map_sum, coeff_C_mul, log_derivative_one_sub_monomial (hk _) (hu _), coeff_mk,
    mul_neg, Finset.sum_neg_distrib, neg_inj]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

end Corollaries_1
