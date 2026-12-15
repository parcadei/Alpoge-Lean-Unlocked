module
public import P.PrimeFamilyBound_M61266
public import P.UniformIntegerCondition_M02737
public import P.ExistsSparseDigitExpansion_M20053

@[expose] public section

namespace Corollaries_1

theorem prime_finset_implication (h : prime_set_computability) : computable_prime_family_condition :=
  fun κ C hN ↦ h κ C hN finite_count_estimate

theorem prime_bound_of_natural_estimate (h : prime_set_computability)
    (hP : effective_prime_set_condition) : effective_prime_set_bound :=
  fun κ C hN ↦ hP _ _ (prime_finset_implication h κ C hN)

theorem prime_count_of_natural_bound (h : prime_set_computability)
    (hP : computable_prime_bound_1) : prime_enumeration_condition :=
  fun κ C hN ↦ hP _ _ (prime_finset_implication h κ C hN)

theorem combined_bound_of_estimates (h : auxiliary_bound_condition_4)
    (hM : effective_bound_condition_3) : uniform_bound_condition :=
  fun M₁ hB ↦ hM _ (h M₁ hB)

end Corollaries_1
