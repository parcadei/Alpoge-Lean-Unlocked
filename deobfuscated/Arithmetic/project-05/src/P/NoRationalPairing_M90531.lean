import P.ModelLiftingPrinciples_M37896
import P.ValuationMonomialLtComparison_M48583
import P.ExistsIntegerMulOfDenDvd_M15143

namespace w_arith.Deduction_1.RationalValues_1

theorem no_rational_pairing : NoRatPairing_1 := no_rat_pairing_of_compatible_structure fueter_polya_reduction_holds rational_vector_condition_holds local_section_differential

theorem rational_injective_of_terms_constant : ∀ A : ℕ, A = termsConst_1 → RatInjective_1 (24 + 2 * A) :=
  fun A h => fueter_polya_conjecture_holds_1 A (h ▸ valuation_monomial_lt_comparison)

end w_arith.Deduction_1.RationalValues_1
