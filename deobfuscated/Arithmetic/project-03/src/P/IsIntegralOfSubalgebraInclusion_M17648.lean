module
public import P.IntermediateValuationCondition_M26827
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion

namespace constant_of_mem_all_valuation_subrings

theorem is_integral_of_subalgebra_inclusion_2 {k K : Type} [Field k] [Field K] [Algebra k K] {x : K}
    (hx : ∀ O : ValuationSubring K, valuation_subring_condition_1 k K O → x ∈ O) : IsIntegral k x := by
  by_contra hxR
  have hx' : x ∉ (integralClosure k K).toSubring := hxR
  obtain ⟨V, h_subset_63, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx'
  exact hxV (hx V fun c => h_subset_63 (isIntegral_algebraMap (x := c)))

end constant_of_mem_all_valuation_subrings

theorem valuation_compatibility_holds : constant_of_mem_all_valuation_subrings := by
  intro k K _ _ _ hK x hx
  exact hK.closed x (constant_of_mem_all_valuation_subrings.is_integral_of_subalgebra_inclusion_2 hx).isAlgebraic

end w_arith.tower_pairing_criterion
