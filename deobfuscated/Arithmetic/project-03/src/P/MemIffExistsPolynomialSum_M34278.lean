module
public import P.IntermediateValuationCondition_M26827
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion

namespace mem_iff_integral_over_adjoin

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem range_union_singleton_subset_iff (t : K) (O : ValuationSubring K) :
    Set.range (algebraMap k K) ∪ {t} ⊆ (O.toSubring : Set K) ↔ valuation_subring_condition_1 k K O ∧ t ∈ O := by
  simp only [Set.union_subset_iff, Set.singleton_subset_iff, Set.range_subset_iff]
  rfl

theorem mem_iff_exists_polynomial_sum (t x : K) :
    x ∈ valuation_neighborhood_1 k K t ↔ x ∈ integralClosure (Subring.closure (Set.range (algebraMap k K) ∪ {t})) K := by
  rw [← Subalgebra.mem_toSubring, ← iInf_valuationSubring_superset, Subring.mem_iInf]
  refine ⟨fun h V ↦ ?_, fun h O hO ht ↦ ?_⟩
  · obtain ⟨hc, ht⟩ := (range_union_singleton_subset_iff t V.1).1 V.2
    exact h V.1 hc ht
  · exact h ⟨O, (range_union_singleton_subset_iff t O).2 ⟨hO, ht⟩⟩

end mem_iff_integral_over_adjoin

open mem_iff_integral_over_adjoin in
theorem integrality_membership_criterion : mem_iff_integral_over_adjoin := by
  intro k K _ _ _ t x
  rw [mem_iff_exists_polynomial_sum, ← Algebra.adjoin_eq_ring_closure, mem_integralClosure_iff]
  exact Iff.rfl

end w_arith.tower_pairing_criterion
