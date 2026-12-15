import P.ResidueMeasureCondition_M94441

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RelationTerm
open Ari_102 Ari_102.number_field_zeta_condition w_arith.E

theorem finite_exponential_estimate : residue_measure_bound := by
  intro σ _ Z z π h Q hQ
  obtain ⟨hl, ht⟩ := h
  unfold BasedComparisonFamily
  have hQ' : ∀ α, (1 : ℤ) ≤ (Q α : ℤ) := fun α => by exact_mod_cast hQ α
  refine (FinitePrimeMeasures.product_measure_le_weighted_bound hl (fun α => (Q α : ℤ)) hQ'
      (Measure.pi fun α => exists_threshold_for_log_bound (z α))).trans ?_
  refine add_le_add ht ((weighted_valuation_le_sum z Q hQ).trans (Finset.sum_le_sum fun α _ => ?_))
  split_ifs with h1
  · simp only [h1, Nat.cast_one, map_mod_one, weighted_family_self, le_refl]
  · exact residue_measure_error_le (z α) (hQ α)

end w_arith.E.RelationTerm
