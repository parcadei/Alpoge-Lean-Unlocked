import P.TranslatedThresholdFamily_M97857
import P.ExistsSimultaneousValuationWitness_M89388

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem exists_common_field_of_definition (hp : valued_extension_condition.AbsoluteValueExtensionLaws) (Z : Finset base_field) : ∃ (E : Type) (_ : Field E) (_ : NumberField E)
    (_ : Algebra E base_field) (_ : Ext E), (0 : ℝ) < finrank ℚ E ∧ ∀ a ∈ Z, GeneratedFunctionAlgebra E a := by
  obtain ⟨E, _, _, _, -, h⟩ := (hp.plain ℚ).2.1 Z
  obtain ⟨T, -⟩ := hp.ext E
  exact ⟨E, _, inferInstance, _, T, by exact_mod_cast finrank_pos, h⟩

theorem log_max_add_le {κ : Type} [Fintype κ] (x : κ → ℝ) :
    Real.log (max 1 (⨆ t, x t)) ≤ ∑ t, Real.log (max 1 (x t)) := by
  have h0 (t) : 0 ≤ Real.log (max 1 (x t)) := Real.log_nonneg (le_max_left _ _)
  cases isEmpty_or_nonempty κ
  · simp
  · obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite (f := x)
    rw [← ht]
    exact Finset.single_le_sum (fun t _ => h0 t) (Finset.mem_univ t)

theorem log_height_complexity_formula (hp : valued_extension_condition.AbsoluteValueExtensionLaws) {E : Type} [Field E] [NumberField E] [Algebra E base_field] (T : Ext E) {c : base_field}
    (hc : GeneratedFunctionAlgebra E c) : absolute_value_profile_condition T (fun v => Real.log (max 1 (v c))) ∧
      T.lie_word_functional_of_graph_condition (fun v => Real.log (max 1 (v c))) = finrank ℚ E * ht ![c] := by
  simpa [absolute_value_profile_condition] using (hp.sum E T (Fin 1) ![c] fun i => by simpa using hc).2

theorem valuation_extension_law_1 : valued_extension_of_normal_level_subgroup := by
  intro hp exists_injective_matrix_extension κ _ a h ha
  obtain ⟨E, _, _, _, T, hE, int_109⟩ := exists_common_field_of_definition hp (Finset.univ.image a)
  have hi (t) : GeneratedFunctionAlgebra E (a t) := int_109 _ (Finset.mem_image_of_mem a (Finset.mem_univ t))
  obtain ⟨-, s1, -, s2, -⟩ := exists_injective_matrix_extension E T
  obtain ⟨a1, a2⟩ := (hp.sum E T κ a hi).2
  replace a1 : absolute_value_profile_condition T fun v => Real.log (max 1 (⨆ i, v (a i))) := a1
  obtain ⟨evr_100, blm_100⟩ := s2 κ _ fun t => (log_height_complexity_formula hp T (hi t)).1
  have := (s1 _ _ a1 evr_100).2.2 0 (fun v => by simpa using log_max_add_le _) fun v => log_max_add_le _
  rw [a2, blm_100, mul_zero, add_zero, Finset.sum_congr rfl fun t _ => (log_height_complexity_formula hp T (hi t)).2, ← Finset.mul_sum] at this
  refine (le_of_mul_le_mul_left this hE).trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ _ h fun t _ => ha t

end w_arith.ValuedFieldExtensions_5.Data_1
