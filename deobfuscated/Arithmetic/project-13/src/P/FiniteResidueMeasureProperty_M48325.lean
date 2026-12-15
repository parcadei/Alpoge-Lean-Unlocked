import P.ResidueMeasureCondition_M94441
import P.MemBoxOfWeightGap_M66599

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RelationTerm
open Ari_102 Ari_102.number_field_zeta_condition w_arith.E

theorem residue_measure_condition_holds_1 : uniform_polynomial_criterion_comp := by
  intro σ τ _ Z Z' π h f
  unfold uniform_polynomial_criterion at h ⊢
  refine le_trans (FinitePrimeMeasures.event_functional_mono fun ω hω => ?_) h
  obtain ⟨β, hβ⟩ := hω
  by_contra hc
  push_neg at hc
  exact hβ (congrArg (f β) (funext hc))

theorem real_exponential_result : residue_measure_condition_12 := by
  intro X x π h
  obtain ⟨hl, ht⟩ := h
  have key := abs_measure_sub_le_bound (IntegralFieldRealization.map X) (exists_threshold_for_log_bound x) {y : ℤ | Real.exp x < |(y : ℝ)|}
  rw [map_measureReal_apply (measurable_of_loc hl) MeasurableSet.of_discrete,
      measureReal_def (exists_threshold_for_log_bound _),
    valuation_extension_hypothesis_4.tail_mass_eq_zero, ENNReal.toReal_zero, sub_zero] at key
  exact ((le_abs_self _).trans key).trans ht

theorem finite_measure_property_1 : modular_distribution_condition := by
  intro σ _ Z Z' π h
  unfold uniform_polynomial_criterion at h ⊢
  refine le_trans (FinitePrimeMeasures.event_functional_mono fun ω hω => ?_) h
  obtain ⟨α, hα⟩ := hω
  exact ⟨α, Ne.symm hα⟩

theorem finite_measure_result : residue_comparison_condition_1 := by
  intro σ _ Z Z' Z'' π π' h h'
  unfold uniform_polynomial_criterion at h h' ⊢
  refine le_trans ?_ (add_le_add h h')
  refine le_trans (FinitePrimeMeasures.event_functional_mono
      (B := fun ω => (∃ α, Z α ω ≠ Z' α ω) ∨ ∃ α, Z' α ω ≠ Z'' α ω)
    fun ω hω => ?_) ?_
  · obtain ⟨α, hα⟩ := hω
    by_cases h1 : Z α ω = Z' α ω
    · exact Or.inr ⟨α, h1 ▸ hα⟩
    · exact Or.inl ⟨α, h1⟩
  · exact measureReal_union_le (μ := IntegralFieldRealization) {ω | ∃ α, Z α ω ≠ Z' α ω} {ω | ∃ α, Z' α ω ≠ Z'' α ω}

theorem finite_residue_measure_property : modular_measure_condition_1 := by
  intro σ _ _ q _ Z E p p' h hp
  exact ⟨h.1, h.2.trans hp⟩

end w_arith.E.RelationTerm
