import P.ValuationExponentMul_M39767
noncomputable section
namespace w_arith.EffectiveForm_1.DegreeBounds
open MvPolynomial IntermediateFieldIndependence_2

abbrev Z {K : Type} [Field K] [Algebra ℂ K] (u v : K) : Prop := ∃ P : Place_1 ℂ K, P.finrank_le_sum_local_contributions 1 u ∧ P.finrank_le_sum_local_contributions 1 v

theorem parameterized_family_precomp_1 {Γ : AnalyticLocalSection} {W V : Γ.P → Type} {a : ∀ π, Γ.X π → W π → ℂ} (h : parameterized_family_condition Γ W a)
    (f : ∀ π, V π → W π) : parameterized_family_condition Γ V fun π x v => a π x (f π v) :=
  parameterized_family_condition.intro fun _ ρ j => h.pullback_of_parameter_condition ρ fun π => f _ (j π)

theorem matrix_abs_value_of_compatible_sections (dl : PredicateClosureAxioms) (tendsto_coeff_sum_smul : AnalyticGraphCriterion) (rel : polynomial_absolute_value_bound) (kl : TranscendentalParameterRules) {Γ : AnalyticLocalSection}
    {C : ∀ π, Γ.X π → ComplexFieldWithCoordinates} {u v : ∀ π x, (C π x).K} (hc : TranscendentalParameter Γ C) (hu : compatible_field_section Γ C u)
    (wed_100 : compatible_field_section Γ C v) : matrix_abs_value Γ fun π x => Z (u π x) (v π x) := by
  obtain ⟨map_partial_sum, h_arg_4995, h_mem_399⟩ := hu.1
  obtain ⟨ev, h_arg_10607, exi_115⟩ := wed_100.1
  have packing_degree_bound_1 : SublatticeShiftAndTailConditions fun π => map_partial_sum π + ev π + 1 := (h_arg_4995.add h_arg_10607).add (.const 1)
  refine matrix_abs_value.congr (R := fun π x => ∀ y : ℕ × ℕ → ℂ,
      aeval ![u π x, v π x] (cont_diff_and_polynomial_of_linear_generators (map_partial_sum π + ev π + 1) y) = 0 → y (0, 0) = 0) ?_ fun π x =>
    (rel (C π x).K (u π x) (v π x) _ (by have := h_mem_399 π x; omega) (by have := exi_115 π x; omega)).1
  refine dl.polynomial_bound_eq_1 fun Γ' ρ a ha => dl.imp ?_ ?_
  · exact kl.eq (hc.pull ρ) (kl.cont_diff_and_polynomial_of_linear_generators (hc.pull ρ) (packing_degree_bound_1.comp ρ.inertia_action_of_finite_order) (hu.pull ρ) (wed_100.pull ρ) ha)
      (kl.zero (hc.pull ρ))
  · exact tendsto_coeff_sum_smul.eq (ha.pullback_of_parameter_condition (Hom.exists_root_reflection_matrix Γ') fun _ => ((0, 0) : ℕ × ℕ)) tendsto_coeff_sum_smul.zero

end w_arith.EffectiveForm_1.DegreeBounds
