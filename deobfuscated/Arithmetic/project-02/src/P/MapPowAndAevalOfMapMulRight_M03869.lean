import P.IntegralZeroSetBounds_M73250
import P.ExistsPeriodEndomorphism_M49711
import P.FgAdjoinAndIsTranscendenceBasis_M44677
import P.ValuationEqExpNegOrder_M32220
import P.PolynomialParameterBoundOfPowLe_M82316

noncomputable section

namespace w_arith.ValuedFieldExtensions_5

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical

set_option linter.unusedSectionVars false

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem NormalLevelSubgroup.valuation_matrix_of_block_normal_form (k : NormalLevelSubgroup) (h : TrivialPolynomialReduction L t) : ValuationActionHypotheses L t := k.valuation_group_data.mean L Ω t h

theorem NormalLevelSubgroup.alg_closed_extension_of_trivial_reduction (k : NormalLevelSubgroup) (h : TrivialPolynomialReduction L t) (b : AbsoluteValueExtensionPoint L t) : AlgebraicallyClosedValuedExtension L b.1 := k.base_witness_eq L Ω t h b

theorem NormalLevelSubgroup.map_pow_and_aeval_of_map_mul_right (k : NormalLevelSubgroup) (h : TrivialPolynomialReduction L t) (b : AbsoluteValueExtensionPoint L t) : GaussNormLaws L b.1 := k.place_valuation_condition_3 L Ω b.1 (k.alg_closed_extension_of_trivial_reduction h b)

theorem NormalLevelSubgroup.exists_weighted_extension (k : NormalLevelSubgroup) (h : TrivialPolynomialReduction L t) : Nonempty (AbsoluteValueExtensionPoint L t) := by
  obtain ⟨hc, π, hπ, -⟩ := (k.valuation_matrix_of_block_normal_form h).exists_finsupp_finite_place_exponents ⟨⊥, inferInstance⟩
  obtain ⟨P⟩ := (@k.has_100.algebraic_field_condition_1 L _ _ _ _ hc).nonempty
  exact ⟨(hπ P).choose⟩

theorem NormalLevelSubgroup.linear_independent_of_local_matrix (k : NormalLevelSubgroup) [h : IsCurveFunctionField Ω F] : Nonempty (Frame Ω F) := by
  obtain ⟨x, hx, -⟩ := h.group_scheme_of_fiber_conditions
  obtain ⟨D, hD⟩ := k.has_100.continuous_polynomial_eq Ω F x fun c hc => hx (hc ▸ isAlgebraic_algebraMap c)
  exact ⟨⟨x, D, hD⟩⟩

theorem NormalLevelSubgroup.normal_level_of_local_section (k : NormalLevelSubgroup) [IsCurveFunctionField Ω F] (h : TrivialPolynomialReduction L t) {b : AbsoluteValueExtensionPoint L t} {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S}
    (hM : LocalSectionSlopeCondition b.1 M) : M.toResidueValuationFamily.NormalLevelSubgroup b.1 :=
  k.transcendental_place_condition_3 L Ω F b.1 S M.toResidueValuationFamily (k.alg_closed_extension_of_trivial_reduction h b) hM.toCompatibleValuationReductions

theorem NormalLevelSubgroup.relation_height_data (k : NormalLevelSubgroup) [IsCurveFunctionField Ω F] (h : TrivialPolynomialReduction L t) (X : Frame Ω F) {b : AbsoluteValueExtensionPoint L t} {S : FiniteFieldFamily L}
    {M : AnalyticLocalSection Ω F S} (hM : LocalSectionSlopeCondition b.1 M) : IntegralProjectiveFamily X b.1 M :=
  k.loc.fill L Ω F t h X b S M hM

theorem NormalLevelSubgroup.finsum_over_fiber_eq_base_add_ite (k : NormalLevelSubgroup) [IsCurveFunctionField Ω F] (h : TrivialPolynomialReduction L t) {b : AbsoluteValueExtensionPoint L t} {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S}
    (hM : LocalSectionSlopeCondition b.1 M) (β : S.monodromy_comparison_condition) {a : F} (ha : a ≠ 0) : ∑ᶠ (x) (_ : M.Over x β), x.valuation_pow_degree_le_of_total_degree_le a =
      M.height_estimate_of_quartic_duplication Ω β a + if β ∈ S.filtration_data_of_injective_cast then M.height_estimate_of_quartic_duplication Ω (S.adj_100 β) a else 0 := by
  obtain ⟨c, hc⟩ := (k.normal_level_of_local_section h hM).scale β.1 a ha
  obtain ⟨c', hc'⟩ := (k.normal_level_of_local_section h hM).scale (S.adj_100 β).1 a ha
  rw [hM.slope β a c c' hc hc', (k.normal_level_of_local_section h hM).eq_dehomogenization_of_homogeneous_iff β a c hc, (k.normal_level_of_local_section h hM).eq_dehomogenization_of_homogeneous_iff _ a c' hc']

theorem trace_realization_top (b : Valuation Ω ℝ≥0) : PolynomialTraceRealization b (⊤ : ValuationSubring F) := fun _ _ => trivial

theorem AuxiliarySizeBounds.mono {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} {Φ Φ' : Finset F} (h : AuxiliarySizeBounds M Φ') (hΦ : Φ ⊆ Φ') : AuxiliarySizeBounds M Φ :=
  fun u hu => h u (hΦ hu)

theorem compatible_local_factors_one (k : NormalLevelSubgroup) [IsCurveFunctionField Ω F] {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) : CompatibleLocalFactors M fun _ => 1 := by
  have h : ∀ x : Place_1 Ω F, x.valuation_pow_degree_le_of_total_degree_le (1 : F) = 0 := fun x => by simpa using k.has_100.field_algebra_condition Ω F x 1 one_ne_zero
  refine ⟨fun _ => one_ne_zero, fun β => ⟨fun x _ => Or.inr ?_, ?_, ?_⟩, fun _ _ _ => rfl, ?_⟩ <;> simp [h]

end w_arith.ValuedFieldExtensions_5
