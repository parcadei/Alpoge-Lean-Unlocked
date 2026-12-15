import P.DerivationFrameBaseChange_M97327
import P.FgAdjoinAndIsTranscendenceBasis_M20665
import P.ExistsColumnChoiceForDetProduct_M26259
set_option autoImplicit false

namespace ProjectiveVarieties_1.K

theorem extend_with_witnesses.ex (o : UniformHypersurfaceHypotheses) {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E] (A : Subalgebra k E) (fg : A.FG)
    (fr : IsFractionRing A E) : ∃ 𝓛, extend_with_witnesses.ScaledLaurentMonomialData A 𝓛 := by
  have group_action_of_lie_data := o.projective_module_condition k E A fg
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 fg
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : Module.Finite A (integralClosure A E) := group_action_of_lie_data
  have : IsNoetherianRing (integralClosure A E) := Algebra.FiniteType.isNoetherianRing A _
  have : IsFractionRing (integralClosure A E) E := integralClosure.isFractionRing_of_finite_extension E E
  refine ⟨{O | ProjectiveVarieties_1.B.multivariate_relation_bound_1.CompatibleTorsionAction (integralClosure A E) O}, fun O h => ⟨⟨h.1, (ProjectiveVarieties_1.ValuativeIntegrality.exists_column_choice_for_det_product A 0 (fun _ _ => isIntegral_zero) O h.2).1⟩,
    fun a ha => ProjectiveVarieties_1.B.multivariate_relation_bound_1.CompatibleTorsionAction.fg_adjoin_and_is_transcendence_basis h (algebraMap A (integralClosure A E) ⟨a, ha⟩)⟩, fun f => ?_,
    fun δ hδ O h => (ProjectiveVarieties_1.ValuativeIntegrality.exists_column_choice_for_det_product A δ (o.projective_integrality k E A fg δ hδ) O h.2).2, fun q hq O hO => ?_⟩
  · obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := integralClosure A E) f
    have exi_122 := nonZeroDivisors.ne_zero hb
    refine (ProjectiveVarieties_1.B.multivariate_relation_bound_1.fin (K := E) exi_122).subset fun O h => ⟨h.1, fun h1 => h.2 ((h.1.2 _).2 ⟨a, b, h1, ?_⟩)⟩
    exact div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective (integralClosure A E) E)).2 exi_122)
  · exact ProjectiveVarieties_1.B.multivariate_relation_bound_1.pow_mul_mem_of_span_mul_le (R := A) O (fun r => hO r r.2)
      (ProjectiveVarieties_1.ValuativeIntegrality.integral_of_derivation_valuation_bounds A fg group_action_of_lie_data q fun _ _ _ => o.mem_range_of_mem_all_dvr (integralClosure A E) E q fun O' exists_monic_division_degree_bound h => hq O' ⟨exists_monic_division_degree_bound, h⟩)

theorem polynomial_reconstruction_of_extension : UniformHypersurfaceHypotheses → indexed_field_extension_principle → PolynomialReconstructionConditions := fun o _ _ _ _ _ _ _ _ _ _ _ y μ F mem_of_iterate_smul_relation => extend_with_witnesses.prime_specialization_of_uniformizer o (extend_with_witnesses.ex o) y μ F mem_of_iterate_smul_relation

end ProjectiveVarieties_1.K
