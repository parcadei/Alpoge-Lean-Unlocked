import P.EvalMapOfScalarCompatibility_M42349
import P.CoeAevalIntermediateField_M84688

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field
open Genus_1 Genus_1.OppositeUnipotentFactorization

theorem dedekind_finite_type_of_integrally_closed (c : CoreHypotheses) {k : Type} [Field k] {g : ℕ} {C : FixedPairDecomposition k g} (hC : C.theta_value_entry_nonvanishing)
    (hn : IsIntegrallyClosed C.ring) : IsDedekindDomain C.ring ∧ Algebra.FiniteType k C.ring := by
  let y : C.ring := ⟨C.f (2 * g + 1), Algebra.subset_adjoin ⟨_, rfl⟩⟩
  have hfin := (((c.specializes_to_endomorphism_polynomial.polynomial_linear_independence k g C.ring).2 C hC rfl).2.2 (2 * g + 1) y
    ((c.specializes_to_endomorphism_polynomial.core_identity_2 k g C hC).2.1 _ (Nat.le_succ _)) (Nat.succ_pos _)).1
  have hs : Function.Surjective (Polynomial.aeval (R := k) y).rangeRestrict := AlgHom.rangeRestrict_surjective _
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hfin
  have : IsPrincipalIdealRing (Polynomial.aeval (R := k) y).range := .of_surjective _ hs
  have : Algebra.FiniteType k (Polynomial.aeval (R := k) y).range := .of_surjective _ hs
  have hft : Algebra.FiniteType k C.ring := .trans this inferInstance
  exact ⟨(isDedekindDomain_iff _ (FractionRing C.ring)).2 ⟨inferInstance, Algebra.FiniteType.isNoetherianRing k _,
    .of_isIntegral (Polynomial.aeval (R := k) y).range _, (isIntegrallyClosed_iff _).1 hn⟩, hft⟩

theorem geometric_reduction_of_szpiro : geometric_reduction_of_core_hypotheses := by
  intro c k _ _ g C hC hn L _ _ ρ
  obtain ⟨hV, -, -, hmem, -⟩ := (c.specializes_to_endomorphism_polynomial.core_identity_2 k g C hC).2.2.2.2.2.1 L ρ
  obtain ⟨_, _⟩ := dedekind_finite_type_of_integrally_closed c hC hn
  refine iff_of_true ⟨(), by simp⟩ (((c.integral_ideal_eq g).1 L _ hV).1.2 fun χ => ?_)
  let ι : C.ring →+* (C.map ρ).ring :=
    ((laurent_series_map_add_hom ρ).comp C.ring.val.toRingHom).codRestrict _ fun y => hmem y.1 y.2
  by_cases h : ∃ u ≠ 0, χ (ι u) = 0
  · refine eval_map_of_scalar_compatibility ρ ι (fun a => Subtype.ext ?_) (top_le_iff.1 ?_) χ h
    · change (algebraMap k k⸨X⸩ a).map ρ = algebraMap L L⸨X⸩ (ρ a)
      rw [algebra_map_eq_single_zero_3, algebra_map_eq_single_zero_3]
      exact HahnSeries.map_single (ρ : ZeroHom k L)
    · refine (Algebra.adjoin_adjoin_coe_preimage (R := L) (s := Set.range (C.map ρ).f)).ge.trans
        (Algebra.adjoin_mono ?_)
      rintro x ⟨j, hj⟩
      exact ⟨⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, Subtype.ext hj⟩
  · refine character_vanishing_descent c hC ρ χ fun u hu v wed_100 h0 => by_contra fun eva_108 => h ⟨⟨u, hu⟩, ?_, ?_⟩
    · exact fun e => eva_108 (congrArg Subtype.val e)
    · exact (congrArg χ (Subtype.ext wed_100.symm)).trans h0

end w_arith.PolynomialLinearAlgebra_1.Field
