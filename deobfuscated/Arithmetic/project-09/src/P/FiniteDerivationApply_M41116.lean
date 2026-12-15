module
public import P.IsDefinedOverSubfield_M99092
public import P.ValuationCompatibilityHolds_M74125
public import P.IntegralExtensionPrinciple_M51805

@[expose] public section

noncomputable section

namespace w_arith.AmpleCotangent_1.DifferentialCoordinateSystem

open Module

variable {K : Type} [Field K] [CharZero K]

theorem exists_finite_transcendence_basis_of_fg (hK : (⊤ : IntermediateField ℚ K).FG) :
    ∃ (n : ℕ) (T : Fin n → K), IsTranscendenceBasis ℚ T := by
  obtain ⟨s, hs⟩ := hK
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (s : Set K)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hs, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, polynomial_criterion_of_level_bounds, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (s : Set K)
  have : Finite t := (s.finite_toSet.subset polynomial_criterion_of_level_bounds).to_subtype
  exact ⟨Nat.card t, _, ht.comp_equiv (Finite.equivFin t).symm⟩

theorem derivation_eq_zero_of_mem_bot_1 (d : Derivation ℚ K K) {x : K} (hx : x ∈ (⊥ : IntermediateField ℚ K)) :
    d x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact d.map_algebraMap q

theorem finite_derivation_apply {n : ℕ} (g : Fin n → K) (D : Fin n → Derivation ℚ K K) (x : K) :
    (∑ i, g i • D i) x = ∑ i, g i * D i x := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]

theorem exists_derivation_basis {n : ℕ} {T : Fin n → K} (hT : IsTranscendenceBasis ℚ T) :
    Nonempty (Basis (Fin n) K (Derivation ℚ K K)) := by
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hT
  obtain ⟨D, -, hD⟩ := w_arith.V.FieldExtensionData.valuation_compatibility_holds_1 K ⊥ (Fin n) T hbot
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun d : Derivation ℚ K K => d (T i)) hg
    simpa [finite_derivation_apply, hD, Finset.sum_ite_eq'] using h
  have commuting_matrix_polynomial_relation : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro d _
    have house_zero_2 : d - ∑ i, d (T i) • D i = 0 := by
      refine w_arith.V.FieldExtensionData.integral_extension_principle K ⊥ K (Fin n) T hbot _ (fun x hx => ?_) (fun j => ?_)
      · rw [Derivation.sub_apply, finite_derivation_apply, derivation_eq_zero_of_mem_bot_1 d hx]
        simp [derivation_eq_zero_of_mem_bot_1 _ hx]
      · rw [Derivation.sub_apply, finite_derivation_apply]
        simp [hD, Finset.sum_ite_eq']
    rw [sub_eq_zero.1 house_zero_2]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Basis.mk hli commuting_matrix_polynomial_relation⟩

theorem coordinate_derivation_basis : is_defined_over_subfield_1 := by
  intro K _ _ hK
  obtain ⟨n, T, hT⟩ := exists_finite_transcendence_basis_of_fg hK
  obtain ⟨b⟩ := exists_derivation_basis hT
  refine ⟨n, b, fun hn => ?_⟩
  subst hn
  exact hT.isEmpty_iff_isAlgebraic.1 inferInstance

end w_arith.AmpleCotangent_1.DifferentialCoordinateSystem
