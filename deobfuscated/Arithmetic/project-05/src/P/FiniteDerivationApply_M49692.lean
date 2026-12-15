module
public import P.SpecializationComparison_M44924

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.lie_subalgebra_valuation_condition

private theorem finite_derivation_apply {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type}
    (t : Finset ι) (f : ι → Derivation R A A) (x : A) : (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

theorem exists_derivations_of_transcendence_basis {E C K : Type} [Field E] [Field C] [Field K] [Algebra E C] [Algebra E K]
    [Algebra C K] [IsScalarTower E C K] [CharZero E] {m : ℕ} {y : Fin m → C} (hy : IsTranscendenceBasis E y)
    (D : Derivation E K K) :
    ∃ (Dc : Fin m → Derivation E C C) (IsHypersurfacePresentation : Fin m → Derivation E K K) (v : Derivation C K K),
      (∀ i f, IsHypersurfacePresentation i (algebraMap C K f) = algebraMap C K (Dc i f)) ∧
        ∀ x, D x = ∑ i, D (algebraMap C K (y i)) * IsHypersurfacePresentation i x + v x := by
  classical
  choose Dc h_loc_1476 using fun i : Fin m => IntegralExtensions_2.exists_derivation_of_algebraic_independent (K := C) hy.1
    fun j => if i = j then (1 : C) else 0
  choose IsHypersurfacePresentation h_loc_9617 using fun i => IntegralExtensions_2.exists_derivation_extension_of_char_zero (K := K) (Dc i)
  set padic_field_derivation : Derivation E K K := D - ∑ i, D (algebraMap C K (y i)) • IsHypersurfacePresentation i with hD0
  have h_loc_17471 : ∀ j, padic_field_derivation.compAlgebraMap C (y j) = 0 := by
    intro j
    simp [hD0, Derivation.compAlgebraMap_apply, finite_derivation_apply, h_loc_9617, h_loc_1476]
  have h_loc_7195 : ∀ f, padic_field_derivation (algebraMap C K f) = 0 := fun f => by
    have := IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin (padic_field_derivation.compAlgebraMap C) (S := Set.range y)
      (by rintro _ ⟨j, rfl⟩; exact h_loc_17471 j) (hy.isAlgebraic_field.isAlgebraic f)
    simpa [Derivation.compAlgebraMap_apply] using this
  obtain ⟨v, wed_100⟩ := IntegralExtensions_2.specialization_comparison padic_field_derivation h_loc_7195
  refine ⟨Dc, IsHypersurfacePresentation, v, h_loc_9617, fun x => ?_⟩
  rw [wed_100, hD0]
  simp [Derivation.coe_sub, finite_derivation_apply, smul_eq_mul]

end Corollaries_1.LogCotangent_1.lie_subalgebra_valuation_condition
