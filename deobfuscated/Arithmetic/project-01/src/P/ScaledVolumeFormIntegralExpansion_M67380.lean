module
public import P.NumberFieldExtensionCondition_M33516

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.exists_nonzero_smooth_multiplier
open NumberField Neron_1 Dual

def scaled_volume_form_integral_expansion : Prop := WittCoordinateRelations → field_embedding_principle fun L K F _ _ _ _ _ _ _ ψ =>
  ∀ (g : ℕ) (m : AffineFunctionFieldModel L K g) (O : ValuationSubring K), lattice_matrix_condition (ψ m.coeff) (fun j => ψ (m.coord j)) →
    (∀ c : L, algebraMap L K c ∈ O) →
    ∃ (L' K' : Type) (_ : Field L') (_ : NumberField L') (_ : Field K') (_ : Algebra L' K') (_ : Algebra K K')
      (b : L →+* L') (O' : ValuationSubring K') (c : L') (n : ℕ) (A : Fin n → K') (f : Fin n → Fin g → K'),
      IsCompositum_1 b (algebraMap L K) (algebraMap L' K') (algebraMap K K') ∧ Algebra.IsAlgebraic K K' ∧
      O'.comap (algebraMap K K') = O ∧ (∀ l : L', algebraMap L' K' l ∈ O') ∧ c ≠ 0 ∧
      (∀ j, A j ∈ O' ∧ ∀ i, f j i ∈ O') ∧
      algebraMap L' K' c • m.base_change_volume_form L' K' =
        ∑ j, A j • exteriorPower.ιMulti K' g fun i => KaehlerDifferential.D L' K' (f j i)

def integral_mem_closure_of_base_change : Prop := ∀ (L K L' K' : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Field L']
  [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'] (b : L →+* L') (O : ValuationSubring K),
  IsCompositum_1 b (algebraMap L K) (algebraMap L' K') (algebraMap K K') → (∀ c : L, algebraMap L K c ∈ O) →
    ∀ z : K', ((algebraMap K K').comp O.subtype).IsIntegralElem z →
      z ∈ Subring.closure (algebraMap K K' '' O ∪ Set.range (algebraMap L' K'))

def valuation_ring_integral_fraction_condition : Prop := ∀ (K K' : Type) [Field K] [Field K'] [Algebra K K'] (O : ValuationSubring K)
  (O' : ValuationSubring K'), Algebra.IsAlgebraic K K' → O'.comap (algebraMap K K') = O →
    ∀ y ∈ O', ∃ r s : K', ((algebraMap K K').comp O.subtype).IsIntegralElem r ∧
      ((algebraMap K K').comp O.subtype).IsIntegralElem s ∧ s ≠ 0 ∧ s⁻¹ ∈ O' ∧ y * s = r

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.exists_nonzero_smooth_multiplier
