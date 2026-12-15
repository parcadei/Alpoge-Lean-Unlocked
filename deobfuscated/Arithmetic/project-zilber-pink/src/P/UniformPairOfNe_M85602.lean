module
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

noncomputable section
namespace com_125.Field.Quantitative_1.subspace_bound_condition.FiniteFieldMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis

theorem uniform_pair_of_ne {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ γ, Fintype (Γ γ)]
    (X : ∀ γ, characteristic_locus → Γ γ) (hX : siegel_uniformization_1 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) : siegel_uniformization_1 (exi_114 (X x) (X y)) := by
  let y' : {j // j ≠ x} := ⟨y, hxy.symm⟩
  let e : (∀ γ, Γ γ) ≃ (Γ x × Γ y) × ∀ j : {k : {j // j ≠ x} // k ≠ y'}, Γ j :=
    ((Equiv.piSplitAt x Γ).trans
      ((Equiv.refl (Γ x)).prodCongr (Equiv.piSplitAt y' fun j : {j // j ≠ x} => Γ j))).trans
      (Equiv.prodAssoc _ _ _).symm
  have h := FiniteMeasureModels.siegel_uniformization_comp_equiv hX e
  exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun o => (e fun γ => X γ o).2) h

end com_125.Field.Quantitative_1.subspace_bound_condition.FiniteFieldMeasure
