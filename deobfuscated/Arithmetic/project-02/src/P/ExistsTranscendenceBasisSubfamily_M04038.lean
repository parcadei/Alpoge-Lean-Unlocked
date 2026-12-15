module
public import P.PoleBoundData_M68380
public import P.FiniteDerivationApply_M41116

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.pole_bound_height_hypothesis
open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

theorem exists_transcendence_basis_subfamily (P : Pair) {ι : Type} [Finite ι] (y : ι → P.K)
    (hy : IntermediateField.adjoin ℚ (Set.range y) = ⊤) :
    ∃ S : Fin P.n → ι, IsTranscendenceBasis ℚ (y ∘ S) := by
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) P.K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hy, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, polynomial_criterion_of_level_bounds, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range y)
  have : Finite t := ((Set.finite_range y).subset polynomial_criterion_of_level_bounds).to_subtype
  let e := (Finite.equivFin t).symm
  have hT : IsTranscendenceBasis ℚ (((↑) : t → P.K) ∘ e) := ht.comp_equiv e
  obtain ⟨b⟩ := w_arith.AmpleCotangent_1.DifferentialCoordinateSystem.exists_derivation_basis hT
  have hc : Nat.card t = P.n := by
    have := Module.Finite.of_basis P.aev_100
    have h := (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_card_basis P.aev_100)
    rwa [Fintype.card_fin, Fintype.card_fin] at h
  choose S hS using fun j : Fin (Nat.card t) => polynomial_criterion_of_level_bounds (e j).2
  refine ⟨S ∘ finCongr hc.symm, ?_⟩
  have hyS : y ∘ (S ∘ finCongr hc.symm) = (((↑) : t → P.K) ∘ e) ∘ finCongr hc.symm := by
    funext j
    exact hS _
  rw [hyS]
  exact hT.comp_equiv _

end w_arith.NumberFieldProjectiveHeights.pole_bound_height_hypothesis
