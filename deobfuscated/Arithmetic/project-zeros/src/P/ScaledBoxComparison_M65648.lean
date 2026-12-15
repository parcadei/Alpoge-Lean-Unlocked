module
public import P.RationalMatrixAlgebraConditions_M09698

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ResidueIntegral_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem scaled_box_comparison {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (X₀ : characteristic_locus → EquivariantDomainMap 𝓔 N) (D : characteristic_locus → (NormalizedWeightCoordinates κ m → ZMod N₁))
    (h : siegel_uniformization_1 (fun o => (X₀ o, D o))) :
    ∃ B' : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q, siegel_uniformization_1 (fun o => (X₀ o, D o, B' o)) := by
  obtain ⟨E, hE, hind⟩ := exists_independent_subset_rank_bound (has_bounded_valuation_representation (κ := κ) Q) h.1
  have hP : siegel_uniformization_1 (exi_114 (fun o => (X₀ o, D o)) E) := uniform_pair_iff.mpr ⟨h, hE, hind.symm⟩
  exact ⟨E, siegel_uniformization_comp_equiv hP (Equiv.prodAssoc _ _ _)⟩

end ExtendedRiemannHypothesis_1.Filter.ResidueIntegral_2
