module
public import P.ExistsPolynomialOfIndependentRatios_M53709
public import P.FgTopOfPolynomialReconstruction_M30170

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.finite_set_bound_reduction
open w_arith.MonotoneChainCompleteness w_arith.MonotoneChainCompleteness.ProperIntegralVariety w_arith.V Module

variable {k : Type} [Field k] {V : ProperIntegralVariety k}

variable [NumberField k]

theorem exists_independent_section_ratios (hE : number_field_valuation_hypothesis_5) (hD : adapted_derivation_basis) (A : V.CartierDivisor)
    (h : Algebra.IsAlgebraic (field_generated_by_family A) V.K) :
    ∃ (m : Fin V.dim → ℕ) (s s' : Fin V.dim → V.K),
      (∀ i, 0 < m i ∧ A.Wei_100 (m i) (s i) ∧ A.Wei_100 (m i) (s' i) ∧ s' i ≠ 0) ∧
        AlgebraicIndependent k fun i => s i / s' i := by
  obtain ⟨_, _, 𝒜, -, -⟩ := hE k V Empty Empty.elim
  have hτ := reconstruction_transcendence_basis hD 𝒜
  let S : Set V.K :=
    {f | ∃ m, 0 < m ∧ ∃ s s', A.Wei_100 m s ∧ A.Wei_100 m s' ∧ s' ≠ 0 ∧ f = s / s'}
  have hK : Algebra.IsAlgebraic (Algebra.adjoin k S) V.K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp h
  obtain ⟨u, h_subset_95, hu⟩ := exists_isTranscendenceBasis_subset (R := k) S
  obtain ⟨e⟩ := Cardinal.eq.mp (hτ.cardinalMk_eq hu)
  choose m hm s s' hs hs' h0 he using fun i => h_subset_95 (e i).2
  refine ⟨m, s, s', fun i => ⟨hm i, hs i, hs' i, h0 i⟩, ?_⟩
  have h_loc_24996 : (fun i => s i / s' i) = ((↑) : u → V.K) ∘ e := funext fun i => (he i).symm
  rw [h_loc_24996]
  exact hu.1.comp e e.injective

end w_arith.MonotoneChainCompleteness.finite_set_bound_reduction
