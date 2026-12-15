module
public import P.RationalMatrixAlgebraConditions_M09698
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ResidueIndexCount

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem lift_change_index {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (X₀ : characteristic_locus → EquivariantDomainMap 𝓔 N) (D : characteristic_locus → (NormalizedWeightCoordinates κ m → ZMod N₁)) (B' : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q)
    (h : siegel_uniformization_1 (fun o => (X₀ o, D o, B' o))) :
    siegel_uniformization_1 (exi_114 B' (fun o => twist_equivariant_map (X₀ o) (D o))) ∧
    Loc X₀ ∧ Loc D ∧ Loc B' ∧ Loc (fun o => scale_valuation_representation 1 (B' o) (X₀ o)) ∧
    Indep (exi_114 X₀ D) B' ∧ Indep X₀ (exi_114 (fun o => scale_valuation_representation 1 (B' o) (X₀ o)) D) ∧
    observable_relation (exi_114 (fun o => scale_valuation_representation 1 (B' o) (X₀ o)) X₀) (exi_114 B' X₀) ∧
    observable_relation (exi_114 B' X₀) (exi_114 (fun o => scale_valuation_representation 1 (B' o) (X₀ o)) X₀) := by
  classical
  have hL : Loc (fun o => (X₀ o, D o, B' o)) := h.1
  have hlo_120 : ∀ (b : has_bounded_valuation_representation (κ := κ) Q) (x : EquivariantDomainMap 𝓔 N), scale_valuation_representation (-1) (scale_valuation_representation 1 b x) x = b := by
    intro b x
    funext α
    simp only [scale_valuation_representation]
    push_cast
    ring
  have h_mem_847 : ∀ (b : has_bounded_valuation_representation (κ := κ) Q) (x : EquivariantDomainMap 𝓔 N), scale_valuation_representation 1 (scale_valuation_representation (-1) b x) x = b := by
    intro b x
    funext α
    simp only [scale_valuation_representation]
    push_cast
    ring
  let e₁ : EquivariantDomainMap 𝓔 N × (NormalizedWeightCoordinates κ m → ZMod N₁) × has_bounded_valuation_representation (κ := κ) Q ≃
      (has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N) × (NormalizedWeightCoordinates κ m → ZMod N₁) :=
    { toFun := fun p => ((p.2.2, twist_equivariant_map p.1 p.2.1), p.2.1)
      invFun := fun q => ((q.1.2.1, fun α => q.1.2.2 α - ((q.2 α).val : ZMod N)), q.2, q.1.1)
      left_inv := by
        rintro ⟨⟨e, r⟩, d, b⟩
        show ((e, fun α => r α + ((d α).val : ZMod N) - ((d α).val : ZMod N)), d, b) = ((e, r), d, b)
        simp only [add_sub_cancel_right]
      right_inv := by
        rintro ⟨⟨b, ⟨e, r⟩⟩, d⟩
        show ((b, (e, fun α => r α - ((d α).val : ZMod N) + ((d α).val : ZMod N))), d) = ((b, (e, r)), d)
        simp only [sub_add_cancel] }
  have h1 : siegel_uniformization_1 (exi_114 (exi_114 B' (fun o => twist_equivariant_map (X₀ o) (D o))) D) := siegel_uniformization_comp_equiv h e₁
  let e₂ : EquivariantDomainMap 𝓔 N × (NormalizedWeightCoordinates κ m → ZMod N₁) × has_bounded_valuation_representation (κ := κ) Q ≃
      EquivariantDomainMap 𝓔 N × has_bounded_valuation_representation (κ := κ) Q × (NormalizedWeightCoordinates κ m → ZMod N₁) :=
    { toFun := fun p => (p.1, scale_valuation_representation 1 p.2.2 p.1, p.2.1)
      invFun := fun q => (q.1, q.2.2, scale_valuation_representation (-1) q.2.1 q.1)
      left_inv := by
        rintro ⟨x, d, b⟩
        show (x, d, scale_valuation_representation (-1) (scale_valuation_representation 1 b x) x) = (x, d, b)
        rw [hlo_120]
      right_inv := by
        rintro ⟨x, c, d⟩
        show (x, scale_valuation_representation 1 (scale_valuation_representation (-1) c x) x, d) = (x, c, d)
        rw [h_mem_847] }
  have h2 : siegel_uniformization_1 (exi_114 X₀ (exi_114 (fun o => scale_valuation_representation 1 (B' o) (X₀ o)) D)) := siegel_uniformization_comp_equiv h e₂
  have h3 : siegel_uniformization_1 (exi_114 (exi_114 X₀ D) B') := siegel_uniformization_comp_equiv h (Equiv.prodAssoc _ _ _).symm
  refine ⟨siegel_uniformization_fst_of_prod_1 h1, Loc.smooth_curve_pair_function hL (fun _ _ hh => congrArg Prod.fst hh),
    Loc.smooth_curve_pair_function hL (fun _ _ hh => congrArg (fun p => p.2.1) hh),
    Loc.smooth_curve_pair_function hL (fun _ _ hh => congrArg (fun p => p.2.2) hh),
    Loc.smooth_curve_pair_function hL (fun _ _ hh => congrArg (fun p => scale_valuation_representation 1 p.2.2 p.1) hh),
    (uniform_pair_iff.1 h3).2.2, (uniform_pair_iff.1 h2).2.2, ?_, ?_⟩
  · intro ω ω' hh
    simp only [exi_114, Prod.mk.injEq] at hh ⊢
    exact ⟨by rw [hh.1, hh.2], hh.2⟩
  · intro ω ω' hh
    simp only [exi_114, Prod.mk.injEq] at hh ⊢
    refine ⟨?_, hh.2⟩
    rw [← hlo_120 (B' ω) (X₀ ω), hh.1, hh.2, hlo_120]

end ExtendedRiemannHypothesis_1.Filter.ResidueIndexCount
