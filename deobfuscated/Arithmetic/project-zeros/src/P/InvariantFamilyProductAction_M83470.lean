module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.FiniteResidueMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

theorem invariant_family_product_action {Φ Γ Δ : Type} [Fintype Φ] [Fintype Γ] [Fintype Δ] [Nonempty Φ]
    {act : Φ × Γ → Δ → Φ × Γ} {h_loc_16278 : Γ → Δ → Γ}
    (h₀ : ∀ d, Function.Bijective fun a => h_loc_16278 a d) (hsnd : ∀ p d, (act p d).2 = h_loc_16278 p.2 d)
    {y : Inv_100 w (Φ × Γ)} {z : Inv_100 w Δ} {δ : ℝ} (h : Le act y z δ) : Le h_loc_16278 (Inv_100.proj y) z δ := by
  have h₁ := FiniteIndexData.family_le_reindex h (Equiv.prodComm Γ Φ)
  have h₂ := FiniteIndexData.invariant_product_action h₀ (fun p d => hsnd (p.2, p.1) d) h₁
  have hn : FiniteIndexData.SquareCornerBounds (FiniteIndexData.push (FiniteIndexData.exi_108 (Equiv.prodComm Γ Φ) (FiniteIndexData.uniform_fibers_of_equiv _) y))
      (Inv_100.proj y) 0 := by
    intro A _
    show dist (FiniteIndexData.siegel_family_projection _ A) (Inv_100.evaluate_invariant_family y A) ≤ 0
    unfold FiniteIndexData.siegel_family_projection
    split_ifs with hU
    · have hs : siegel_uniformization_1 (exi_114 hU.choose A) := by
        simpa [exi_114] using
          FiniteIndexData.uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv (Equiv.prodComm Γ Φ)) _ hU.choose_spec
      rw [Inv_100.measure_eq_filtered_pair y hU.choose A hs]
      have h_loc_24996 : (fun o => (Equiv.prodComm Γ Φ) (exi_114 A hU.choose o)) = exi_114 hU.choose A := by
        funext o
        simp [exi_114]
      show dist (filtration_level_condition_bounded_filtration_map A (y.Y fun o => (Equiv.prodComm Γ Φ) (exi_114 A hU.choose o))) _ ≤ 0
      rw [h_loc_24996, dist_self]
    · have hC : ¬ ∃ C : characteristic_locus → Φ, siegel_uniformization_1 (exi_114 C A) := by
        rintro ⟨C, hC⟩
        exact hU ⟨C, by simpa [exi_114] using
          FiniteIndexData.uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv (Equiv.prodComm Φ Γ)) _ hC⟩
      unfold Inv_100.evaluate_invariant_family
      rw [dif_neg hC]
      simp
  have h₃ := FiniteIndexData.action_bound_of_square_error h₂ hn
  rwa [mul_zero, add_zero] at h₃

end ExtendedRiemannHypothesis_1.Filter.FiniteResidueMeasure
