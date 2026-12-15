module
public import P.ExistsUniformAffineRelationBound_M42479

@[expose] public section

noncomputable section
open MeasureTheory
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis

theorem exists_siegel_uniformization_extension {Γ Θ : Type} [Fintype Γ] [Fintype Θ] [Nonempty Θ] (Z : characteristic_locus → Γ) (int_109 : siegel_uniformization_1 Z) :
    ∃ W : characteristic_locus → Θ, siegel_uniformization_1 (fun ω => (Z ω, W ω)) := by
  obtain ⟨W, hW, hI⟩ := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.exists_independent_uniformization (σ := Unit) (Γ := fun _ => Γ) (fun _ => Z)
    (fun _ => int_109.1) Θ
  refine ⟨W, uniform_pair_iff.mpr ⟨int_109, hW, int_109.1, hW.1, fun c z => ?_⟩⟩
  have h := hI.2.2 (fun _ => c) z
  simp only [funext_iff, forall_const] at h
  exact h

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasures

end
