module

public import P.LocalizedIndicatorWeightSubEq_M59447
import P.ExistsUniformTraceBound_M30734
import P.EventuallyNormSubFderivLeSecondVariabl_M94378

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.FinitePlaceMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis

theorem siegel_uniformization_of_same_fibers {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : siegel_uniformization_1 Z)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') (hc : Fintype.card Γ = Fintype.card Δ) : siegel_uniformization_1 Z' := by
  choose g hg using int_109.surjective
  have hZ' : Z' = (fun x => Z' (g x)) ∘ Z := funext fun ω => ((h _ _).1 (hg (Z ω))).symm
  have hinj : Function.Injective fun x => Z' (g x) := fun x y hxy =>
    calc x = Z (g x) := (hg x).symm
      _ = Z (g y) := (h _ _).2 hxy
      _ = y := hg y
  rw [hZ']
  exact PrimeIndexedMeasures.uniform_comp_bijective int_109 ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hc⟩)

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.FinitePlaceMeasure

end
