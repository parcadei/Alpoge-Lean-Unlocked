import P.AbelianUniformizationCondition_M17225

namespace DualLieFrames.T

open CategoryTheory AlgebraicGeometry Matrix int_106
variable {f f' : ℂ → ℂ → ℂ}
namespace SchemePointTransport

theorem eval_frobenius_scaling {Y : Scheme.{0}} (σ : ℂ →+* ℂ) (x : Spec (.of ℂ) ⟶ Y) (U : Y.Opens)
    (h' : ⊤ ≤ (PairedCoreHypotheses.specMap_1 σ ≫ x) ⁻¹ᵁ U) :
    ⊤ ≤ x ⁻¹ᵁ U ∧ ∀ s, PairedCoreHypotheses.ev (PairedCoreHypotheses.specMap_1 σ ≫ x) U s = σ (PairedCoreHypotheses.ev x U s) := by
  have h : ⊤ ≤ x ⁻¹ᵁ U := fun y _ => by
    have := h' (Set.mem_univ y)
    have e : PairedCoreHypotheses.specMap_1 σ y = y := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    change x (PairedCoreHypotheses.specMap_1 σ y) ∈ U at this
    rwa [e] at this
  refine ⟨h, fun s => ?_⟩
  rw [PairedCoreHypotheses.ev, PairedCoreHypotheses.ev, dif_pos h', dif_pos h,
    ← Scheme.Hom.appLE_comp_appLE (PairedCoreHypotheses.specMap_1 σ) x _ ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (x.appLE _ ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ))

end SchemePointTransport

end DualLieFrames.T
