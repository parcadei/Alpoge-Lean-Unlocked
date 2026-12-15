import P.ExistsUniformTraceBound_M06476
import P.ExistsSubquotientOrderHom_M74613
import P.PrimeQuotientSubstitutionRelations_M39144

namespace DualLieFrames.T

open CategoryTheory AlgebraicGeometry Matrix int_106
variable {p : Fin 6 → ℂ × ℂ} {M : Equ_100} {e : Alg_100 →+* ℂ} {B : Abe_100 M} {σ τ : RingAut ℂ}
variable {w : B.X ⟶ B.X}

theorem exists_compatible_action_of_fixes (e : Alg_100 →+* ℂ) {K : Equ_100} {σ : RingAut ℂ} (hσ : ∀ x ∈ K, σ (e x) = e x) :
    ∃ g : compatible_group_actions K, ∀ x, σ (e x) = e (g.1 x) := by
  have : IsAlgClosure ℚ Alg_100 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ Alg_100 := IsAlgClosure.isGalois ℚ Alg_100
  let _ : Algebra Alg_100 ℂ := e.toAlgebra
  have : IsScalarTower ℚ Alg_100 ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let ψ : Alg_100 →ₐ[ℚ] ℂ := (σ.toRingHom.comp e).toRatAlgHom
  have k : ∀ x, σ (e x) = e (ψ.restrictNormal' Alg_100 x) := fun x =>
    (ψ.restrictNormal_commutes Alg_100 x).symm
  exact ⟨⟨(ψ.restrictNormal' Alg_100).toRingEquiv, fun x hx =>
    e.injective ((k x).symm.trans (hσ x hx))⟩, k⟩

theorem embedding_comp_fixed (hσ : ∀ z ∈ M, σ (e z) = e z) :
    (σ : ℂ →+* ℂ).comp (e.comp (algebraMap M Alg_100)) = e.comp (algebraMap M Alg_100) :=
  RingHom.ext fun z => hσ z z.2

end DualLieFrames.T
