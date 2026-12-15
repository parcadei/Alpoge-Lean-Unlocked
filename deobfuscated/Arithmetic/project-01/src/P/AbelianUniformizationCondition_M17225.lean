import P.WittCoordinateLift_M82723

namespace PairedCoreHypotheses

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain int_106
open scoped DualNumber Polynomial
variable {K F : Equ_100}
section Neron_1

open Classical in
noncomputable def ev {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure AbelianUniformizationCondition {X : Abe_100 F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ WittCoordinateLift X σ) : Prop where
  surj : Function.Surjective u
  integral_of_derivation_valuation_bounds : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).derivation_compatibility_of_realizations ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => ev (u z).derivation_compatibility_of_realizations V s) {z | ⊤ ≤ (u z).derivation_compatibility_of_realizations ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).derivation_compatibility_of_realizations ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => ev (u z).derivation_compatibility_of_realizations U (t i)) (ContinuousLinearMap.id ℂ (I → ℂ)) 0

variable [NumberField F] [NumberField K]
end Neron_1

variable [NumberField F]
end PairedCoreHypotheses
