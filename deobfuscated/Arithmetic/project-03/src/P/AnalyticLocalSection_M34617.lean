import P.AbelianUniformizationCondition_M17225

namespace PairedCoreHypotheses

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain int_106
variable {K F : Equ_100}

structure AnalyticLocalSection (X : Abe_100 K) where
  U : X.X.left.Opens
  t : Fin (dim X) → Γ(X.X.left, U)
  exp : ∀ σ : K →+* ℂ, ∃ u : (Fin (dim X) → ℂ) →+ WittCoordinateLift X σ, AbelianUniformizationCondition t u

def local_section_number_field_place_condition : Prop := ∀ (K : Equ_100) (X : Abe_100 K), Nonempty (AnalyticLocalSection X)

def local_section_dedekind_factorization_condition : Prop :=
  ∀ (K : Equ_100) (X : Abe_100 K) (U : X.X.left.Opens) (t : Fin (dim X) → Γ(X.X.left, U))
    (σ : K →+* ℂ) (u : (Fin (dim X) → ℂ) →+ WittCoordinateLift X σ), AbelianUniformizationCondition t u →
    DiscreteTopology u.ker ∧ Submodule.span ℝ (u.ker : Set (Fin (dim X) → ℂ)) = ⊤

def card_nsmul_ker_eq_pow_twice_dim : Prop :=
  ∀ (K : Equ_100) (X : Abe_100 K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (i : K →+* Ω) (n : ℕ), n ≠ 0 →
    Nat.card (nsmulAddMonoidHom (α := WittCoordinateLift X i) n).ker = n ^ (2 * dim X)

end PairedCoreHypotheses
