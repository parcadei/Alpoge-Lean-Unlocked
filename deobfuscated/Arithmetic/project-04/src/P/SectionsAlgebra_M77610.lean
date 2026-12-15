module
public import P.GeometricIndependenceCondition_M22121

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open CategoryTheory AlgebraicGeometry Filter Topology TensorProduct

namespace AbelianVariety_1

variable {F : Type} [Field F]

@[instance_reducible] def sections_algebra (A : AbelianVariety_1 F) (W : A.toOver.left.Opens) :
    Algebra F Γ(A.toOver.left, W) :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
    A.toOver.left.presheaf.map (homOfLE le_top).op).hom.toAlgebra

end AbelianVariety_1

def affine_sections_complex_base_change_is_domain : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety_1 F) (σ : F →+* ℂ) (W : A.toOver.left.Opens),
    Nonempty W → IsAffineOpen W →
      letI := σ.toAlgebra
      letI := A.sections_algebra W
      IsDomain (ℂ ⊗[F] Γ(A.toOver.left, W))

def scheme_condition_5 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety_1 F), Algebra.trdeg F A.coordinate_field_of_two_families ≤ A.dim

def scheme_morphism_condition_4 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety_1 F) (σ : F →+* ℂ) (W : A.toOver.left.Opens),
    Nonempty W → IsAffineOpen W →
      letI := σ.toAlgebra
      letI := A.sections_algebra W
      Algebra.trdeg ℂ (ℂ ⊗[F] Γ(A.toOver.left, W)) ≤ A.dim

def scheme_presentation_condition : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety_1 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.poi_100 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety_1.AbelianExponentialMap t u →
    N.det ≠ 0 →
    ∀ (W : A.toOver.left.Opens) (_ : Nonempty W), IsAffineOpen W → ∀ z₀ : Fin A.dim → ℂ,
      (∀ᶠ z in 𝓝 z₀, ⊤ ≤ (Additive.toMul (A.matrix_period_point u N M z)).left ⁻¹ᵁ W) →
      ∃ (s : Fin A.dim → Γ(A.toOver.left, W)) (L : (Fin A.dim → ℂ) ≃L[ℂ] (Fin A.dim → ℂ)),
        HasStrictFDerivAt (fun z i =>
          AbelianVariety_1.sectionValue_1 (Additive.toMul (A.matrix_period_point u N M z)).left W (s i))
          (L : (Fin A.dim → ℂ) →L[ℂ] (Fin A.dim → ℂ)) z₀

def scheme_morphism_condition : Prop :=
  affine_sections_complex_base_change_is_domain → scheme_condition_5 → scheme_morphism_condition_4

def scheme_fiber_condition : Prop :=
  affine_sections_complex_base_change_is_domain → scheme_morphism_condition_4 → scheme_presentation_condition → geometric_independence_condition

end w_arith.AbelianHeights_1
