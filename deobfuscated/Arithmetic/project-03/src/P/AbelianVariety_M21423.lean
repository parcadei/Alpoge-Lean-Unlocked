module
public import P.AffineFunctionFieldModel_M24128

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module

structure AbelianVariety_1 (F : Type) [Field F] where
  toOver : Over (Spec (.of F))
  grp : GrpObj toOver
  proper : IsProper toOver.hom
  integral : GeometricallyIntegral toOver.hom

attribute [instance] AbelianVariety_1.grp AbelianVariety_1.proper AbelianVariety_1.integral

namespace AbelianVariety_1

variable {F : Type} [Field F]

abbrev specOver_1 {R : Type} [CommRing R] (i : F →+* R) : Over (Spec (.of F)) :=
  Over.mk (Spec.map (CommRingCat.ofHom i))

instance (A : AbelianVariety_1 F) : IsCommMonObj A.toOver :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.toOver

def poi_100 (A : AbelianVariety_1 F) {R : Type} [CommRing R] (i : F →+* R) : Type :=
  Additive (specOver_1 i ⟶ A.toOver)

open MonObj in
instance (A : AbelianVariety_1 F) {R : Type} [CommRing R] (i : F →+* R) : AddCommGroup (A.poi_100 i) :=
  inferInstanceAs (AddCommGroup (Additive (specOver_1 i ⟶ A.toOver)))

def map_points (A : AbelianVariety_1 F) {R R' : Type} [CommRing R] [CommRing R'] {i : F →+* R}
    {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') : A.poi_100 i →+ A.poi_100 i' where
  toFun P := Additive.ofMul ((Over.homMk (U := specOver_1 i') (V := specOver_1 i)
    (Spec.map (CommRingCat.ofHom ψ)) (by
      simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])) ≫ Additive.toMul P)
  map_zero' := congrArg Additive.ofMul (MonObj.comp_one _)
  map_add' P Q := congrArg Additive.ofMul (MonObj.comp_mul _ (Additive.toMul P) (Additive.toMul Q))

def dim (A : AbelianVariety_1 F) : ℕ := ((topologicalKrullDim A.toOver.left).unbotD 0).toNat

instance (A : AbelianVariety_1 F) : IsIntegral A.toOver.left :=
  GeometricallyIntegral.isIntegral_of_subsingleton A.toOver.hom

abbrev coordinate_field_of_two_families (A : AbelianVariety_1 F) : Type := A.toOver.left.functionField

instance (A : AbelianVariety_1 F) : Nonempty (⊤ : A.toOver.left.Opens) :=
  ⟨⟨(inferInstance : Nonempty A.toOver.left).some, trivial⟩⟩

instance (A : AbelianVariety_1 F) : Algebra F A.coordinate_field_of_two_families :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
    A.toOver.left.germToFunctionField ⊤).hom.toAlgebra

open Classical in
def sectionValue_1 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure AbelianExponentialMap {A : AbelianVariety_1 F} {σ : F →+* ℂ} {I : Type} [Fintype I]
    {U : A.toOver.left.Opens} (t : I → Γ(A.toOver.left, U)) (u : (I → ℂ) →+ A.poi_100 σ) : Prop where
  surjective : Function.Surjective u
  analytic_ball_subalgebra : ∀ (V : A.toOver.left.Opens) (s : Γ(A.toOver.left, V)),
    IsOpen {z | ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => sectionValue_1 (Additive.toMul (u z)).left V s)
      {z | ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ V}
  zero_mem : ⊤ ≤ (Additive.toMul (u 0)).left ⁻¹ᵁ U
  hasFDerivAt : HasFDerivAt (fun z i => sectionValue_1 (Additive.toMul (u z)).left U (t i))
    (ContinuousLinearMap.id ℂ (I → ℂ)) 0

def is_abelian_period_matrix (A : AbelianVariety_1 F) (σ : F →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) :
    Prop :=
  ∃ (U : A.toOver.left.Opens) (t : Fin A.dim → Γ(A.toOver.left, U))
    (u : (Fin A.dim → ℂ) →+ A.poi_100 σ) (N : Matrix (Fin A.dim) (Fin A.dim) ℂ),
    AbelianExponentialMap t u ∧ N.det ≠ 0 ∧
    ∀ v, u (N.mulVec v) = 0 ↔ ∃ m : Fin A.dim ⊕ Fin A.dim → ℤ,
      v = (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ)

def admits_siegel_period_matrix (A : AbelianVariety_1 F) : Prop :=
  ∃ (σ : F →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ), Siegel_1 Ω ∧ A.is_abelian_period_matrix σ Ω

section NumberField

variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)}

abbrev abelian_variety_data (A : AbelianVariety_1 K) : Type := A.poi_100 (algebraMap K (AlgebraicClosure ℚ))

def galois_action_on_points (A : AbelianVariety_1 K) (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hγ : ∀ x : K, γ x = x) : A.abelian_variety_data →+ A.abelian_variety_data :=
  A.map_points (γ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) (RingHom.ext hγ)

def IsInertiaAt_1 (w : HeightOneSpectrum (𝓞 K)) (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : AlgebraicClosure ℚ →+* PadicAlgCl p),
    (∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : AlgebraicClosure ℚ)‖ < 1) ∧
    ∀ z, ‖e z‖ ≤ 1 → ‖e (γ z - z)‖ < 1

def local_reduction_condition_2 (A : AbelianVariety_1 K) (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x), IsInertiaAt_1 w γ →
    ∀ (n : ℕ) (P : A.abelian_variety_data), (n : 𝓞 K) ∉ w.asIdeal → n • P = 0 → A.galois_action_on_points γ hγ P = P

def galois_fixes_torsion_over_embedding (A : AbelianVariety_1 K) (n : ℕ) {L : Type} [Field L] [Algebra K L]
    (j : L →ₐ[K] AlgebraicClosure ℚ) : Prop :=
  ∀ (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x),
    (∀ x : L, γ (j x) = j x) → ∀ P : A.abelian_variety_data, n • P = 0 → A.galois_action_on_points γ hγ P = P

end NumberField

end AbelianVariety_1

def IsCompositum_1 {K L E E' : Type} [Field K] [Field L] [Field E] [Field E'] (a : K →+* L) (b : K →+* E)
    (c : L →+* E') (φ : E →+* E') : Prop :=
  φ.comp b = c.comp a ∧
    (letI := b.toAlgebra; letI := c.toAlgebra
      ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (φ ∘ x)) ∧
    Subfield.closure (Set.range c ∪ Set.range φ) = ⊤

end w_arith.AbelianHeights_1
