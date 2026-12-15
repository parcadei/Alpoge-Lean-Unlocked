import Mathlib

namespace Eff_100

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Height
open scoped Polynomial nonZeroDivisors ComplexConjugate

section Galois
variable {Ω : Type} [Field Ω]

def bou_100 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

abbrev Alg_100 := AlgebraicClosure ℚ

abbrev Equ_100 := IntermediateField ℚ Alg_100

noncomputable abbrev compatible_group_actions (k : Equ_100) := bou_100 (k : Set Alg_100)

def padic_automorphism_condition {p : ℕ} [Fact p.Prime] (e : Alg_100 →+* PadicAlgCl p) (q : ℕ) (g : RingAut Alg_100) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

end Galois

structure Abe_100 (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] Abe_100.grp Abe_100.proper Abe_100.integral

section ValuationRingParametrization
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev specMap_1 (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev spec (i : F →+* R) : Over (Spec (.of F)) := Over.mk (specMap_1 i)

noncomputable def induced_scheme_morphism_1 {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    spec i' ⟶ spec i :=
  Over.homMk (specMap_1 ψ) (by
    simp only [Over.mk_hom, specMap_1, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end ValuationRingParametrization

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

instance (A : Abe_100 F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

def WittCoordinateLift (A : Abe_100 F) (i : F →+* R) : Type := Additive (spec i ⟶ A.X)

open MonObj in
noncomputable instance (A : Abe_100 F) (i : F →+* R) : AddCommGroup (WittCoordinateLift A i) :=
  inferInstanceAs (AddCommGroup (Additive (spec i ⟶ A.X)))

def WittCoordinateLift.hom {A : Abe_100 F} {i : F →+* R} (P : WittCoordinateLift A i) : spec i ⟶ A.X := Additive.toMul P

noncomputable def WittCoordinateLift.derivation_compatibility_of_realizations {A : Abe_100 F} {i : F →+* R} (P : WittCoordinateLift A i) : Spec (.of R) ⟶ A.X.left :=
  P.hom.left

theorem WittCoordinateLift.ext {A : Abe_100 F} {i : F →+* R} {P Q : WittCoordinateLift A i} (h : P.derivation_compatibility_of_realizations = Q.derivation_compatibility_of_realizations) : P = Q :=
  Over.OverMorphism.ext (f := P.hom) (g := Q.hom) h

noncomputable def WittCoordinateLift.map (A : Abe_100 F) {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R')
    (h : ψ.comp i = i') : WittCoordinateLift A i →+ WittCoordinateLift A i' where
  toFun P := Additive.ofMul (induced_scheme_morphism_1 ψ h ≫ P.hom)
  map_zero' := MonObj.comp_one (induced_scheme_morphism_1 ψ h)
  map_add' P Q := MonObj.comp_mul (induced_scheme_morphism_1 ψ h) P.hom Q.hom

noncomputable def dim (A : Abe_100 F) : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K : Equ_100}

abbrev TranslatedThresholdFamily (A : Abe_100 K) : Type := WittCoordinateLift A (algebraMap K Alg_100)

theorem automorphism_fixes_base_map (g : compatible_group_actions K) : (g.1 : Alg_100 →+* Alg_100).comp (algebraMap K Alg_100) = algebraMap K Alg_100 :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : Abe_100 K) : DistribMulAction (compatible_group_actions K) (TranslatedThresholdFamily A) where
  smul g P := WittCoordinateLift.map A (g.1 : Alg_100 →+* Alg_100) (automorphism_fixes_base_map g) P
  one_smul P := by
    apply WittCoordinateLift.ext
    show specMap_1 (RingHom.id Alg_100) ≫ P.derivation_compatibility_of_realizations = _
    simp [specMap_1]
  mul_smul g h P := by
    apply WittCoordinateLift.ext
    show specMap_1 ((g.1 : Alg_100 →+* Alg_100).comp (h.1 : Alg_100 →+* Alg_100)) ≫ P.derivation_compatibility_of_realizations =
      specMap_1 (g.1 : Alg_100 →+* Alg_100) ≫ specMap_1 (h.1 : Alg_100 →+* Alg_100) ≫ P.derivation_compatibility_of_realizations
    simp [specMap_1]
  smul_zero g := map_zero (WittCoordinateLift.map A _ (automorphism_fixes_base_map g))
  smul_add g := map_add (WittCoordinateLift.map A _ (automorphism_fixes_base_map g))
abbrev Pad_200 (K : Equ_100) := HeightOneSpectrum (𝓞 K)

structure TaggedMatrixPreservation (w : Pad_200 K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : Alg_100 →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : Alg_100)‖ < 1

attribute [instance] TaggedMatrixPreservation.prime

def Isr_100 (w : Pad_200 K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

def preserves_valuation_subring (w : Pad_200 K) (g : compatible_group_actions K) : Prop := ∃ E : TaggedMatrixPreservation w, padic_automorphism_condition E.e 1 g.1

def frobenius_action_compatible (A : Abe_100 K) (w : Pad_200 K) (g : compatible_group_actions K) : Prop :=
  ∀ (n : ℕ) (P : TranslatedThresholdFamily A), ¬ Isr_100 w n → n • P = 0 → g • P = P

def iterated_derivative_bound (A : Abe_100 K) (w : Pad_200 K) : Prop := ∀ g, preserves_valuation_subring w g → frobenius_action_compatible A w g

open Classical in
noncomputable def ev {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure AbelianUniformizationCondition {F : Equ_100} {X : Abe_100 F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ WittCoordinateLift X σ) : Prop where
  surj : Function.Surjective u
  integral_of_derivation_valuation_bounds : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).derivation_compatibility_of_realizations ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => ev (u z).derivation_compatibility_of_realizations V s) {z | ⊤ ≤ (u z).derivation_compatibility_of_realizations ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).derivation_compatibility_of_realizations ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => ev (u z).derivation_compatibility_of_realizations U (t i)) (ContinuousLinearMap.id ℂ (I → ℂ)) 0

end Eff_100
