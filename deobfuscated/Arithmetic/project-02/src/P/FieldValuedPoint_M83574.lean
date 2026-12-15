import Mathlib

noncomputable section
namespace w_arith
open CategoryTheory AlgebraicGeometry Module

def SmoothCurve_1.formsOn_1 (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (A : Set K) : Submodule k Ω[K⁄k] :=
  Submodule.span k {s | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k K u}

def SmoothCurve_1.constants_1 {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (.of R)) :
    R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

def SmoothCurve_1.localRing_1 {X : Scheme.{0}} [IsIntegral X] (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

def SmoothCurve_1.exists_polynomial_of_independent_ratios {X : Scheme.{0}} [IsIntegral X] (U : X.Opens) : Set X.functionField :=
  {f | ∃ (h : genericPoint X ∈ U) (a : Γ(X, U)), X.presheaf.germ U _ h a = f}

structure SmoothCurve_1 (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]

namespace SmoothCurve_1
attribute [instance] smooth proper integral
variable {F : Type} [Field F] (C : SmoothCurve_1 F)

instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom

abbrev field : Type := C.X.functionField

instance : Algebra F C.field := (constants_1 C.hom).toAlgebra

def filtered_piece_le_homogeneous_image : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, formsOn_1 F (localRing_1 x)

def prime_matrix_condition_of_siegel_geometry : ℕ := finrank F C.filtered_piece_le_homogeneous_image

def FieldValuedPoint : Type := {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}

def FieldValuedPoint.exists_balanced_affine_rescaling {C : SmoothCurve_1 F} (x : C.FieldValuedPoint) : C.X := x.1 (IsLocalRing.closedPoint F)

def frobenius_lift_condition (O : ValuationSubring F) : Prop := ∃ (𝒳 : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  Smooth t ∧ IsProper t ∧ IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype))

def uniform_curve_point_bound (C' : SmoothCurve_1 F) : Prop := ∃ e : C.X ≅ C'.X, e.hom ≫ C'.hom = C.hom

def period_generator_1 (U : C.X.Opens) : Submodule F C.field := Submodule.span F (exists_polynomial_of_independent_ratios U)

def Isc_100 (U V : C.X.Opens) : Prop := IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤

abbrev curve_open_pair_data (U V : C.X.Opens) : Type :=
  C.period_generator_1 (U ⊓ V) ⧸ (C.period_generator_1 U ⊔ C.period_generator_1 V).submoduleOf (C.period_generator_1 (U ⊓ V))

def uniform_mordell_count_bound_1 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve_1 F), FiniteDimensional F C.filtered_piece_le_homogeneous_image ∧
  (∃ U V, C.Isc_100 U V) ∧ ∀ U V, C.Isc_100 U V → FiniteDimensional F (C.curve_open_pair_data U V) ∧ finrank F (C.curve_open_pair_data U V) = C.prime_matrix_condition_of_siegel_geometry

def Birational_1 : Prop := ∀ (F : Type) [Field F] (C C' : SmoothCurve_1 F),
  C.uniform_curve_point_bound C' ↔ Nonempty (C.field ≃ₐ[F] C'.field)

open NumberField IsDedekindDomain

def uniform_mordell_count_bound (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F), 2 ≤ C.prime_matrix_condition_of_siegel_geometry →
  ENat.card C.FieldValuedPoint ≤ G (C.prime_matrix_condition_of_siegel_geometry + finrank ℚ F)

def uniform_mordell_bound_1 {F : Type} [Field F] [NumberField F] (C : SmoothCurve_1 F) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Prop := ∀ l ∉ S, C.frobenius_lift_condition (l.valuation F).valuationSubring

def uniform_mordell_bound_statement : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
  2 ≤ g → ∃ (n : ℕ) (C : Fin n → SmoothCurve_1 F), ∀ C' : SmoothCurve_1 F, C'.prime_matrix_condition_of_siegel_geometry = g → C'.uniform_mordell_bound_1 S →
    ∃ i, C'.uniform_curve_point_bound (C i)

def branch_index_type : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 0 < g →
  ∃ (C : SmoothCurve_1 F) (S : Finset (HeightOneSpectrum (𝓞 F))), C.prime_matrix_condition_of_siegel_geometry = g ∧ Nonempty C.FieldValuedPoint ∧ C.uniform_mordell_bound_1 S

end SmoothCurve_1
end w_arith
