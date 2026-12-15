import P.LocalCharacterExpansionCondition_M56556
import P.CMFieldProperties_M78056

noncomputable section
namespace w_arith.SmoothCurve_1
open PolynomialLinearAlgebra_1 CategoryTheory AlgebraicGeometry Module IntermediateField NumberField Polynomial
open scoped LaurentSeries

def regular_at_point {X : Scheme.{0}} [IsIntegral X] (x : X) (f : X.functionField) : Prop :=
  ∃ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x), algebraMap _ X.functionField a = f

variable {F : Type} [Field F]

def curve_reduction_condition_1 (C : SmoothCurve_1 F) (T : Set C.X) (O : ValuationSubring F) : Prop := ∃ (𝒳 Z : Scheme.{0})
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (z : Z ⟶ 𝒳), Smooth t ∧ IsProper t ∧
    IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype)) ∧ IsClosedImmersion z ∧ Etale (z ≫ t) ∧
      i ⁻¹' Set.range z = T

variable (F) in
structure Pair : Type 1 where
  C : SmoothCurve_1 F
  x : C.FieldValuedPoint
  Δ : Finset C.X
  closed : ∀ y ∈ Δ, IsClosed {y}
  off : x.exists_balanced_affine_rescaling ∉ Δ

namespace Pair
variable (P : Pair F)

def residue_degree_eq_finrank_of_surjective : ℕ := ∑ y ∈ P.Δ, P.C.hom.residueDegree y

def prime_field_compatibility (O : ValuationSubring F) : Prop := P.C.curve_reduction_condition_1 (insert P.x.exists_balanced_affine_rescaling P.Δ) O

def regular_ideal_condition (j : P.C.field →ₐ[F] F⸨X⸩) (I : Ideal (regular_away_from_pole_algebra j)) : Prop :=
  ∀ f (a : regular_away_from_pole_algebra j), j f = a.1 → (a ∈ I ↔ ∀ y ∈ P.Δ, regular_at_point y f)

def monic_regularity_divisor_and_generator (u : P.C.field) (f : F[X]) : Prop := F⟮u⟯ = ⊤ ∧ u ∉ localRing_1 P.x.exists_balanced_affine_rescaling ∧ f.Monic ∧
  ∀ p : F[X], f ∣ p ↔ ∀ y ∈ P.Δ, regular_at_point y (aeval u p)

end Pair

def BoundedPowerSeriesSum {C : SmoothCurve_1 F} (j : C.field →ₐ[F] F⸨X⸩) (y : C.FieldValuedPoint) (χ : regular_away_from_pole_algebra j →ₐ[F] F) : Prop :=
  ∀ f (a : regular_away_from_pole_algebra j), j f = a.1 → regular_at_point y.exists_balanced_affine_rescaling (f - algebraMap F _ (χ a))

def laurent_genus_and_radical_ideal_existence : Prop := ∀ (F : Type) [Field F] [PerfectField F] (P : Pair F) j, is_local_expansion P.x j →
  laurent_genus_condition P.C.prime_matrix_condition_of_siegel_geometry (regular_away_from_pole_algebra j) ∧
    ∃ I, P.regular_ideal_condition j I ∧ I ≠ ⊥ ∧ I.IsRadical ∧ finrank F (regular_away_from_pole_algebra j ⧸ I) = P.residue_degree_eq_finrank_of_surjective

def sharp_mordell_bound_8 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve_1 F) (x : C.FieldValuedPoint) j
  (I : Ideal (regular_away_from_pole_algebra j)), is_local_expansion x j → I ≠ ⊥ → I.IsRadical → ∃ Δ h h', (Pair.mk C x Δ h h').regular_ideal_condition j I

def WeightedLevelRepresentation : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve_1 F) (x : C.FieldValuedPoint) j, is_local_expansion x j →
  ∃ e : {y : C.FieldValuedPoint // y ≠ x} ≃ (regular_away_from_pole_algebra j →ₐ[F] F), ∀ y χ, BoundedPowerSeriesSum j y.1 χ ↔ χ = e y

def genus_zero_and_separable_polynomial_realization : Prop := ∀ (F : Type) [Field F] [PerfectField F], (∀ P : Pair F, (P.C.prime_matrix_condition_of_siegel_geometry = 0 ↔ ∃ u f,
  P.monic_regularity_divisor_and_generator u f) ∧ ∀ u f, P.monic_regularity_divisor_and_generator u f → f.Separable ∧ f.natDegree = P.residue_degree_eq_finrank_of_surjective) ∧
    ∀ f : F[X], f.Monic → f.Separable → ∃ (P : Pair F) (u : P.C.field), P.monic_regularity_divisor_and_generator u f

def sharp_mordell_hypothesis : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (w : FinitePlace F)
  (O : ValuationSubring F), (∀ a, a ∈ O ↔ w a ≤ 1) → (∀ j I, 0 < P.C.prime_matrix_condition_of_siegel_geometry → is_local_expansion P.x j → P.regular_ideal_condition j I →
    (P.prime_field_compatibility O ↔ ideal_absolute_value_condition_1 P.C.prime_matrix_condition_of_siegel_geometry I w.1)) ∧ ∀ u f, P.monic_regularity_divisor_and_generator u f → (P.prime_field_compatibility O ↔ iterated_derivative_bound f w)

def auxiliary_lie_span_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) (x : C.FieldValuedPoint)
  (w : FinitePlace F) (O : ValuationSubring F), (∀ a, a ∈ O ↔ w a ≤ 1) →
    (C.frobenius_lift_condition O ↔ C.curve_reduction_condition_1 {x.exists_balanced_affine_rescaling} O) ∧
      ∀ j, 0 < C.prime_matrix_condition_of_siegel_geometry → is_local_expansion x j → (C.frobenius_lift_condition O ↔ GoodReduction_1 C.prime_matrix_condition_of_siegel_geometry (regular_away_from_pole_algebra j) w.1)

def valuation_operator_compatibility : Prop := ∀ (F : Type) [Field F] [NumberField F] (g n : ℕ) (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F)
  (I : Ideal A) (w : FinitePlace F), Function.Injective χ → (∀ a, a ∈ I ↔ ∀ i, χ i a = 0) →
    (ideal_absolute_value_condition_1 g I w.1 ↔ sharp_mordell_character_bound g χ w.1)

end w_arith.SmoothCurve_1
