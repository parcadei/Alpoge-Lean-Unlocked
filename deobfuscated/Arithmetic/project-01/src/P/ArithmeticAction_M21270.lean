import P.ScaledBallMeanLeIntegral_M16593
import P.Value_M43720

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1
open AbelianSetting_1 CategoryTheory AlgebraicGeometry MonObj NumberField Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev IteratedIdealBounds (g : ℕ) (R : Type) := Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R

section
variable {F : Type} [Field F] (i : F →+* Algebraic_1) (G H : Grp (Over (Spec (.of F))))

def has_ring_endomorphism_presentation (R : Type) [Ring R] : Prop := ∃ φ : R ≃ (G ⟶ G), ∀ a b,
  φ (a * b) = φ b ≫ φ a ∧ (φ (a + b)).hom.hom = (φ a).hom.hom * (φ b).hom.hom

variable {G H} in
def kernel (f : G ⟶ H) : Set (Over.mk (specMap_1 i) ⟶ G.X) := {P | P ≫ f.hom.hom = 1}

def SquareCornerBounds (X : ℕ) : Prop := (∃ f : G ⟶ H, (kernel i f).Finite) → ∃ f : G ⟶ H, (kernel i f).encard ≤ X
end

variable {K : Ground_1} (X : ℕ) (A B : AbelianVariety_1 K)

abbrev disjoint_average_norm_dist_bounds : Grp (Over (Spec (.of Algebraic_1))) := (Over.pullback (specMap_1 (algebraMap K Algebraic_1))).mapGrp.obj A.toGrp

abbrev TranslatedThresholdFamily : Type := A.FieldValuedPoint (algebraMap K Algebraic_1)

variable {A} in
def arithmeticAction_1 (s : Algebraic_1 ≃ₐ[K] Algebraic_1) (P : TranslatedThresholdFamily A) : TranslatedThresholdFamily A :=
  (Over.homMk (specMap_1 (s : Algebraic_1 →+* Algebraic_1)) (by
    simp only [Over.mk_hom, specMap_1, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)) :
    Over.mk (specMap_1 (algebraMap K Algebraic_1)) ⟶ Over.mk (specMap_1 (algebraMap K Algebraic_1))) ≫ P

variable {A B} in
def preserves_translated_thresholds (n : ℕ) (φ : TranslatedThresholdFamily A → TranslatedThresholdFamily B) : Prop := ∀ P Q, P ^ n = 1 → Q ^ n = 1 → φ (P * Q) = φ P * φ Q

def IsCM_1 (x : Algebraic_1) : Prop := ∃ y, ∀ e : Algebraic_1 →+* ℂ, e y = starRingEnd ℂ (e x)

def torsion_bound_condition : Prop := SquareCornerBounds (algebraMap K Algebraic_1) A.toGrp B.toGrp X ∧ SquareCornerBounds (RingHom.id _) (disjoint_average_norm_dist_bounds A) (disjoint_average_norm_dist_bounds B) X

def torsion_map_lifting : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ n ≠ 0, ∀ φ : TranslatedThresholdFamily A → TranslatedThresholdFamily B, preserves_translated_thresholds n φ →
  (∀ s P, P ^ n = 1 → φ (arithmeticAction_1 s P) = arithmeticAction_1 s (φ P)) →
    ∃ f : A.toGrp ⟶ B.toGrp, ∀ P : TranslatedThresholdFamily A, P ^ n = 1 → P ≫ f.hom.hom = φ P ^ N

def torsion_finiteness_condition : Prop := ∀ n ≠ 0, ∀ H : Subgroup (TranslatedThresholdFamily A), (∀ P ∈ H, P ^ n = 1 ∧ ∀ s, arithmeticAction_1 s P ∈ H) →
  ∃ (N : ℕ) (u : A.toGrp ⟶ A.toGrp), 0 < N ∧ N ≤ X ∧ (∀ P : TranslatedThresholdFamily A, P ^ n = 1 → P ≫ u.hom.hom ∈ H) ∧
    (∀ P ∈ H, ∃ Q : TranslatedThresholdFamily A, Q ^ n = 1 ∧ Q ≫ u.hom.hom = P ^ N) ∧ (n.Prime → X < n → ∀ P ∈ H, P ≫ u.hom.hom = P)

def marked_label_condition : Prop := ∀ n ≠ 0, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ φ : TranslatedThresholdFamily A → TranslatedThresholdFamily A, preserves_translated_thresholds n φ →
  (∀ (u : A.toGrp ⟶ A.toGrp) (P : TranslatedThresholdFamily A), P ^ n = 1 → φ (P ≫ u.hom.hom) = φ P ≫ u.hom.hom) →
    ∃ l : List (Algebraic_1 ≃ₐ[K] Algebraic_1), ∀ P, P ^ n = 1 → φ P ^ N = (l.map (arithmeticAction_1 · P)).prod

def torsion_conjecture_1 : Prop :=
  {P : TranslatedThresholdFamily A | IsOfFinOrder P ∧ ∀ s, (∀ x, IsCM_1 x → s x = x) → arithmeticAction_1 s P = P}.encard ≤ X ∧
    {P : A.FieldValuedPoint (RingHom.id K) | IsOfFinOrder P}.encard ≤ X

def uniform_torsion_bound : Prop := A.relative_dimension_eq_one ≠ 0 → ∀ l : ℕ, l.Prime →
  (∀ s : Algebraic_1 ≃ₐ[K] Algebraic_1, (∀ ζ, IsOfFinOrder ζ → s ζ = ζ) →
    ∃ k, ∀ P : TranslatedThresholdFamily A, P ^ l = 1 → arithmeticAction_1 (s ^ l ^ k) P = P) → l ≤ X

def torsion_growth_condition : Prop := ∀ g d, ∃ S : Finset (Subring (IteratedIdealBounds g ℤ)), S.card ≤ bound g d ∧ (∀ R ∈ S, Order (bound g d) R) ∧
  ∀ (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K), finrank ℚ K ≤ d → A.relative_dimension_eq_one = g →
    (∃ R ∈ S, has_ring_endomorphism_presentation (disjoint_average_norm_dist_bounds A) R) ∧ ∃ R ∈ S, has_ring_endomorphism_presentation A.toGrp R

def torsion_bound_property : Prop := ∀ g d, ∃ S : Finset (LieSubalgebra ℚ (IteratedIdealBounds g ℚ) × IteratedIdealBounds g ℤ), S.card ≤ bound g d ∧
  (∀ x ∈ S, ApproximateRootTranslations (bound g d) x) ∧
  ∀ (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K), finrank ℚ K ≤ d → A.relative_dimension_eq_one = g → ∀ σ,
    (∃ Λ, A.is_period_lattice σ Λ) ∧ ∀ Λ, A.is_period_lattice σ Λ → ∃ P j E, Dua_100 Λ P j ∧ is_compatible_complex_structure j E ∧ (congruence_orbit_bound j, E) ∈ S

def torsion_conjecture : Prop := ∀ g d (K : Ground_1) [NumberField K] (A B : AbelianVariety_1 K), finrank ℚ K ≤ d → A.relative_dimension_eq_one ≤ g →
  B.relative_dimension_eq_one ≤ g → torsion_bound_condition (bound g d) A B ∧ torsion_map_lifting (bound g d) A B ∧ torsion_finiteness_condition (bound g d) A ∧ marked_label_condition (bound g d) A ∧
    torsion_conjecture_1 (bound g d) A ∧ uniform_torsion_bound (bound g d) A

def CMFieldProperties_1 : Prop := (∀ ζ, IsOfFinOrder ζ → IsCM_1 ζ) ∧ ∀ (F : Ground_1) [NumberField F],
  IsTotallyReal F ∨ IsCMField F → ∀ x ∈ F, IsCM_1 x

end TorsionPoints_1
