import P.IntermediateNumberFieldCondition_M25731
import P.Value_M52103
import P.EquivariantAdditionCriterion_M74768
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open AlgebraicGeometry NumberField Neron_1 int_106 PairedCoreHypotheses is_dependent_over_set MvPolynomial

def abelian_variety_condition_2 {K : Type} [Field K] (A : AbelianVariety_1 K) : Prop := ∃ 𝒩 : SmoothSeparatedModel A (𝓞 K), IsProper 𝒩.hom

def projective_point_condition_1 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (a : K →+* L)
  (A : AbelianVariety_1 K), abelian_variety_condition_2 A → ∃ (A' : AbelianVariety_1 L) (ψ : A.coordinate_field_of_two_families →+* A'.coordinate_field_of_two_families),
    IsCompositum_1 a (algebraMap K _) (algebraMap L _) ψ ∧ abelian_variety_condition_2 A'

def projective_weierstrass_point_condition : Prop := ∀ (K : Equ_100) [NumberField K], (∃ A : AbelianVariety_1 K, A.dim = 0 ∧ abelian_variety_condition_2 A) ∧
  ∀ A B : AbelianVariety_1 K, abelian_variety_condition_2 A → abelian_variety_condition_2 B →
    ∃ C : AbelianVariety_1 K, C.dim = A.dim + B.dim ∧ abelian_variety_condition_2 C

def has_projective_point : Prop := ∀ (W : WeierstrassCurve.Projective Alg_100) [W.IsElliptic] (x : W.Point → Fin 3 → Alg_100),
  (∀ P, P.point = ⟦x P⟧) →
    EquivariantRadialContraction (RingHom.id Alg_100) (fun (a : W.Point × W.Point) (j : Fin 2) => x (![a.1, a.2] j)) fun a => x (a.1 - a.2)

def projective_point_condition_3 : Prop := ∀ (W : WeierstrassCurve.Projective Alg_100) [W.IsElliptic], Prime W.polynomial ∧
  (∀ p : MvPolynomial (Fin 3) Alg_100, (∀ y, W.Equation y → eval y p = 0) → W.polynomial ∣ p) ∧
  (∀ y, y ≠ 0 → W.Equation y → W.Nonsingular y) ∧ Nat.card {P : W.Point // 2 • P = 0} = 4

def PadicRowComparison {K : Equ_100} (A : Abe_100 K) (c : SmoothCoordinateFrame A.X (Fin 3)) (f : MvPolynomial (Fin 3) K) : Prop :=
  ∀ (R : Type) [CommRing R] (e : K →+* R) (y : Fin 3 → R), (∃ j, IsUnit (y j)) →
    ((∃ P : WittCoordinateLift A e, c.EtaleSolution P.derivation_compatibility_of_realizations y) ↔ eval₂ e y f = 0)

def projective_weierstrass_criterion : Prop := has_projective_point → projective_point_condition_3 → ∀ (K : Equ_100) [NumberField K] (W : WeierstrassCurve.Projective K)
  [W.IsElliptic], ∃ (A : Abe_100 K) (c : SmoothCoordinateFrame A.X (Fin 3)), PairedCoreHypotheses.dim A = 1 ∧ PadicRowComparison A c W.polynomial

def smooth_weierstrass_chart : Prop := ∀ (O B : Type) [CommRing O] [CommRing B] [Algebra O B] (W : WeierstrassCurve.Projective O)
  (k : Fin 3) (φ : MvPolynomial (Fin 3) O →ₐ[O] B), IsUnit W.Δ → Function.Surjective φ →
    RingHom.ker φ = Ideal.span {W.polynomial, X k - 1} → Algebra.Smooth O B

def unit_discriminant_reduction : Prop := smooth_weierstrass_chart → ∀ (K : Equ_100) [NumberField K] (W : WeierstrassCurve.Projective (𝓞 K)) (A : Abe_100 K)
  (c : SmoothCoordinateFrame A.X (Fin 3)), IsUnit W.Δ → PadicRowComparison A c (map (algebraMap (𝓞 K) K) W.polynomial) →
    abelian_variety_condition_2 (⟨A.X, A.grp, A.proper, A.integral⟩ : AbelianVariety_1 K)

def weierstrass_point_condition_1 : Prop := projective_point_condition_1 → projective_weierstrass_point_condition → has_projective_point → projective_point_condition_3 → projective_weierstrass_criterion → smooth_weierstrass_chart →
  unit_discriminant_reduction → intermediate_number_field_condition_7

end w_arith.AbelianHeights_1.Dual
