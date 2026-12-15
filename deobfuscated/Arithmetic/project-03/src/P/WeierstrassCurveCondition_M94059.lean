module
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.NumberTheory.EllipticDivisibilitySequence

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve Polynomial
open scoped Classical

def elliptic_model_condition : Prop :=
  ∀ (R : Type) [CommRing R] (b c d : R), IsEllipticSequence (normEDS b c d)

def weierstrass_curve_condition_4 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (x y : K) (h : W.toAffine.Nonsingular x y)
    (n : ℤ), (n • Affine.Point.some x y h = 0 ↔ (W.ΨSq n).eval x = 0) ∧
      ((W.ΨSq n).eval x ≠ 0 →
        (n • Affine.Point.some x y h).xRep 0 = (W.Φ n).eval x / (W.ΨSq n).eval x)

def elliptic_division_condition : Prop := elliptic_model_condition → weierstrass_curve_condition_4

end Corollaries_1
