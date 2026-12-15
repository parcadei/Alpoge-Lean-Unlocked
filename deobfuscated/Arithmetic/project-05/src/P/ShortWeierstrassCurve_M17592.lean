module
public import P.FinitePrimeConditionOfWeierstrass_M83014
public import Mathlib.NumberTheory.Padics.PadicNumbers

@[expose] public section

namespace Corollaries_1

open scoped WithZero

def short_weierstrass_curve {R : Type*} [CommRing R] (A B : R) : WeierstrassCurve R := ⟨0, 0, 0, A, B⟩

def reduces_to_singular_point {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {A B : K} :
    (short_weierstrass_curve A B).toAffine.Point → Prop
  | .zero => False
  | .some x y _ => v x ≤ 1 ∧ v y < 1 ∧ v (3 * x ^ 2 + A) < 1

def padic_curve_condition : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A ≤ 1 → v B ≤ 1 → ∀ P Q : (short_weierstrass_curve A B).toAffine.Point,
      ¬ reduces_to_singular_point v P → ¬ reduces_to_singular_point v Q → ¬ reduces_to_singular_point v (P - Q)

def weierstrass_valuation_condition_1 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A = 1 → v B ≤ 1 → ∀ n : ℕ, v (4 * A ^ 3 + 27 * B ^ 2) = WithZero.exp (-(n : ℤ)) →
      ∀ P : (short_weierstrass_curve A B).toAffine.Point, ¬ reduces_to_singular_point v ((n + 2).factorial • P)

def weierstrass_padic_condition_1 : Prop := padic_curve_condition → weierstrass_valuation_condition_1

def weierstrass_padic_condition : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A < 1 → v B < 1 → ¬ (v A ≤ WithZero.exp (-4) ∧ v B ≤ WithZero.exp (-6)) →
      ∀ P : (short_weierstrass_curve A B).toAffine.Point, ¬ reduces_to_singular_point v ((12 : ℕ) • P)

def weierstrass_valuation_hypothesis : Prop := padic_curve_condition → weierstrass_padic_condition

def weierstrass_local_valuation_condition : Prop :=
  padic_curve_condition → weierstrass_valuation_condition_1 → weierstrass_padic_condition →
    finite_prime_weierstrass_polynomial_condition ∧ weierstrass_relation_condition ∧ weierstrass_height_condition

end Corollaries_1
