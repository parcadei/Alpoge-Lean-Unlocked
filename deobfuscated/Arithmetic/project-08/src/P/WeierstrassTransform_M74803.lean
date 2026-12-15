module
public import P.QuotientCurveInvariantsAtSpecialJ_M37975

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve
open scoped Classical PowerSeries Polynomial

noncomputable def weierstrass_transform {L : Type} [Field L] (r : RatFunc L) : RatFunc L :=
  (algebraMap L[X] (RatFunc L) (Polynomial.derivative r.num) *
        algebraMap L[X] (RatFunc L) r.denom -
      algebraMap L[X] (RatFunc L) r.num *
        algebraMap L[X] (RatFunc L) (Polynomial.derivative r.denom)) /
    algebraMap L[X] (RatFunc L) r.denom ^ 2

noncomputable def weierstrass_rational_function_2 {L : Type} [Field L] (A B : L) : RatFunc L :=
  RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B

noncomputable def weierstrass_rat_transform {L : Type} [Field L] (A B : L) (h : RatFunc L) : RatFunc L :=
  weierstrass_rational_function_2 A B * weierstrass_transform h + (3 * RatFunc.X ^ 2 + RatFunc.C A) / 2 * h

def weierstrass_a_expression {R : Type} [CommRing R] (A : R) (p : ℕ) (x : ℕ → R) : R :=
  A - 5 * ∑ k ∈ Finset.Ico 1 p, (3 * x k ^ 2 + A)

def weierstrass_ab_expression {R : Type} [CommRing R] (A B : R) (p : ℕ) (x : ℕ → R) : R :=
  B - 7 * ∑ k ∈ Finset.Ico 1 p, (5 * x k ^ 3 + 3 * A * x k + 2 * B)

noncomputable def weierstrass_rational_function {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) : RatFunc L :=
  RatFunc.X + ∑ k ∈ Finset.Ico 1 p,
    (RatFunc.C (3 * x k ^ 2 + A) / (RatFunc.X - RatFunc.C (x k)) +
      2 * RatFunc.C (x k ^ 3 + A * x k + B) / (RatFunc.X - RatFunc.C (x k)) ^ 2)

def division_sequence_condition {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) : Prop :=
  weierstrass_rational_function_2 A B * weierstrass_transform (weierstrass_rational_function A B p x) ^ 2 =
    weierstrass_rational_function A B p x ^ 3 + RatFunc.C (weierstrass_a_expression A p x) * weierstrass_rational_function A B p x +
      RatFunc.C (weierstrass_ab_expression A B p x)

def elliptic_series_condition : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (W : WeierstrassCurve F) (p : ℕ) (T : W.toAffine.Point),
    W.a₁ = 0 → W.a₂ = 0 → W.a₃ = 0 → W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p →
      division_sequence_condition W.a₄ W.a₆ p (fun k => (k • T).xRep 0)

def elliptic_polynomial_identity : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧),
    division_sequence_condition (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) →
      ∃ h : RatFunc (LaurentSeries K),
        (RatFunc.C (HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) (weierstrass_a_expression A p x))) *
              weierstrass_rational_function (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
                (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) +
            RatFunc.C (HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) (weierstrass_ab_expression A B p x)))) /
          (2 * (weierstrass_rational_function (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
                  (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) ^ 3 +
                RatFunc.C (HahnSeries.ofPowerSeries ℤ K (weierstrass_a_expression A p x)) *
                  weierstrass_rational_function (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
                    (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) +
                RatFunc.C (HahnSeries.ofPowerSeries ℤ K (weierstrass_ab_expression A B p x)))) =
        (RatFunc.C (HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) A)) * RatFunc.X +
              RatFunc.C (HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) B))) /
            (2 * weierstrass_rational_function_2 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B)) +
          weierstrass_rat_transform (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) h

def linear_coeffs_zero_of_weierstrass_transform : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (A B a b : L) (h : RatFunc L), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    RatFunc.C a + RatFunc.C b * RatFunc.X = weierstrass_rat_transform A B h → a = 0 ∧ b = 0

def weierstrass_cubic_derivative_decomposition : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (A B α β : L), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    ∃ (a b : L) (U : L[X]),
      Polynomial.C α * Polynomial.X + Polynomial.C β =
          2 * (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B) *
              (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.derivative U) -
            U * (3 * Polynomial.X ^ 2 + Polynomial.C A) ∧
        2 * (4 * A ^ 3 + 27 * B ^ 2) * b = 3 * (2 * A * β - 3 * B * α)

def weierstrass_rat_transform_identity : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (A B e : L),
    RatFunc.C (3 * e ^ 2 + A) / (RatFunc.X - RatFunc.C e) +
        2 * RatFunc.C (e ^ 3 + A * e + B) / (RatFunc.X - RatFunc.C e) ^ 2 =
      RatFunc.X - RatFunc.C e + weierstrass_rat_transform A B (-2 / (RatFunc.X - RatFunc.C e))

def weierstrass_rational_function_condition : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (A B A' B' : L) (I : RatFunc L) (U : L[X]),
    weierstrass_rational_function_2 A B * weierstrass_transform I ^ 2 = I ^ 3 + RatFunc.C A' * I + RatFunc.C B' →
    weierstrass_transform I ≠ 0 →
      weierstrass_rat_transform A B
          (Polynomial.aeval I U / (I ^ 3 + RatFunc.C A' * I + RatFunc.C B') * weierstrass_transform I) =
        Polynomial.aeval I (Polynomial.derivative U) -
          Polynomial.aeval I U * (3 * I ^ 2 + RatFunc.C A') /
            (2 * (I ^ 3 + RatFunc.C A' * I + RatFunc.C B'))

def weierstrass_series_condition_1 : Prop :=
  laurent_multiple_x_power_series_lift → quotient_curve_invariants_at_special_j → torsion_product_discriminant_identity → elliptic_series_condition →
    elliptic_polynomial_identity → linear_coeffs_zero_of_weierstrass_transform → weierstrass_cubic_derivative_decomposition → weierstrass_rat_transform_identity →
      weierstrass_rational_function_condition → elliptic_prime_bound_1

end Corollaries_1
