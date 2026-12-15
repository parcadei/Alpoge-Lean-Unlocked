module
public import P.TwoCubic_M22568

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

def szpiroIndex_1 (m : ℕ) : ℕ := 36 * m + 40

def szpiro_index_bound (m : ℕ) : ℕ := 3 * m + 7

def szpiro_constant_condition (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (x y : ℤ), x ^ 3 ≠ y ^ 2 →
    |(x : ℝ)| ≤ C m * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (2 + 1 / ((m : ℝ) + 1))

def unary_szpiro_bound (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (x y : ℤ), x ^ 3 ≠ y ^ 2 → szpiro_pair_condition x y →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ≤
      C m * (integer_pair_size x (x ^ 3 - y ^ 2) : ℝ) ^ (6 + 1 / ((m : ℝ) + 1))

def unary_growth_condition (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) ≤
      C m * (weierstrass_conductor_1 W : ℝ) ^ (6 + 1 / ((m : ℝ) + 1))

def szpiro_constant_bound (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    (|W.Δ| : ℝ) ≤ C m * (weierstrass_conductor_1 W : ℝ) ^ (6 + 1 / ((m : ℝ) + 1))

def szpiro_bound_condition_1 (B : ℕ → ℕ) : Prop :=
  ∀ (X : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal_1 W → weierstrass_conductor_1 W ≤ X →
    W.c₄.natAbs ≤ B X ∧ W.c₆.natAbs ≤ B X ∧ W.Δ.natAbs ≤ B X

def szpiro_uniform_bound (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    faltingsHeightInt_1 W ≤ (1 / 2 + 1 / ((m : ℝ) + 1)) * log (weierstrass_conductor_1 W) + C m

def szpiro_index_bound_condition (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    (weierstrass_conductor_1 W : ℝ) ^ (-(1 / 2 + 1 / ((m : ℝ) + 1))) ≤
        C m * real_curve_invariant (W.map (Int.castRingHom ℝ)) ∧
      ∀ L : PeriodPair, is_period_pair (W.map (Int.castRingHom ℂ)) L → ∀ ω ∈ L.lattice, ω ≠ 0 →
        (weierstrass_conductor_1 W : ℝ) ^ (-(1 / 2 + 1 / ((m : ℝ) + 1))) ≤ C m * ‖ω‖

def uniform_szpiro_condition (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    ((∏ p ∈ W.Δ.natAbs.primeFactors, (W.Δ.natAbs.factorization p + 1) : ℕ) : ℝ) ≤
      C m * (weierstrass_conductor_1 W : ℝ) ^ (1 / ((m : ℝ) + 1))

def szpiro_parameter_bound (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc_1 W ≤
        (6 + 1 / ((m : ℝ) + 1)) * logTameCond_1 W + A d m * (1 + log |(discr F : ℝ)|)

def szpiro_uniform_parameter_bound (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (jInv_1 W) ≤
        (6 + 1 / ((m : ℝ) + 1)) * logTameCond_1 W + A d m * (1 + log |(discr F : ℝ)|)

def SzpiroFieldSharpWith_1 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc_1 W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond_1 W + log |(discr F : ℝ)| / d) + C d m

def JInvariantHeightFieldSharpWith_1 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (jInv_1 W) ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond_1 W + log |(discr F : ℝ)| / d) + C d m

def szpiro_exponent_bound (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naiveCurveHeight_1 W ≤
        (6 + 1 / ((m : ℝ) + 1)) * logTameCond_1 W + A d m * (1 + log |(discr F : ℝ)|)

def GeneralisedSzpiroFieldSharpWith_1 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naiveCurveHeight_1 W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond_1 W + log |(discr F : ℝ)| / d) + C d m

def szpiro_two_parameter_bound (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      szpiro_ratio W ≤
        (1 / 2 + 1 / ((m : ℝ) + 1)) * logTameCond_1 W + A d m * (1 + log |(discr F : ℝ)|)

def binary_szpiro_constant_bound (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      szpiro_ratio W ≤
        (1 / 2 + 1 / ((m : ℝ) + 1)) * (logTameCond_1 W + log |(discr F : ℝ)| / d) + C d m

def szpiro_growth_condition (B : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (W : WeierstrassCurve F), W.Δ ≠ 0 →
      (∀ v ∉ S, minDiscOrd_1 v W = 0) →
        ht (jInv_1 W) ≤ 14 * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d +
          B d * (1 + log |(discr F : ℝ)|)

def initial_growth_bound (K : ℕ → ℕ) (m : ℕ) : ℕ := max (K (szpiroIndex_1 m)) 1 ^ 3

def sequence_threshold (K : ℕ → ℕ) (m : ℕ) : ℕ := max (K (szpiroIndex_1 m)) 1 ^ 7

def szpiro_bound_of_unary_function (K : ℕ → ℕ) (m : ℕ) : ℕ := 6 ^ 12 * 36 ^ 7 * max (K (szpiroIndex_1 m)) 1 ^ 7

def szpiro_index_threshold (K : ℕ → ℕ) (X : ℕ) : ℕ := szpiro_bound_of_unary_function K 0 * X ^ 7

def szpiro_recursive_growth_bound (K : ℕ → ℕ) (m : ℕ) : ℕ := 2 * max (K (szpiro_index_bound m)) 1 + 8

def iterated_parameter_bound (K : ℕ → ℕ) (m : ℕ) : ℕ := 3888 * max (K (szpiro_index_bound m)) 1 ^ 2

def final_growth_bound (K : ℕ → ℕ) (m : ℕ) : ℕ :=
  (14 * m + 14) ^ 2 ^ (7 * m + 7) * szpiro_bound_of_unary_function K 0

def szpiro_bound_of_binary_function (A : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 7 * (A d (szpiroIndex_1 m) + 12)

def szpiroFieldSharpConst_1 (C : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 7 * C d (szpiroIndex_1 m) + 72

def szpiro_auxiliary_bound (A : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 2 * (A d (szpiro_index_bound m) + 12)

def szpiro_degree_bound_at_index (C : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 2 * C d (szpiro_index_bound m) + 15

def szpiro_degree_bound (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := szpiro_bound_of_binary_function A d 0

end Corollaries_1
