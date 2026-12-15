module
public import P.EtaleSolution_M71087
public import P.SharpInequalityAt_M24050

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

def integer_pair_size (x k : ℤ) : ℕ := ∏ p ∈ k.natAbs.primeFactors, if (p : ℤ) ∣ x then p ^ 2 else p

def IsGloballyMinimal_1 (W : WeierstrassCurve ℤ) : Prop :=
  ∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
    W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|

def weierstrass_conductor_1 (W : WeierstrassCurve ℤ) : ℕ := integer_pair_size W.c₄ W.Δ

def szpiro_pair_condition (x y : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ x ∧ (p : ℤ) ^ 6 ∣ y)

def szpiro_condition : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
    |(x : ℝ)| ≤ C * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (2 + δ)

def szpiro_condition_4 : Prop := SmoothHypersurfaceEstimates → szpiro_condition

def szpiro_conjecture_1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 → szpiro_pair_condition x y →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ≤
      C * (integer_pair_size x (x ^ 3 - y ^ 2) : ℝ) ^ (6 + δ)

def szpiro_estimate_1 : Prop := SmoothHypersurfaceEstimates → szpiro_conjecture_1

def szpiro_discriminant_conjecture : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    (|W.Δ| : ℝ) ≤ C * (weierstrass_conductor_1 W : ℝ) ^ (6 + δ)

def szpiro_conjecture_7 : Prop := SmoothHypersurfaceEstimates → szpiro_discriminant_conjecture

def szpiro_growth_property : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) ≤ C * (weierstrass_conductor_1 W : ℝ) ^ (6 + δ)

def szpiro_growth_of_hypersurface_estimates : Prop := SmoothHypersurfaceEstimates → szpiro_growth_property

def szpiro_uniformity_condition : Prop :=
  ∀ X : ℕ, {q : ℤ × ℤ | ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ IsGloballyMinimal_1 W ∧
    weierstrass_conductor_1 W ≤ X ∧ q = (W.c₄, W.c₆)}.Finite

section NumberField

variable {F : Type} [Field F] [NumberField F]

def DivAt_1 (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) : Prop :=
  v.valuation F x ≤ WithZero.exp (-(n : ℤ))

noncomputable def finite_place_order (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ := -WithZero.log (v.valuation F x)

def IntegralAt_1 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  DivAt_1 v W.a₁ 0 ∧ DivAt_1 v W.a₂ 0 ∧ DivAt_1 v W.a₃ 0 ∧ DivAt_1 v W.a₄ 0 ∧ DivAt_1 v W.a₆ 0

def IsModelAt_1 (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F) : Prop :=
  (∃ C : WeierstrassCurve.VariableChange F, W' = C • W) ∧ IntegralAt_1 v W'

noncomputable def minDiscOrd_1 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  sInf {n : ℕ | ∃ W', IsModelAt_1 v W W' ∧ ¬ DivAt_1 v W'.Δ (n + 1)}

open scoped Classical in
noncomputable def condExp_1 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  if minDiscOrd_1 v W = 0 then 0
  else if ∃ W', IsModelAt_1 v W W' ∧ ¬ DivAt_1 v W'.Δ (minDiscOrd_1 v W + 1) ∧ ¬ DivAt_1 v W'.c₄ 1 then 1
  else 2

noncomputable def logMinDisc_1 (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (minDiscOrd_1 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

noncomputable def logTameCond_1 (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (condExp_1 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

def jInv_1 (W : WeierstrassCurve F) : F := W.c₄ ^ 3 / W.Δ

end NumberField

def szpiro_inequality_condition : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc_1 W ≤ (6 + δ) * logTameCond_1 W + A * (1 + log |(discr F : ℝ)|)

def szpiro_conjecture_2 : Prop := Uniform_1 → szpiro_inequality_condition

def szpiro_height_condition_2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc_1 W ≤ (6 + δ) * (logTameCond_1 W + log |(discr F : ℝ)| / d) + C

def weak_szpiro_conjecture : Prop := abc_field_inequality → szpiro_height_condition_2

def bilinear_comparison_condition : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (jInv_1 W) ≤ (6 + δ) * logTameCond_1 W + A * (1 + log |(discr F : ℝ)|)

def szpiro_discriminant_condition : Prop := Uniform_1 → bilinear_comparison_condition

def szpiro_conductor_condition_1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (jInv_1 W) ≤ (6 + δ) * (logTameCond_1 W + log |(discr F : ℝ)| / d) + C

def uniform_szpiro_bound : Prop := abc_field_inequality → szpiro_conductor_condition_1

def modified_szpiro_conjecture : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))),
    {j : F | ∃ W : WeierstrassCurve F, W.Δ ≠ 0 ∧ j = jInv_1 W ∧ ∀ v ∉ S, minDiscOrd_1 v W = 0}.Finite

def szpiro_height_condition_1 : Prop := bilinear_comparison_condition → modified_szpiro_conjecture

def gcd_normalized_abc_bound (ε K : ℝ) : Prop :=
  ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b = c →
    ((max (max |a| |b|) |c| : ℤ) : ℝ) ≤ K * (Int.gcd a b : ℝ) *
      (naturalRadical_1 ((a / (Int.gcd a b : ℤ)) * (b / (Int.gcd a b : ℤ)) * (c / (Int.gcd a b : ℤ))).natAbs : ℝ) ^ (1 + ε)

def szpiro_pairing_condition : Prop := ∀ ε K : ℝ, NaturalInequalityAt_1 ε K → gcd_normalized_abc_bound ε K

def cubic_square_difference_bound (ε K : ℝ) : Prop :=
  ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ^ ((1 - 5 * ε) / 6) ≤
      K * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (1 + ε)

def cube_square_gap_bound_of_abc : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → gcd_normalized_abc_bound ε K → cubic_square_difference_bound ε K

def szpiro_estimate : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ K : ℝ, cubic_square_difference_bound ε K) → szpiro_condition

def szpiro_pair_power_inequality (ε K : ℝ) : Prop :=
  ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 → szpiro_pair_condition x y →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ^ ((1 - 5 * ε) / 6) ≤
      K * (integer_pair_size x (x ^ 3 - y ^ 2) : ℝ) ^ (1 + ε)

def uniform_error_of_szpiro_bound : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → gcd_normalized_abc_bound ε K → szpiro_pair_power_inequality ε K

def szpiro_bound_4 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ K : ℝ, szpiro_pair_power_inequality ε K) → szpiro_conjecture_1

def finite_place_order_hypothesis : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W → ∀ u : ℕ, 0 < u →
    (u : ℤ) ^ 4 ∣ W.c₄ → (u : ℤ) ^ 6 ∣ W.c₆ → u ≤ 6

def szpiro_bound_with_loss_and_constant (ε K : ℝ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤
      6 ^ 12 * (K * (36 * (weierstrass_conductor_1 W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε))

def szpiro_bound_of_conjecture_and_uniform_error : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → finite_place_order_hypothesis → szpiro_pair_power_inequality ε K → szpiro_bound_with_loss_and_constant ε K

def szpiro_hypothesis : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ K : ℝ, szpiro_bound_with_loss_and_constant ε K) → szpiro_growth_property

def szpiro_inequality : Prop := szpiro_growth_property → szpiro_discriminant_conjecture

def szpiro_bound_condition : Prop := szpiro_growth_property → szpiro_uniformity_condition

section h_arg_8719

variable {F : Type} [Field F] [NumberField F]

noncomputable def local_discriminant_order_1 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  (finite_place_order v W.Δ - minDiscOrd_1 v W) / 12

noncomputable def local_discriminant_order (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  finite_place_order v W.c₄ - 4 * local_discriminant_order_1 v W

noncomputable def local_szpiro_exponent (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  finite_place_order v W.c₆ - 6 * local_discriminant_order_1 v W

noncomputable def local_conductor_exponent (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  min (3 * local_discriminant_order v W) (min (2 * local_szpiro_exponent v W) (minDiscOrd_1 v W + finite_place_order v (1728 : F)))

end h_arg_8719

def minimal_model_invariants_divisibility : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F),
    W.Δ ≠ 0 → IsModelAt_1 v W W' → ¬ DivAt_1 v W'.Δ (minDiscOrd_1 v W + 1) → ∀ t : ℕ,
      DivAt_1 v W'.c₄ (4 * t) → DivAt_1 v W'.c₆ (6 * t) → DivAt_1 v (6 : F) t

open scoped Classical in
def local_conductor_szpiro_inequality : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F),
    W.Δ ≠ 0 → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
      local_conductor_exponent v W + (if v.valuation F (jInv_1 W / 1728) ≠ 1 ∨
          v.valuation F (jInv_1 W / 1728 - 1) ≠ 1 then 1 else 0) ≤
        local_discriminant_order v W + local_szpiro_exponent v W + condExp_1 v W + 4 * finite_place_order v (6 : F)

def szpiro_conjecture_condition : Prop := minimal_model_invariants_divisibility → local_conductor_szpiro_inequality

def szpiro_height_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
    logMinDisc_1 W ≤ ht (jInv_1 W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (local_conductor_exponent v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ∧
    3 * ((∑ᶠ v : HeightOneSpectrum (𝓞 F), (local_discriminant_order v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F) ≤ ht (jInv_1 W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (local_conductor_exponent v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ∧
    2 * ((∑ᶠ v : HeightOneSpectrum (𝓞 F), (local_szpiro_exponent v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F) ≤ ht (jInv_1 W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (local_conductor_exponent v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F + log 2

def szpiro_discriminant_bound_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → (W.c₄ = 0 ∨ W.c₆ = 0) →
    logMinDisc_1 W ≤ 5 * logTameCond_1 W + 12 * log 6

def szpiro_height_bound_1 (d : ℕ) (ε A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
    (1 - 5 * ε) / 6 * max (logMinDisc_1 W) (ht (jInv_1 W) - log 1728) ≤
      (1 + ε) * (logTameCond_1 W + 8) + A * (1 + log |(discr F : ℝ)|)

def szpiro_height_bound_of_etale_solution : Prop :=
  ∀ (d : ℕ) (ε A : ℝ), 0 < ε → ε < 1 / 5 → EtaleSolution d ε A → local_conductor_szpiro_inequality → szpiro_height_bound → szpiro_discriminant_bound_1 →
    szpiro_height_bound_1 d ε A

def degree_error_bound (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
    (1 - 5 * ε) / 6 * max (logMinDisc_1 W) (ht (jInv_1 W) - log 1728) ≤
      (1 + ε) * (logTameCond_1 W + 8 + log |(discr F : ℝ)| / d) + C

def degree_error_bound_of_szpiro_estimates : Prop :=
  ∀ (d : ℕ) (ε C : ℝ), 0 < ε → ε < 1 / 5 → SharpInequalityAt_1 d ε C → local_conductor_szpiro_inequality → szpiro_height_bound →
    szpiro_discriminant_bound_1 → degree_error_bound d ε C

def szpiro_uniform_condition : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∀ d : ℕ, ∃ A : ℝ, szpiro_height_bound_1 d ε A) → szpiro_inequality_condition ∧ bilinear_comparison_condition

def szpiro_height_condition : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∀ d : ℕ, ∃ C : ℝ, degree_error_bound d ε C) →
    szpiro_height_condition_2 ∧ szpiro_conductor_condition_1

end Corollaries_1
