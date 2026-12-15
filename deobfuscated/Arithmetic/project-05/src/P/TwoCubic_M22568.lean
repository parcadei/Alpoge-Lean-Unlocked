module
public import P.FinitePlaceOrder_M44073

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module MeasureTheory

def twoCubic_1 {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : R) : R :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

noncomputable def curveArea_1 (W : WeierstrassCurve ℂ) : ℝ := 2 * ∫ x : ℂ, ‖twoCubic_1 W x‖⁻¹

noncomputable def real_curve_invariant (W : WeierstrassCurve ℝ) : ℝ :=
  2 * ∫ x in {x : ℝ | 0 < twoCubic_1 W x}, (√(twoCubic_1 W x))⁻¹

def is_period_pair (W : WeierstrassCurve ℂ) (L : PeriodPair) : Prop :=
  L.g₂ = W.c₄ / 12 ∧ L.g₃ = W.c₆ / 216

noncomputable def period_pair_height (L : PeriodPair) : ℝ := |(L.ω₁ * (starRingEnd ℂ) L.ω₂).im|

noncomputable def complex_curve_height (W : WeierstrassCurve ℂ) : ℝ := max (‖W.c₄‖ ^ 3) (‖W.c₆‖ ^ 2)

noncomputable def faltingsHeightInt_1 (W : WeierstrassCurve ℤ) : ℝ :=
  -(1 / 2) * log (curveArea_1 (W.map (Int.castRingHom ℂ)))

section NumberField

variable {F : Type} [Field F] [NumberField F]

noncomputable def szpiro_ratio (W : WeierstrassCurve F) : ℝ :=
  (logMinDisc_1 W - (∑ σ : F →+* ℂ, log (‖σ W.Δ‖ * curveArea_1 (W.map σ) ^ 6)) / finrank ℚ F) / 12

noncomputable def naiveCurveHeight_1 (W : WeierstrassCurve F) : ℝ :=
  logMinDisc_1 W + (∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv_1 W)‖)) / finrank ℚ F

end NumberField

def two_cubic_sharp_szpiro_conjecture : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    faltingsHeightInt_1 W ≤ (1 / 2 + δ) * log (weierstrass_conductor_1 W) + C

def sharp_szpiro_conjecture_5 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    c * (weierstrass_conductor_1 W : ℝ) ^ (-(1 / 2 + δ)) ≤ real_curve_invariant (W.map (Int.castRingHom ℝ)) ∧
    ∀ L : PeriodPair, is_period_pair (W.map (Int.castRingHom ℂ)) L → ∀ ω ∈ L.lattice, ω ≠ 0 →
      c * (weierstrass_conductor_1 W : ℝ) ^ (-(1 / 2 + δ)) ≤ ‖ω‖

def discriminant_divisor_count_conductor_bound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    ((∏ p ∈ W.Δ.natAbs.primeFactors, (W.Δ.natAbs.factorization p + 1) : ℕ) : ℝ) ≤
      C * (weierstrass_conductor_1 W : ℝ) ^ δ

def szpiro_with_discriminant_error : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naiveCurveHeight_1 W ≤ (6 + δ) * logTameCond_1 W + A * (1 + log |(discr F : ℝ)|)

def szpiro_with_normalized_discriminant : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naiveCurveHeight_1 W ≤ (6 + δ) * (logTameCond_1 W + log |(discr F : ℝ)| / d) + C

def szpiro_ratio_log_tame_conductor_bound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      szpiro_ratio W ≤ (1 / 2 + δ) * logTameCond_1 W + A * (1 + log |(discr F : ℝ)|)

def sharp_szpiro_ratio_bound_fixed_degree : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      szpiro_ratio W ≤ (1 / 2 + δ) * (logTameCond_1 W + log |(discr F : ℝ)| / d) + C

def period_bound_consequences : Prop := SmoothHypersurfaceEstimates → two_cubic_sharp_szpiro_conjecture ∧ sharp_szpiro_conjecture_5 ∧ discriminant_divisor_count_conductor_bound

def sharp_szpiro_uniform_bound_1 : Prop := Uniform_1 → szpiro_with_discriminant_error ∧ szpiro_ratio_log_tame_conductor_bound

def sharp_szpiro_height_bound : Prop := abc_field_inequality → szpiro_with_normalized_discriminant ∧ sharp_szpiro_ratio_bound_fixed_degree

def faltings_height_bound_of_natural_inequality : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt_1 ε K →
    ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W →
      faltingsHeightInt_1 W ≤
        log 6 + (log K + (1 + ε) * log (36 * (weierstrass_conductor_1 W : ℝ))) / (2 * (1 - 5 * ε))

def sharp_szpiro_discriminant_bound : Prop := two_cubic_sharp_szpiro_conjecture → SmoothHypersurfaceEstimates

def sharp_szpiro_conjecture_1 : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 → Integrable fun x : ℂ => ‖twoCubic_1 W x‖⁻¹

def sharp_szpiro_inequality : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 → complex_curve_height W ^ (-(1 / 6 : ℝ)) ≤ curveArea_1 W

def sharp_szpiro_inequality_of_conjecture : Prop := sharp_szpiro_conjecture_1 → sharp_szpiro_inequality

def complex_curve_area_height_bound : Prop :=
  ∃ C : ℝ, ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 →
    curveArea_1 W ≤ C * complex_curve_height W ^ (-(1 / 6 : ℝ)) * (1 + log (complex_curve_height W / ‖W.Δ‖))

def integrable_on_inv_sqrt_two_cubic : Prop :=
  ∀ W : WeierstrassCurve ℝ, W.Δ ≠ 0 →
    IntegrableOn (fun x : ℝ => (√(twoCubic_1 W x))⁻¹) {x : ℝ | 0 < twoCubic_1 W x}

def two_cubic_hypothesis : Prop :=
  ∀ W : WeierstrassCurve ℝ, W.Δ ≠ 0 →
    (1 / 3) * max (|W.c₄| ^ 3) (W.c₆ ^ 2) ^ (-(1 / 12 : ℝ)) ≤ real_curve_invariant W

def sharp_szpiro_conjecture_of_bound : Prop := integrable_on_inv_sqrt_two_cubic → two_cubic_hypothesis

def sharp_szpiro_conjecture_2 : Prop :=
  ∀ (L : PeriodPair) (n : ℕ), 4 ≤ n →
    ((2 * n + 1) * (n - 3) : ℂ) * ((2 * n - 1) * L.G (2 * n)) =
      3 * ∑ m ∈ Finset.Icc 2 (n - 2),
        ((2 * m - 1) * L.G (2 * m)) * ((2 * ((n - m : ℕ) : ℂ) - 1) * L.G (2 * (n - m)))

def sharp_szpiro_conjecture : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), is_period_pair W L → ∀ ω ∈ L.lattice, ω ≠ 0 →
    complex_curve_height W ^ (-(1 / 12 : ℝ)) ≤ ‖ω‖

def sharp_szpiro_uniform_bound_2 : Prop := sharp_szpiro_conjecture_2 → sharp_szpiro_conjecture

def sharp_szpiro_condition_1 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), is_period_pair W L →
    (1 / 2) * complex_curve_height W ^ (-(1 / 6 : ℝ)) ≤ period_pair_height L

def covolume_bound_of_period_lower_bound : Prop := sharp_szpiro_conjecture → sharp_szpiro_condition_1

def sharp_szpiro_conjecture_3 : Prop :=
  ∀ L : PeriodPair, (∀ x : ℂ, ∃ z ∉ L.lattice, L.weierstrassP z = x) ∧
    ∀ z ∉ L.lattice, ∀ w ∉ L.lattice, L.weierstrassP z = L.weierstrassP w →
      z - w ∈ L.lattice ∨ z + w ∈ L.lattice

def weierstrass_integral_eq_period_covolume : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), is_period_pair W L → curveArea_1 W = period_pair_height L

def sharp_szpiro_conjecture_implication : Prop := sharp_szpiro_conjecture_3 → weierstrass_integral_eq_period_covolume

def sharp_szpiro_conjecture_4 : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 → ∃ L : PeriodPair, is_period_pair W L

def sharp_szpiro_condition_10 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (C : WeierstrassCurve.VariableChange ℂ),
    ‖(C • W).Δ‖ * curveArea_1 (C • W) ^ 6 = ‖W.Δ‖ * curveArea_1 W ^ 6

def minimal_model_szpiro_base_change_identities : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    logMinDisc_1 (W.baseChange ℚ) = log |(W.Δ : ℝ)| ∧
    logTameCond_1 (W.baseChange ℚ) = log (weierstrass_conductor_1 W) ∧
    szpiro_ratio (W.baseChange ℚ) = faltingsHeightInt_1 W

def sharp_szpiro_conjecture_for_two_cubics : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    12 * szpiro_ratio W ≤ naiveCurveHeight_1 W + log 1729

def sharp_szpiro_conjecture_of_inequality : Prop := sharp_szpiro_inequality → sharp_szpiro_conjecture_for_two_cubics

def sharp_szpiro_conductor_bound : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    naiveCurveHeight_1 W ≤ 12 * szpiro_ratio W + 6 * log (1 + ht (jInv_1 W)) + C

def sharp_szpiro_local_condition : Prop := sharp_szpiro_inequality → complex_curve_area_height_bound → sharp_szpiro_conductor_bound

def naive_curve_height_bound_via_j : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
    naiveCurveHeight_1 W ≤ ht (jInv_1 W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (local_conductor_exponent v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def sharp_szpiro_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (ε B : ℝ), W.Δ ≠ 0 → 0 < ε →
    ε < 1 / 5 → -(1 + ε) * log 2 ≤ B →
    (W.c₄ ≠ 0 → W.c₆ ≠ 0 → ht (jInv_1 W / 1728) ≤ (1 + ε) * logarithmicRadical_1 (jInv_1 W / 1728) + B) →
      (1 - 5 * ε) / 6 * naiveCurveHeight_1 W ≤ (1 + ε) * (logTameCond_1 W + 9) + B

def sharp_szpiro_of_height_and_discriminant_bounds : Prop :=
  local_conductor_szpiro_inequality → szpiro_height_bound → szpiro_discriminant_bound_1 → naive_curve_height_bound_via_j → sharp_szpiro_condition

def szpiro_height_reductions_of_auxiliary_estimates : Prop := sharp_szpiro_condition → sharp_szpiro_conjecture_for_two_cubics → sharp_szpiro_uniform_bound_1 ∧ sharp_szpiro_height_bound

def is_dedekind_bound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ

def sharp_szpiro_global_condition : Prop :=
  sharp_szpiro_inequality → two_cubic_hypothesis → sharp_szpiro_conjecture → is_dedekind_bound → szpiro_growth_property →
    two_cubic_sharp_szpiro_conjecture ∧ sharp_szpiro_conjecture_5 ∧ discriminant_divisor_count_conductor_bound

def sharp_szpiro_of_natural_inequality_bounds : Prop :=
  sharp_szpiro_inequality → (∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt_1 ε K → szpiro_bound_with_loss_and_constant ε K) → faltings_height_bound_of_natural_inequality

def szpiro_discriminant_bound : Prop := sharp_szpiro_inequality → complex_curve_area_height_bound → two_cubic_sharp_szpiro_conjecture → szpiro_growth_property

def exists_bounded_curve_of_coprime_sum : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ IsGloballyMinimal_1 W ∧ (c : ℤ) ^ 2 ≤ 2 * |W.c₄| ∧
      weierstrass_conductor_1 W ≤ 4 * naturalRadical_1 (a * b * c)

def szpiro_conductor_condition : Prop := exists_bounded_curve_of_coprime_sum → szpiro_growth_property → SmoothHypersurfaceEstimates

end Corollaries_1
