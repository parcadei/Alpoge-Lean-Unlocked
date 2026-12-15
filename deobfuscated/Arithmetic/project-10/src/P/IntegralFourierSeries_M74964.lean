module
public import P.TwoCubic_M22568

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

noncomputable def frobenius_trace (W : WeierstrassCurve ℤ) (p : ℕ) : ℤ :=
  p - Nat.card {z : ZMod p × ZMod p // (W.map (Int.castRingHom (ZMod p))).toAffine.Equation z.1 z.2}

def frobenius_trace_1 (W : WeierstrassCurve ℤ) (p : ℕ) : ℤ := if (p : ℤ) ∣ W.Δ then 0 else 1

def weierstrass_coefficient_condition_1 (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧ ∀ p n : ℕ, p.Prime →
    a (p * n) = frobenius_trace W p * a n - if p ∣ n then frobenius_trace_1 W p * p * a (n / p) else 0

def has_fourier_coefficients {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ)

noncomputable def integer_q_series (a : ℕ → ℤ) (q : ℂ) : ℂ := ∑' n : ℕ, (a n : ℂ) / n * q ^ n

noncomputable def integral_fourier_series (a : ℕ → ℤ) (τ : ℍ) : ℂ := integer_q_series a (Function.Periodic.qParam 1 τ)

def period_pair_condition_1 (Γ : Subgroup SL(2, ℤ)) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) : Prop :=
  ∀ γ ∈ Γ, ∀ τ : ℍ, c * (integral_fourier_series a (γ • τ) - integral_fourier_series a τ) ∈ L.lattice

noncomputable def period_vanishing_order (Γ : Subgroup SL(2, ℤ)) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) : ℕ∞ :=
  ⨆ w : ℂ, {x : MulAction.orbitRel.Quotient Γ ℍ |
    ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * integral_fourier_series a τ - w ∈ L.lattice}.encard

noncomputable def cusp_form_size {M : ℕ} (f : CuspForm (Gamma0 M) 2) : ℝ :=
  ∑ᶠ σ : SL(2, ℤ) ⧸ Gamma0 M, ∫ z in ((↑) : ℍ → ℂ) '' ModularGroup.fd,
    ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ofComplex z)‖ ^ 2

def cusp_form_matches_curve (W : WeierstrassCurve ℤ) (L : PeriodPair) {M : ℕ} (f : CuspForm (Gamma0 M) 2) :
    Prop :=
  W.Δ ≠ 0 ∧ IsGloballyMinimal_1 W ∧ is_period_pair (W.map (Int.castRingHom ℂ)) L ∧ 1 ≤ M ∧
    has_fourier_coefficients f (W.baseChange ℚ).LFunction

def curve_analytic_condition : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2), cusp_form_matches_curve W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ period_pair_condition_1 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        period_vanishing_order (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧ (D : ℝ) ≤ C * (M : ℝ) ^ (2 + δ)

def weierstrass_analytic_compatibility : Prop := SmoothHypersurfaceEstimates → curve_analytic_condition

def analytic_uniformization_condition_1 : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → is_period_pair (W.map (Int.castRingHom ℂ)) L → 1 ≤ M →
    weierstrass_coefficient_condition_1 W a → has_fourier_coefficients f a →
      ∃ c : ℕ, 1 ≤ c ∧ (c : ℝ) ≤ C * log (2 * M) ∧ period_pair_condition_1 (Gamma0 M) a c L

def analytic_weierstrass_condition_1 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → has_fourier_coefficients f a → period_pair_condition_1 (Gamma0 M) a c L →
      ∃ D : ℕ, period_vanishing_order (Gamma0 M) a c L = D ∧
        D * period_pair_height L ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * cusp_form_size f

def weierstrass_analytic_estimate : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c D : ℕ) (L : PeriodPair), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → has_fourier_coefficients f a → period_pair_condition_1 (Gamma0 M) a c L → period_vanishing_order (Gamma0 M) a c L = D →
      D * period_pair_height L = 4 * π ^ 2 * (c : ℝ) ^ 2 * cusp_form_size f

def admissible_coefficients (a : ℕ → ℤ) : Prop := ∀ n : ℕ, |(a n : ℝ)| ≤ n.divisors.card * √n

def elliptic_uniformization_condition : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M →
    has_fourier_coefficients f a → admissible_coefficients a → cusp_form_size f ≤ C * (M : ℝ) ^ (1 + δ)

def weierstrass_analytic_condition_1 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), p.Prime →
    (¬ (p : ℤ) ∣ W.Δ → frobenius_trace W p ^ 2 ≤ 4 * p) ∧
    ((p : ℤ) ∣ W.Δ → frobenius_trace W p ^ 2 = if (p : ℤ) ∣ W.c₄ then 0 else 1)

def admissible_weierstrass_coefficients : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ), weierstrass_coefficient_condition_1 W a → admissible_coefficients a

def weierstrass_analytic_hypothesis : Prop := weierstrass_analytic_condition_1 → admissible_weierstrass_coefficients

def weierstrass_analytic_condition : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W →
    weierstrass_coefficient_condition_1 W (W.baseChange ℚ).LFunction

def weierstrass_analytic_condition_2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), W.Δ ≠ 0 →
    weierstrass_coefficient_condition_1 W a → has_fourier_coefficients f a → weierstrass_conductor_1 W ∣ M

def weierstrass_analyticity_1 : Prop :=
  weierstrass_analytic_condition → admissible_weierstrass_coefficients → weierstrass_analytic_condition_2 → analytic_uniformization_condition_1 → analytic_weierstrass_condition_1 →
    elliptic_uniformization_condition → sharp_szpiro_condition_1 → szpiro_growth_property → curve_analytic_condition

def weierstrass_period_condition_1 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → has_fourier_coefficients f a →
    AnalyticOnNhd ℂ (integer_q_series a) (Metric.ball 0 1) ∧
    (∀ (σ : SL(2, ℤ)) (τ : ℍ), HasDerivAt (fun z : ℂ => integral_fourier_series a (σ • ofComplex z))
      (2 * π * Complex.I * ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ) τ) ∧
    (∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ,
      integral_fourier_series a (γ • τ) - integral_fourier_series a τ = integral_fourier_series a (γ • τ') - integral_fourier_series a τ') ∧
    ∀ σ : SL(2, ℤ), ∃ l : ℂ, Filter.Tendsto (fun τ : ℍ => integral_fourier_series a (σ • τ)) atImInfty (nhds l)

open scoped Classical in
noncomputable def weierstrass_uniformization (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  if z ∈ L.lattice then 0
  else -2 / (L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃)

def weierstrass_integral_q_expansion : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (a : ℕ → ℤ), W.Δ ≠ 0 →
    is_period_pair (W.map (Int.castRingHom ℂ)) L → weierstrass_coefficient_condition_1 W a →
      ∃ b : ℕ → ℤ, ∀ᶠ q in nhds (0 : ℂ),
        HasSum (fun n : ℕ => (b n : ℂ) * q ^ n) (weierstrass_uniformization (W.map (Int.castRingHom ℂ)) L (integer_q_series a q))

def curve_analytic_condition_1 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M →
    weierstrass_coefficient_condition_1 W a → has_fourier_coefficients f a → ∃ m : ℕ, 1 ≤ m ∧ m ≤ 60 ∧
      ∀ γ ∈ Gamma0 M, ∃ γ' ∈ Gamma1 M, ∀ τ : ℍ,
        m * (integral_fourier_series a (γ • τ) - integral_fourier_series a τ) = integral_fourier_series a (γ' • τ) - integral_fourier_series a τ

end Corollaries_1
