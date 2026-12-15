module
public import P.LaurentCurve_M05031
public import P.DerivationTaylorSeries_M14780
public import P.TorsionPeriodValue_M87500

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 PowerSeries WeierstrassCurve Filter Topology
open scoped Classical

def analytic_weierstrass_condition_4 : Prop :=
  ∀ (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : ℂ) (T : (laurent_curve ℂ j₀).toAffine.Point)
    (x₁ h_arg_11591 : ℂ⟦X⟧) (φ : ℂ⟦X⟧), p.Prime → 5 ≤ p →
    weierstrass_parameter_condition p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ h_arg_11591 →
    constantCoeff h_arg_11591 = weierstrass_coordinate_1 j₀ θ (constantCoeff x₁) → laurent_point_series_condition p j₀ T φ →
      matrix_orbit_condition (j₀ : ℂ) (coeff 1 φ) φ

def elliptic_analytic_condition : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [Countable K], Nonempty (K →+* ℂ)

def analytic_weierstrass_condition : Prop :=
  elliptic_analytic_condition → analytic_weierstrass_condition_4 → matrix_orbit_of_laurent_point_series

def laurent_multiple_x_taylor_realization : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ) (T : (laurent_curve ℂ j₀).toAffine.Point) (x₁ : ℂ⟦X⟧),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → addOrderOf T = p →
    T.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ x₁ →
      ∀ k : ℕ, 0 < k → k < p → ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧
        (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ (derivation_taylor_series_1 f)

def local_curve_point_with_prescribed_multiples : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ) (T : (laurent_curve ℂ j₀).toAffine.Point) (f : ℕ → ℂ → ℂ),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → addOrderOf T = p →
    (∀ k : ℕ, 0 < k → k < p → AnalyticAt ℂ (f k) 0 ∧
      (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ (derivation_taylor_series_1 (f k))) →
      ∃ (F : ℂ → ℂ) (S : (t : ℂ) → (weierstrass_curve_of_j_parameter j₀ t).toAffine.Point),
        AnalyticAt ℂ F 0 ∧
        HahnSeries.ofPowerSeries ℤ ℂ (derivation_taylor_series_1 F) = weierstrass_point_value (laurent_curve ℂ j₀) p T ∧
        AnalyticAt ℂ (fun t : ℂ ↦ jInv_1 (weierstrass_curve_of_j_parameter j₀ t)) 0 ∧
        HahnSeries.ofPowerSeries ℤ ℂ (derivation_taylor_series_1 fun t : ℂ ↦ jInv_1 (weierstrass_curve_of_j_parameter j₀ t)) =
          jInv_1 (laurent_curve ℂ j₀) ∧
        (∀ᶠ t : ℂ in 𝓝[≠] 0, jInv_1 (weierstrass_curve_of_j_parameter j₀ t) ≠ (j₀ : ℂ)) ∧
        ∀ᶠ t in 𝓝 (0 : ℂ), addOrderOf (S t) = p ∧ F t = weierstrass_point_value (weierstrass_curve_of_j_parameter j₀ t) p (S t) ∧
          ∀ k : ℕ, 0 < k → k < p → (k • S t).xRep 0 = f k t

def elliptic_period_condition_1 : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ) (S : (t : ℂ) → (weierstrass_curve_of_j_parameter j₀ t).toAffine.Point) (f : ℕ → ℂ → ℂ) (a b : ℤ)
    (l : ℕ) (θ : ℂ), j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → weierstrass_parameter_condition p j₀ a b l θ →
    (∀ k : ℕ, 0 < k → k < p → AnalyticAt ℂ (f k) 0) →
    (∀ᶠ t in 𝓝 (0 : ℂ), addOrderOf (S t) = p ∧
      ∀ k : ℕ, 0 < k → k < p → (k • S t).xRep 0 = f k t) →
    (l • S 0).xRep 0 = weierstrass_coordinate_1 j₀ θ ((S 0).xRep 0) →
      ∃ (τ : ℂ → ℂ) (τ₀ : ℂ) (a b c d : ℤ), 0 < τ₀.im ∧
        (τ₀ = Complex.I ∨ τ₀ = Complex.exp (2 * Real.pi * Complex.I / 3)) ∧ ContinuousAt τ 0 ∧
        τ 0 = τ₀ ∧ a * d - b * c = p ∧ complex_analytic_factor τ₀ = j₀ ∧ mobius_transform a b c d τ₀ = τ₀ ∧
        ∀ᶠ t in 𝓝 (0 : ℂ), complex_analytic_factor (τ t) = jInv_1 (weierstrass_curve_of_j_parameter j₀ t) ∧
          complex_analytic_factor (mobius_transform a b c d (τ t)) = weierstrass_point_value (weierstrass_curve_of_j_parameter j₀ t) p (S t)

def elliptic_uniformization_condition_1 : Prop :=
  ∀ (j₀ : ℤ) (τ₀ : ℂ) (a b c d : ℤ), j₀ = 0 ∨ j₀ = 1728 → 0 < τ₀.im →
    (τ₀ = Complex.I ∨ τ₀ = Complex.exp (2 * Real.pi * Complex.I / 3)) →
    complex_analytic_factor τ₀ = j₀ → 0 < a * d - b * c → mobius_transform a b c d τ₀ = τ₀ →
      ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧
        (∀ᶠ τ in 𝓝 τ₀, complex_analytic_factor (mobius_transform a b c d τ) = j₀ + ψ (complex_analytic_factor τ - j₀)) ∧
        ∀ᶠ τ in 𝓝[≠] τ₀, complex_analytic_factor τ ≠ j₀

def elliptic_function_condition : Prop :=
  ∀ (j₀ : ℂ) (F G ψ : ℂ → ℂ) (φ : ℂ⟦X⟧), AnalyticAt ℂ F 0 → AnalyticAt ℂ G 0 →
    AnalyticAt ℂ ψ 0 → G 0 = j₀ → (∀ᶠ t in 𝓝[≠] (0 : ℂ), G t ≠ j₀) →
    (∀ᶠ t in 𝓝 (0 : ℂ), F t = j₀ + ψ (G t - j₀)) →
    (∀ μ : ℕ, ∃ g : ℂ⟦X⟧, derivation_taylor_series_1 F - C j₀ -
        Polynomial.aeval (derivation_taylor_series_1 G - C j₀) (trunc μ φ) = (derivation_taylor_series_1 G - C j₀) ^ μ * g) →
      φ = derivation_taylor_series_1 ψ

def analytic_weierstrass_condition_2 : Prop :=
  laurent_multiple_x_taylor_realization → local_curve_point_with_prescribed_multiples → elliptic_period_condition_1 → elliptic_uniformization_condition_1 →
    elliptic_function_condition → analytic_polynomial_bound_9 → analytic_polynomial_condition_9 →
      analytic_weierstrass_condition_4

def continuous_at_weierstrass_p_division_point : Prop :=
  ∀ (b₀ b₁ : ℤ) (p : ℕ) (τ₀ : ℂ) (L : ℂ → PeriodPair), 0 < τ₀.im → 0 < p →
    (∀ᶠ τ in 𝓝 τ₀, (L τ).ω₁ = τ ∧ (L τ).ω₂ = 1) →
    (b₀ * τ₀ + b₁) / p ∉ (L τ₀).lattice →
      ContinuousAt (fun τ ↦ (L τ).weierstrassP ((b₀ * τ + b₁) / p)) τ₀

def weierstrass_analytic_condition_6 : Prop :=
  serre_uniformity_question_1 → period_invariants_eq_scaled_eisenstein → normalized_product_eq_torsion_value → continuous_at_weierstrass_p_division_point →
    elliptic_period_condition_1

end Corollaries_1

