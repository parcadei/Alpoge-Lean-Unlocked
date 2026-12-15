module
public import P.WeierstrassCurveOfJParameter_M49856
public import P.QuotientWeierstrassCurve_M83332

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 PowerSeries WeierstrassCurve
open scoped Classical

noncomputable abbrev laurent_curve (K : Type) [Field K] (j₀ : ℤ) :
    WeierstrassCurve (LaurentSeries K) :=
  weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K)

def laurent_point_series_condition {K : Type} [Field K] (p : ℕ) (j₀ : ℤ)
    (T : (laurent_curve K j₀).toAffine.Point) (φ : K⟦X⟧) : Prop :=
  constantCoeff φ = 0 ∧ ∀ μ : ℕ, ∃ g : K⟦X⟧,
    weierstrass_point_value (laurent_curve K j₀) p T - j₀ -
        Polynomial.aeval (jInv_1 (laurent_curve K j₀) - j₀) (trunc μ φ) =
      (jInv_1 (laurent_curve K j₀) - j₀) ^ μ * HahnSeries.ofPowerSeries ℤ K g

def torsion_product_discriminant_identity : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (W : WeierstrassCurve K) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p →
      (quotient_weierstrass_curve W p T).Δ * (∏ k ∈ Finset.Ico 1 p, twoCubic_1 W ((k • T).xRep 0)) ^ 2 =
        W.Δ ^ p

def laurent_multiple_x_power_series_lift : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (T : (laurent_curve K j₀).toAffine.Point) (x₁ : K⟦X⟧), p.Prime → 5 ≤ p →
    addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
      ∃ T₀ : (weierstrass_curve_of_j_parameter j₀ (0 : K)).toAffine.Point, addOrderOf T₀ = p ∧
        ∀ k : ℕ, 0 < k → k < p → ∃ x : K⟦X⟧,
          (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x ∧ constantCoeff x = (k • T₀).xRep 0

def weierstrass_polynomial_condition_18 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T₀ : (weierstrass_curve_of_j_parameter j₀ (0 : K)).toAffine.Point), p.Prime → 5 ≤ p → weierstrass_parameter_condition p j₀ a b l θ →
    addOrderOf T₀ = p → (l • T₀).xRep 0 = weierstrass_coordinate_1 j₀ θ (T₀.xRep 0) →
      weierstrass_point_value (weierstrass_curve_of_j_parameter j₀ (0 : K)) p T₀ = j₀

def weierstrass_polynomial_hypothesis_3 : Prop := torsion_product_discriminant_identity → weierstrass_polynomial_condition_18

def weierstrass_polynomial_bound_3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (laurent_curve K j₀).toAffine.Point) (x₁ h_arg_11591 : K⟦X⟧), p.Prime → 5 ≤ p →
    weierstrass_parameter_condition p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K h_arg_11591 →
    constantCoeff h_arg_11591 = weierstrass_coordinate_1 j₀ θ (constantCoeff x₁) →
    (∀ k : ℕ, 0 < k → k < p → ∃ x : K⟦X⟧, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x) →
      ∃ J : K⟦X⟧, weierstrass_point_value (laurent_curve K j₀) p T = HahnSeries.ofPowerSeries ℤ K J ∧
        rescale (if j₀ = 1728 then -1 else θ) J = J

def weierstrass_coefficient_condition_2 : Prop :=
  elliptic_local_height_condition → odd_torsion_iff_pre_psi_vanishes → weierstrass_polynomial_bound_3

def elliptic_polynomial_condition : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (laurent_curve K j₀).toAffine.Point) (x₁ h_arg_11591 : K⟦X⟧), p.Prime → 5 ≤ p →
    weierstrass_parameter_condition p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K h_arg_11591 →
    constantCoeff h_arg_11591 = weierstrass_coordinate_1 j₀ θ (constantCoeff x₁) →
      ∃ φ : K⟦X⟧, laurent_point_series_condition p j₀ T φ

def weierstrass_degree_condition : Prop :=
  laurent_multiple_x_power_series_lift → weierstrass_polynomial_bound_3 → weierstrass_polynomial_condition_18 → elliptic_polynomial_condition

def elliptic_polynomial_bound : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (laurent_curve K j₀).toAffine.Point) (x₁ h_arg_11591 : K⟦X⟧) (φ : K⟦X⟧), p.Prime → 5 ≤ p →
    weierstrass_parameter_condition p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K h_arg_11591 →
    constantCoeff h_arg_11591 = weierstrass_coordinate_1 j₀ θ (constantCoeff x₁) → laurent_point_series_condition p j₀ T φ →
      prime_j_condition p j₀ (coeff 1 φ)

def matrix_orbit_of_laurent_point_series : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (laurent_curve K j₀).toAffine.Point) (x₁ h_arg_11591 : K⟦X⟧) (φ : K⟦X⟧), p.Prime → 5 ≤ p →
    weierstrass_parameter_condition p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K h_arg_11591 →
    constantCoeff h_arg_11591 = weierstrass_coordinate_1 j₀ θ (constantCoeff x₁) → laurent_point_series_condition p j₀ T φ →
      matrix_orbit_condition (j₀ : K) (coeff 1 φ) φ

def weierstrass_specialization_condition_1 : Prop :=
  elliptic_polynomial_condition → elliptic_polynomial_bound → matrix_orbit_of_laurent_point_series → local_curve_hypothesis

def weierstrass_polynomial_relation_1 : Prop := elliptic_discriminant_condition → torsion_product_discriminant_identity

end Corollaries_1
