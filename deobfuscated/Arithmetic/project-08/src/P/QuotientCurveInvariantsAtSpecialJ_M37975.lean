module
public import P.LaurentCurve_M05031

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 PowerSeries WeierstrassCurve
open scoped Classical

def quotient_curve_invariants_at_special_j : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T₀ : (weierstrass_curve_of_j_parameter j₀ (0 : K)).toAffine.Point), p.Prime → 5 ≤ p → weierstrass_parameter_condition p j₀ a b l θ →
    addOrderOf T₀ = p → (l • T₀).xRep 0 = weierstrass_coordinate_1 j₀ θ (T₀.xRep 0) →
      ∃ θ' : K, (j₀ = 1728 ∧ θ' ^ 2 + 1 = 0 ∧
          (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter j₀ (0 : K)) p T₀).c₄ = (a + b * θ') ^ 4 * 1296 ∧
          (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter j₀ (0 : K)) p T₀).c₆ = 0) ∨
        (j₀ = 0 ∧ θ' ^ 2 + θ' + 1 = 0 ∧ (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter j₀ (0 : K)) p T₀).c₄ = 0 ∧
          (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter j₀ (0 : K)) p T₀).c₆ = (a + b * θ') ^ 6 * 46656)

def elliptic_prime_bound_1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (laurent_curve K j₀).toAffine.Point) (x₁ h_arg_11591 : K⟦X⟧), p.Prime → 5 ≤ p →
    weierstrass_parameter_condition p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K h_arg_11591 →
    constantCoeff h_arg_11591 = weierstrass_coordinate_1 j₀ θ (constantCoeff x₁) →
    (∀ k : ℕ, 0 < k → k < p → ∃ x : K⟦X⟧, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x) →
      ∃ C A : K⟦X⟧, (quotient_weierstrass_curve (laurent_curve K j₀) p T).c₄ =
          HahnSeries.ofPowerSeries ℤ K C ∧
        (quotient_weierstrass_curve (laurent_curve K j₀) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A ∧
        (j₀ = 1728 → (p : K) * 1296 ^ 2 * coeff 1 A = constantCoeff C ^ 2 * 46656) ∧
        (j₀ = 0 → (p : K) * 46656 * coeff 1 C = constantCoeff A * 1296)

def prime_torsion_condition_1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (laurent_curve K j₀).toAffine.Point) (x₁ h_arg_11591 : K⟦X⟧), p.Prime → 5 ≤ p →
    weierstrass_parameter_condition p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K h_arg_11591 →
    constantCoeff h_arg_11591 = weierstrass_coordinate_1 j₀ θ (constantCoeff x₁) →
      ∃ (C A : K⟦X⟧) (θ' : K), (quotient_weierstrass_curve (laurent_curve K j₀) p T).c₄ =
          HahnSeries.ofPowerSeries ℤ K C ∧
        (quotient_weierstrass_curve (laurent_curve K j₀) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A ∧
        ((j₀ = 1728 ∧ θ' ^ 2 + 1 = 0 ∧ constantCoeff C = (a + b * θ') ^ 4 * 1296 ∧
            constantCoeff A = 0 ∧ (p : K) * 1296 ^ 2 * coeff 1 A = constantCoeff C ^ 2 * 46656) ∨
          (j₀ = 0 ∧ θ' ^ 2 + θ' + 1 = 0 ∧ constantCoeff C = 0 ∧
            constantCoeff A = (a + b * θ') ^ 6 * 46656 ∧
            (p : K) * 46656 * coeff 1 C = constantCoeff A * 1296))

def prime_curve_parameter_condition : Prop :=
  laurent_multiple_x_power_series_lift → quotient_curve_invariants_at_special_j → elliptic_prime_bound_1 → prime_torsion_condition_1

def prime_curve_series_condition : Prop :=
  torsion_product_discriminant_identity → prime_torsion_condition_1 → elliptic_polynomial_bound

def weierstrass_prime_condition_10 : Prop := serre_uniformity_question_1 → quotient_curve_invariants_at_special_j

end Corollaries_1
