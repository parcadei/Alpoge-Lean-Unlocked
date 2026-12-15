module

public import P.WeierstrassCurveOfJParameter_M49856
public import P.IntegerPolynomialBound_M99431

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

def weierstrass_completion_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) (j₀ : ℤ) (p : ℕ)
    (T : (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K)).toAffine.Point),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → w.valuation K (6 : K) = 1 →
    (∀ k : ℕ, 0 < k → k < p → ∃ y : K⟦X⟧, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K y ∧
      ∀ n, w.valuation K (coeff n y) ≤ 1) →
    ∃ G : K⟦X⟧, weierstrass_point_value (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K)) p T =
      HahnSeries.ofPowerSeries ℤ K G ∧ ∀ n, w.valuation K (coeff n G) ≤ 1

def weierstrass_extension_condition_1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (u : K) (φ ψ : K⟦X⟧), j₀ = 0 ∨ j₀ = 1728 →
    u ≠ 0 → matrix_orbit_condition (j₀ : K) u φ → constantCoeff ψ = 0 → PowerSeries.subst φ ψ = X →
      matrix_orbit_condition (j₀ : K) u⁻¹ ψ

def torsion_degree_condition : Prop :=
  integer_polynomial_bound_1 → serre_uniformity_statement → local_curve_integrality_condition → division_polynomial_and_torsion_unit_conditions → global_curve_hypothesis →
    local_curve_hypothesis → weierstrass_completion_condition → weierstrass_extension_condition_1 → matrix_orbit_coeff_valuation_le_one

end Corollaries_1
