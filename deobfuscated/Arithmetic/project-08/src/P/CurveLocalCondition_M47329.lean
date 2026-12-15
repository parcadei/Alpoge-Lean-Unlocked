module
public import P.WeierstrassCurveOfJParameter_M49856

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

def curve_local_condition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (T : (weierstrass_curve_of_j_parameter j₀ t₀).toAffine.Point)
    (P₀ : (weierstrass_curve_of_j_parameter j₀ (0 : L)).toAffine.Point), p.Prime → 5 ≤ p → weierstrass_parameter_condition p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → addOrderOf T = p →
    addOrderOf P₀ = p → (l • P₀).xRep 0 = weierstrass_coordinate_1 j₀ θ (P₀.xRep 0) →
    (∀ k : ℕ, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 ∧
      w.valuation L ((k • T).xRep 0 - (k • P₀).xRep 0) < 1) →
    (∀ k : ℕ, 0 < k → k < p →
      w.valuation L (((weierstrass_curve_of_j_parameter j₀ (0 : L)).preΨ p).derivative.eval ((k • P₀).xRep 0)) = 1) →
      ∃ (u : L) (φ : L⟦X⟧), prime_j_condition p j₀ u ∧ matrix_orbit_condition (j₀ : L) u φ ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (weierstrass_point_value (weierstrass_curve_of_j_parameter j₀ t₀) p T - j₀ -
            (trunc μ φ).eval (jInv_1 (weierstrass_curve_of_j_parameter j₀ t₀) - j₀)) ≤
              w.valuation L (jInv_1 (weierstrass_curve_of_j_parameter j₀ t₀) - j₀) ^ μ

def curve_global_condition : Prop :=
  odd_torsion_iff_pre_psi_vanishes → global_curve_hypothesis → local_curve_hypothesis → matrix_orbit_coeff_valuation_le_one → curve_local_condition

end Corollaries_1
