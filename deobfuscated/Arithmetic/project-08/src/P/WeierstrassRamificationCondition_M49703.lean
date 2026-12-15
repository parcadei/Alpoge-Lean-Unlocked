module
public import P.MatrixOrbitCondition_M22951

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix PowerSeries WeierstrassCurve
open scoped MatrixGroups ModularForm Classical

def weierstrass_ramification_condition_1 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (W : WeierstrassCurve F) (p : ℕ) (T : (W.baseChange L).toAffine.Point)
    (S : Finset (HeightOneSpectrum (𝓞 L))) (ξ : L), W.Δ ≠ 0 → p.Prime → weierstrass_degree_bound_1 ≤ p →
    IsPrimitiveRoot ξ 12 → addOrderOf T = p → (∀ w ∈ S, local_torsion_condition_1 W p T w) →
      ht (jInv_1 W) ≤ log p ^ 3 ∨
        (∑ w ∈ S, (finite_place_order w (algebraMap F L (jInv_1 W * (jInv_1 W - 1728))) : ℝ) *
          log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ ht (jInv_1 W) / 5000 + log p ^ 3

def weierstrass_valuation_condition_12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    curve_level_bound ≤ p → 120 * finrank ℚ F + 1 < p → ¬ mod_prime_surjectivity W p →
      arithmetic_height (jInv_1 W) ≤ 2 / (p + 1) * ht (jInv_1 W) + log p ^ 2

def elliptic_uniformity_condition_1 : Prop :=
  torsion_basis_product_formula → serre_uniformity_question_2 → prime_to_char_gl_two_subgroup_dichotomy → weierstrass_ramification_condition_1 → elliptic_valuation_condition_3 →
    normalized_j_radical_bound → j_height_or_prime_power_condition → modular_height_condition → global_weierstrass_condition → weierstrass_valuation_condition_12 →
      j_height_or_radical_bound_of_not_surjective

end Corollaries_1
