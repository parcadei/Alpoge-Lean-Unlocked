module
public import P.LargePrimeWeierstrassExclusion_M63409
public import P.WeierstrassRamificationCondition_M49703

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module
open scoped MatrixGroups Classical

def elliptic_local_bound_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    weierstrass_degree_bound_1 ≤ p → 720 * finrank ℚ F < p → ¬ mod_prime_surjectivity W p →
      arithmetic_height (jInv_1 W) ≤ 2 / (p + 1) * ht (jInv_1 W) + log p ^ 2

def weierstrass_height_hypothesis : Prop :=
  torsion_basis_product_formula → serre_uniformity_question_2 → prime_to_char_gl_two_subgroup_dichotomy → weierstrass_ramification_condition_1 → elliptic_valuation_condition_3 →
    normalized_j_radical_bound → j_height_or_prime_power_condition → number_field_curve_condition_1 → global_weierstrass_condition → elliptic_local_bound_1 →
      large_prime_weierstrass_exclusion

end Corollaries_1
