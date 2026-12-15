module
public import P.WeierstrassDegreeBound_M35681

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 NumberField Real Module
open scoped Classical

def number_field_curve_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p → FiniteDimensional F K →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : weierstrass_representation_space W, p • T = 0 →
      galois_action_on_points W σ T ∈ AddSubgroup.zmultiples T) → p ≤ 12 * finrank F K * finrank ℚ F

def weierstrass_number_field_condition_17 : Prop :=
  serre_uniformity_4 → serre_uniformity_statement → torsion_basis_product_formula → elliptic_reduction_condition_5 → selected_levels_weight_existence → local_number_field_valuation_condition →
    weierstrass_reduction_hypothesis_3 → number_field_curve_condition_1

def large_prime_weierstrass_exclusion : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    weierstrass_degree_bound_1 ≤ p → 720 * finrank ℚ F < p → ¬ mod_prime_surjectivity W p →
      ht (jInv_1 W) ≤ log p ^ 21 ∨ logarithmicRadical_1 (jInv_1 W / 1728) ≤ 47 / 48 * ht (jInv_1 W) + log p ^ 4

def weierstrass_field_extension_condition : Prop :=
  torsion_basis_product_formula → serre_uniformity_question_2 → prime_to_char_gl_two_subgroup_dichotomy → analytic_derivative_condition_1 → elliptic_valuation_condition_3 → normalized_j_radical_bound →
    j_height_or_prime_power_condition → number_field_curve_condition_1 → global_weierstrass_condition →
    (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
      3 ≤ p → ¬ mod_prime_surjectivity W p → arithmetic_height (jInv_1 W) ≤ 2 / (p + 1) * ht (jInv_1 W) + 80) →
      large_prime_weierstrass_exclusion

def elliptic_number_field_condition : Prop :=
  large_prime_weierstrass_exclusion → torsion_condition_of_mod_prime_surjectivity → ∀ (c γ : ℕ) (A : ℕ → ℕ), 360 ≤ c → 1 ≤ γ →
    weierstrass_bound_at c γ → (∀ d, EtaleSolution d (1 / 100) (A d)) →
      curve_bound_condition (fun d D => weierstrass_degree_bound c γ d (A d) D) ∧
        uniform_level_bound_2 (weierstrass_degree_bound c γ 1 (A 1) 1)

end Corollaries_1
