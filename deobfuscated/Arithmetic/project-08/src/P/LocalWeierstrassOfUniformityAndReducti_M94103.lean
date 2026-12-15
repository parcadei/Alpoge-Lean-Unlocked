module
public import P.LargePrimeWeierstrassExclusion_M63409

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module
open scoped Classical

def local_weierstrass_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    FiniteDimensional F K →
    (∃ v : HeightOneSpectrum (𝓞 F), v.valuation F (p : F) < 1 ∧ 1 < v.valuation F (jInv_1 W)) →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : weierstrass_representation_space W, p • T = 0 →
      galois_action_on_points W σ T ∈ AddSubgroup.zmultiples T) → p ≤ 12 * finrank F K * finrank ℚ F

def local_weierstrass_of_uniformity_and_reduction : Prop :=
  serre_uniformity_4 → serre_uniformity_statement → torsion_basis_product_formula → elliptic_reduction_condition_5 → selected_levels_weight_existence → local_number_field_valuation_condition →
    weierstrass_reduction_hypothesis_3 → local_weierstrass_condition_1

def weierstrass_place_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    FiniteDimensional F K →
    (∀ v : HeightOneSpectrum (𝓞 F), v.valuation F (p : F) < 1 → v.valuation F (jInv_1 W) ≤ 1) →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : weierstrass_representation_space W, p • T = 0 →
      galois_action_on_points W σ T ∈ AddSubgroup.zmultiples T) → p ≤ 12 * finrank F K * finrank ℚ F

def dedekind_weierstrass_hypothesis_3 : Prop := local_weierstrass_condition_1 → weierstrass_place_condition → number_field_curve_condition_1

end Corollaries_1
