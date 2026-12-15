module
public import P.LocalRepresentationCondition_M94832

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 IsDedekindDomain NumberField
open scoped Classical

def weierstrass_valuation_condition_7 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ), W.Δ ≠ 0 → p.Prime → 5 ≤ p →
    (∀ (T : Corollaries_1.weierstrass_representation_space W) (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L), p • T = 0 →
      galois_action_on_points W σ T = T) → ∀ w : HeightOneSpectrum (𝓞 L), w.valuation L (6 * p : L) = 1 →
        0 ≤ finite_place_order w (jInv_1 W) → 3 ∣ finite_place_order w W.Δ

def integral_weierstrass_model_condition : Prop := torsion_basis_product_formula → serre_uniformity_statement → weierstrass_valuation_condition_7

def elliptic_coordinates_of_reduction_hypotheses : Prop :=
  weierstrass_valuation_condition_7 → local_representation_condition → elliptic_torsion_condition → elliptic_reduction_condition_5 → selected_levels_weight_existence →
    local_number_field_valuation_condition → weierstrass_reduction_hypothesis_3 → elliptic_coordinate_condition

end w_arith.Variants_1.is_surjective_mod_prime
