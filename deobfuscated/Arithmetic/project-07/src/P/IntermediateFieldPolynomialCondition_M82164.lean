module
public import P.FiniteSupportFinitePlaceOrder_M46181

@[expose] public section

noncomputable section

namespace w_arith.IntegralWeierstrassModels_2

open NumberField IsDedekindDomain Real Module AbcStatement_1 Height

open scoped Classical

def valuation_comparisons_iff_order_sign : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F), x ≠ 0 →
    (v.valuation F x ≤ 1 ↔ 0 ≤ finite_place_order v x) ∧ (v.valuation F x = 1 ↔ finite_place_order v x = 0) ∧
      (v.valuation F x < 1 ↔ 0 < finite_place_order v x)

def intermediate_field_polynomial_condition_52 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F), x ≠ 0 → y ≠ 0 →
    finite_place_order v (x * y) = finite_place_order v x + finite_place_order v y

def weierstrass_prime_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F), x ≠ 0 → y ≠ 0 →
    x ≠ y → min (finite_place_order v x) (finite_place_order v y) ≤ finite_place_order v (x - y) ∧
      (finite_place_order v x ≠ finite_place_order v y → finite_place_order v (x - y) = min (finite_place_order v x) (finite_place_order v y))

def weierstrass_growth_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F),
    IntegralAt_1 v W → v.valuation F W.c₄ ≤ 1 ∧ v.valuation F W.c₆ ≤ 1 ∧ v.valuation F W.Δ ≤ 1

def weierstrass_height_bound_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    W.j / 1728 = W.c₄ ^ 3 / (1728 * W.Δ) ∧ W.j / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ)

def weierstrass_place_condition_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    [W.IsElliptic], iterated_derivative_bound v W → v.valuation F (6 : F) = 1 → W.j ≠ 0 → W.j ≠ 1728 →
      local_height_term_1 (1 / 3) (1 / 2) 0 v (W.j / 1728) = 0

def weierstrass_place_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), (if v.valuation F (6 : F) < 1 then 1 else 0) * log_residue_norm v) ≤
      finrank ℚ F * log 6

def weierstrass_place_criterion : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    {v : HeightOneSpectrum (𝓞 F) | ¬ iterated_derivative_bound v W}.Finite

def elliptic_local_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    W.j ≠ 0 → W.j ≠ 1728 → local_weierstrass_weight (1 / 3) (1 / 2) 0 (W.j / 1728) ≤ projective_height W + log 6

def elliptic_global_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), ht y ≤ ht (y / 1728) + log 1728

def elliptic_model_condition_2 : Prop :=
  valuation_comparisons_iff_order_sign → intermediate_field_polynomial_condition_52 → weierstrass_growth_condition → weierstrass_height_bound_2 → weierstrass_place_condition_2

def elliptic_reduction_condition_4 : Prop := valuation_comparisons_iff_order_sign → ideal_norm_estimate_2 → prime_ideal_distribution_condition → weierstrass_place_bound

def elliptic_integrality_condition : Prop :=
  valuation_comparisons_iff_order_sign → finite_support_finite_place_order → weierstrass_place_criterion

def elliptic_valuation_condition_2 : Prop :=
  valuation_comparisons_iff_order_sign → finite_support_finite_place_order → weierstrass_place_condition_2 → weierstrass_place_bound → weierstrass_place_criterion → elliptic_local_condition

def elliptic_extension_condition : Prop := prime_ideal_distribution_condition → elliptic_global_condition

def elliptic_height_condition_2 : Prop :=
  elliptic_local_condition → elliptic_global_condition → prime_ideal_distribution_condition → weierstrass_arithmetic_condition_6 → weierstrass_height_condition_2

def elliptic_prime_condition : Prop :=
  elliptic_local_condition → elliptic_global_condition → prime_ideal_distribution_condition → weierstrass_arithmetic_condition_2 → weierstrass_arithmetic_condition_25

end w_arith.IntegralWeierstrassModels_2
