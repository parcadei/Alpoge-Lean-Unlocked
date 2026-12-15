module
public import P.WeierstrassArithmeticCondition_M55949

@[expose] public section

noncomputable section

namespace w_arith.IntegralWeierstrassModels_2

open NumberField IsDedekindDomain Real Module AbcStatement_1 Height

def dedekind_ideal_condition_43 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F), x ≠ 0 →
    Real.posLog (FinitePlace.mk v x) = max 0 (-(finite_place_order v x : ℝ)) * log_residue_norm v

def dedekind_ideal_factorization_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(finite_place_order v x : ℝ)) * log_residue_norm v) ≤ logHeight₁ x

def dedekind_valuation_condition_7 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F),
    finite_place_order v x⁻¹ = -finite_place_order v x

def ideal_norm_estimate_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (finite_place_order v x : ℝ) * log_residue_norm v) ≤ logHeight₁ x

def prime_ideal_distribution_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n →
    logHeight₁ (n : F) = finrank ℚ F * log n

def dedekind_extension_condition_46 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    logHeight₁ (x - 1) ≤ logHeight₁ x + finrank ℚ F * log 2

def finite_support_finite_place_order : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
    {v : HeightOneSpectrum (𝓞 F) | finite_place_order v x ≠ 0}.Finite

def dedekind_norm_condition_30 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c →
    ∀ x : F, x ≠ 0 → x ≠ 1 →
      logarithmicRadical_1 x ≤ local_weierstrass_weight a b c x +
        (a * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (finite_place_order v x : ℝ) * log_residue_norm v) +
          b * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (finite_place_order v (x - 1) : ℝ) * log_residue_norm v) +
          c * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(finite_place_order v x : ℝ)) * log_residue_norm v)) / finrank ℚ F

def dedekind_local_condition_28 : Prop :=
  dedekind_ideal_factorization_condition → ideal_norm_estimate_2 → dedekind_extension_condition_46 → dedekind_norm_condition_30 → abc_field_inequality → weierstrass_arithmetic_condition_6

def global_number_field_condition_1 : Prop :=
  dedekind_ideal_factorization_condition → ideal_norm_estimate_2 → dedekind_extension_condition_46 → dedekind_norm_condition_30 → Uniform_1 → weierstrass_arithmetic_condition_2

end w_arith.IntegralWeierstrassModels_2
