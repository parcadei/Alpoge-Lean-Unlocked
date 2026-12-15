module
public import P.ThreePowDegreeThresholdSum_M50497

@[expose] public section

noncomputable section

namespace w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1

open AbcStatement_1 w_arith.uniform_boundedness_of_preperiodic_points IsDedekindDomain NumberField Real Module Height

def permuted_quartic_norm_lower_bound_1 : Prop :=
  ∀ (a b x y : ℂ) (t : Fin 4 → ℂ), y ^ 2 = x ^ 3 + a * x + b → four_coordinate_relation_1 a x y t →
    ∃ σ, 1 / 2 * max ‖x‖ (max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ)) ^ (1 / 2 : ℝ) *
      max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ) ≤ ‖permuted_quartic_term t σ‖

def dedekind_prime_condition_25 : Prop := dedekind_valuation_condition_4 → permuted_quartic_norm_lower_bound_1

def quartic_log_height_radical_inequality (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → four_coordinate_relation_1 (a : F) x y t →
      (1 / 2) * log (max |(x : ℝ)| (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ))) +
        (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) +
        log (naturalRadical_1 (4 * a ^ 3 + 27 * b ^ 2).natAbs) ≤
      logHeight (permuted_quartic_term t) / finrank ℚ F + log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + C

def dedekind_ideal_condition_41 : Prop := permuted_quartic_norm_lower_bound_1 → dedekind_extension_condition_48 → dedekind_valuation_condition_4 → quartic_log_height_radical_inequality 9

def five_point_pair_height_and_place_bounds (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → four_coordinate_relation_1 (a : F) x y t →
      Function.Injective t ∧
      pair_family_height_1 (five_point_configuration t) ≤ (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
        (_ : v.valuation F (((2 * (4 * a ^ 3 + 27 * b ^ 2)).natAbs : ℕ) : F) < 1),
          log (Ideal.absNorm v.asIdeal)) ∧
      pair_family_height (five_point_configuration t) ≤
        C * finrank ℚ F * log (max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|))

def dedekind_norm_condition_21 : Prop := dedekind_valuation_condition_4 → five_point_pair_height_and_place_bounds 50400

def dedekind_arithmetic_condition_62 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ m : ℕ, m ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
      log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
        log (Ideal.absNorm v.asIdeal)) ≤ d * log (naturalRadical_1 m) + ((d ^ 3 + d ^ 2 : ℕ) : ℝ)

end w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1
