module
public import P.FinitePlaceOrder_M28752

@[expose] public section

noncomputable section

namespace w_arith.number_field_dedekind_domain_condition

open AbcStatement_1 w_arith.uniform_boundedness_of_preperiodic_points IsDedekindDomain NumberField Real Module Height

def dedekind_valuation_condition_4 : Prop :=
  ∀ (K : Type) [CommRing K] (a b x y : K) (t : Fin 4 → K), y ^ 2 = x ^ 3 + a * x + b →
    four_coordinate_relation_1 a x y t → ∀ u v : K, u = (t 0 - t 1) * (t 2 - t 3) → v = (t 0 - t 2) * (t 3 - t 1) →
      u + v = -((t 0 - t 3) * (t 1 - t 2)) ∧ u ^ 2 + u * v + v ^ 2 = -48 * a ∧
      ((u - v) * (2 * u + v) * (u + 2 * v)) ^ 2 = (1728 * b) ^ 2 ∧
      (u * v * (u + v)) ^ 2 = -4096 * (4 * a ^ 3 + 27 * b ^ 2)

def permuted_quartic_norm_lower_bound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (a b x y : ℂ) (t : Fin 4 → ℂ), y ^ 2 = x ^ 3 + a * x + b → four_coordinate_relation_1 a x y t →
    ∃ σ, c * max ‖x‖ (max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ)) ^ (1 / 2 : ℝ) *
      max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ) ≤ ‖permuted_quartic_term t σ‖

def dedekind_prime_condition_36 : Prop := dedekind_valuation_condition_4 → permuted_quartic_norm_lower_bound

def dedekind_extension_condition_48 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → four_coordinate_relation_1 (a : F) x y t → ∀ v : HeightOneSpectrum (𝓞 F), ∃ σ,
      finite_place_order v (permuted_quartic_term t σ) + finite_place_order v ((naturalRadical_1 (4 * a ^ 3 + 27 * b ^ 2).natAbs : ℕ) : F) ≤
        finite_place_order v ((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : F) + 4 * finite_place_order v (6 : F)

def number_field_ideal_condition_68 : Prop := dedekind_valuation_condition_4 → dedekind_extension_condition_48

def radical_bound_by_quartic_height : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → four_coordinate_relation_1 (a : F) x y t →
      (1 / 2) * log (max |(x : ℝ)| (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ))) +
        (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) +
        log (naturalRadical_1 (4 * a ^ 3 + 27 * b ^ 2).natAbs) ≤
      logHeight (permuted_quartic_term t) / finrank ℚ F + log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + C

def dedekind_place_condition_19 : Prop := permuted_quartic_norm_lower_bound → dedekind_extension_condition_48 → dedekind_valuation_condition_4 → radical_bound_by_quartic_height

end w_arith.number_field_dedekind_domain_condition
