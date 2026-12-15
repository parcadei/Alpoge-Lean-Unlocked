module
public import P.NumberFieldDedekindDomainCondition_M27679

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

def number_field_parameter_condition_2 : Prop :=
  ∀ ε C : ℝ, 0 < ε → (∀ n ≤ 24, SharpInequalityAt_1 n ε C) → ∀ (a b X Y : ℤ) (d : ℕ),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → szpiro_pair_condition a b → 0 < d → IsCoprime X d →
    Y ^ 2 = X ^ 3 + a * d ^ 4 * X + b * d ^ 6 →
      log (max |(X : ℝ)| ((d : ℝ) ^ 2)) + (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) ≤
        4 * (1 + ε) * (log (integer_pair_size a (4 * a ^ 3 + 27 * b ^ 2)) + log (naturalRadical_1 d) + 100) + 4 * C

def number_field_model_condition_1 : Prop :=
  ∀ ε C : ℝ, 0 < ε → (∀ n ≤ 24, SharpInequalityAt_1 n ε C) → ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → log (max |(x : ℝ)| 1) ≤
      (23 / 6 + 4 * ε) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) + 420 * (1 + ε) + 4 * C

def quadruple_coordinate {K : Type} [Field K] (t : Fin 4 → K) (i : Fin 4) : K :=
  (t (i + 1) - t (i + 2)) / (t (i + 3) - t (i + 2))

def number_field_coordinate_condition_4 : Prop :=
  ∀ (a b x y : ℂ) (t : Fin 4 → ℂ), y ^ 2 = x ^ 3 + a * x + b → four_coordinate_relation_1 a x y t →
    max ‖x‖ (max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ)) * max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ) ≤
      128 * ∏ i, max ‖t (i + 1) - t (i + 2)‖ ‖t (i + 3) - t (i + 2)‖

def number_field_height_estimate_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b X Y : ℤ) (d : ℕ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → szpiro_pair_condition a b → 0 < d → IsCoprime X d →
    Y ^ 2 = X ^ 3 + a * d ^ 4 * X + b * d ^ 6 → four_coordinate_relation_1 ((a * d ^ 4 : ℤ) : F) X Y t →
    ∀ v : HeightOneSpectrum (𝓞 F),
      ∑ i, min (finite_place_order v (t (i + 1) - t (i + 2))) (finite_place_order v (t (i + 3) - t (i + 2))) ≤
        2 * finite_place_order v (d : F) + 4 * finite_place_order v ((naturalRadical_1 (Int.gcd a b) : ℕ) : F) + 12 * finite_place_order v (6 : F)

def dedekind_norm_condition_29 : Prop :=
  dedekind_valuation_condition_4 → elliptic_point_field_discriminant_control → number_field_coordinate_condition_4 → number_field_height_estimate_4 →
    (∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ 24 → ∀ m : ℕ, m ≠ 0 →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
        log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
          log (Ideal.absNorm v.asIdeal)) ≤ finrank ℚ F * (log (naturalRadical_1 m) + 80)) → number_field_parameter_condition_2

def dedekind_residue_condition_8 : Prop := number_field_parameter_condition_2 → number_field_model_condition_1

def number_field_height_condition_8 : Prop :=
  ∀ ε C : ℝ, 0 < ε → (∀ n ≤ 24, SharpInequalityAt_1 n ε C) → ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b →
      log (max |(x : ℝ)| 1) + (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) ≤
        3 * (1 + ε) * (log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + 150) + 4 * C

def number_field_reduction_condition_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ 24 → ∀ m : ℕ, m ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
      log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
        log (Ideal.absNorm v.asIdeal)) ≤ finrank ℚ F * (log (naturalRadical_1 m) + 80)

open scoped Classical in
def number_field_height_condition_39 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), y ^ 2 = x ^ 3 + a * x + b → four_coordinate_relation_1 (a : F) x y t →
    IntermediateField.adjoin ℚ (Set.range t) = ⊤ → p.Prime → 5 ≤ p → v.valuation F (p : F) < 1 →
    (p : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2 → ¬ (p : ℤ) ^ 2 ∣ 4 * a ^ 3 + 27 * b ^ 2 → finite_place_order v (p : F) = 2 ∧
      (Finset.univ.filter fun i : Fin 4 => v.valuation F (quadruple_coordinate t i) ≠ 1 ∨
        v.valuation F (quadruple_coordinate t i - 1) ≠ 1).card = 2 ∧
      ∀ i, min (finite_place_order v (t (i + 1) - t (i + 2))) (finite_place_order v (t (i + 3) - t (i + 2))) = 0

def dedekind_ramification_condition_2 : Prop :=
  dedekind_valuation_condition_4 → elliptic_point_field_discriminant_control → number_field_coordinate_condition_4 → number_field_reduction_condition_2 → number_field_height_condition_39 →
    number_field_height_condition_8

end Corollaries_1
