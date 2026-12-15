module
public import P.NumberFieldParameterCondition_M94151

@[expose] public section

noncomputable section

namespace w_arith.number_field_dedekind_domain_condition.number_field_valuation_comparison_condition_1

open AbcStatement_1 Corollaries_1 IsDedekindDomain NumberField Real Module

def injective_of_four_coordinate_relation : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a b x y : K) (t : Fin 4 → K), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → Corollaries_1.four_coordinate_relation_1 a x y t → Function.Injective t

def field_ramification_condition_1 : Prop := Corollaries_1.dedekind_valuation_condition_4 → injective_of_four_coordinate_relation

def finite_place_height_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : Fin 4 → F), Function.Injective t →
    ∀ (v : HeightOneSpectrum (𝓞 F)) (j k : Fin 4), j ≠ k →
      ∀ q ∈ [(t 0 - t 1) * (t 2 - t 3), (t 0 - t 2) * (t 3 - t 1), (t 0 - t 3) * (t 1 - t 2)],
        (∑ i, min (Corollaries_1.finite_place_order v (t (i + 1) - t (i + 2))) (Corollaries_1.finite_place_order v (t (i + 3) - t (i + 2))) ≤
          Corollaries_1.finite_place_order v q + 2 * Corollaries_1.finite_place_order v (t j - t k)) ∧
        ∑ i, min (Corollaries_1.finite_place_order v (t (i + 1) - t (i + 2))) (Corollaries_1.finite_place_order v (t (i + 3) - t (i + 2))) ≤
          2 * Corollaries_1.finite_place_order v q

def number_field_prime_estimate_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : F) (t : Fin 4 → F), y ^ 2 = x ^ 3 + a * x + b →
    Corollaries_1.four_coordinate_relation_1 a x y t → Function.Injective t → ∀ v : HeightOneSpectrum (𝓞 F),
      (a ≠ 0 → ∃ q ∈ [(t 0 - t 1) * (t 2 - t 3), (t 0 - t 2) * (t 3 - t 1)],
        2 * Corollaries_1.finite_place_order v q ≤ Corollaries_1.finite_place_order v (48 * a)) ∧
      (b ≠ 0 → ∃ q ∈ [(t 0 - t 1) * (t 2 - t 3), (t 0 - t 2) * (t 3 - t 1)],
        3 * Corollaries_1.finite_place_order v q ≤ Corollaries_1.finite_place_order v (1728 * b)) ∧
      (x ≠ 0 → ∃ j k : Fin 4, j ≠ k ∧ 2 * Corollaries_1.finite_place_order v (t j - t k) ≤ Corollaries_1.finite_place_order v (48 * x))

def field_residue_condition : Prop := Corollaries_1.dedekind_valuation_condition_4 → number_field_prime_estimate_5

def number_field_prime_condition_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)), ∃ p : ℕ, p.Prime ∧
    0 < Corollaries_1.finite_place_order v (p : F) ∧
      ∀ z : ℤ, z ≠ 0 → Corollaries_1.finite_place_order v (z : F) = padicValInt p z * Corollaries_1.finite_place_order v (p : F)

def field_norm_condition_1 : Prop :=
  injective_of_four_coordinate_relation → finite_place_height_condition_1 → number_field_prime_estimate_5 → number_field_prime_condition_6 → Corollaries_1.number_field_height_estimate_4

end w_arith.number_field_dedekind_domain_condition.number_field_valuation_comparison_condition_1
