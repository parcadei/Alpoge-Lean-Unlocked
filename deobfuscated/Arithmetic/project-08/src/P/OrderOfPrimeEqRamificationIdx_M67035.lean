module
public import P.InjectiveOfFourCoordinateRelation_M72584

@[expose] public section

noncomputable section

namespace w_arith.number_field_dedekind_domain_condition.number_field_valuation_comparison_condition_1

open AbcStatement_1 Corollaries_1 IsDedekindDomain NumberField Real Module

def number_field_arithmetic_condition_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), y ^ 2 = x ^ 3 + a * x + b → Corollaries_1.four_coordinate_relation_1 (a : F) x y t →
    p.Prime → 5 ≤ p → v.valuation F (p : F) < 1 →
      (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → 0 < Corollaries_1.finite_place_order v (t i - t j) →
        0 < Corollaries_1.finite_place_order v (t j - t k) → (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) ∧
      (∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        0 < Corollaries_1.finite_place_order v (t i - t j) → 0 < Corollaries_1.finite_place_order v (t k - t l) →
          (p : ℤ) ∣ y ∧ (p : ℤ) ∣ a + 3 * x ^ 2)

def field_place_condition_1 : Prop := Corollaries_1.dedekind_valuation_condition_4 → number_field_arithmetic_condition_6

def decomposition_field_condition : Prop :=
  ∀ (a b x y : ℤ) (p : ℕ), p.Prime → y ^ 2 = x ^ 3 + a * x + b →
    ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) ∨ ((p : ℤ) ∣ y ∧ (p : ℤ) ∣ a + 3 * x ^ 2) →
      (p : ℤ) ^ 2 ∣ 4 * a ^ 3 + 27 * b ^ 2

def number_field_valuation_condition_107 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), y ^ 2 = x ^ 3 + a * x + b → Corollaries_1.four_coordinate_relation_1 (a : F) x y t →
    p.Prime → 5 ≤ p → v.valuation F (p : F) < 1 → (p : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2 →
    ¬ (p : ℤ) ^ 2 ∣ 4 * a ^ 3 + 27 * b ^ 2 →
      ∃ j k : Fin 4, j ≠ k ∧ 2 * Corollaries_1.finite_place_order v (t j - t k) = Corollaries_1.finite_place_order v (p : F) ∧
        ∀ j' k' : Fin 4, j' ≠ k' → ¬ (j' = j ∧ k' = k) → ¬ (j' = k ∧ k' = j) →
          Corollaries_1.finite_place_order v (t j' - t k') = 0

def field_valuation_condition_5 : Prop :=
  Corollaries_1.dedekind_valuation_condition_4 → injective_of_four_coordinate_relation → number_field_arithmetic_condition_6 → decomposition_field_condition → number_field_prime_condition_6 →
    number_field_valuation_condition_107

def order_of_prime_eq_ramification_idx : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (p : ℕ), p.Prime →
    v.valuation F (p : F) < 1 →
      Corollaries_1.finite_place_order v (p : F) =
        v.asIdeal.ramificationIdx ℤ

def inertia_field_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (v : HeightOneSpectrum (𝓞 F)) (p : ℕ),
    p.Prime → v.valuation F (p : F) < 1 →
      v.asIdeal.ramificationIdx ℤ ≤
        Nat.card {σ : F ≃ₐ[ℚ] F // ∀ z : 𝓞 F, v.valuation F (σ (z : F) - z) < 1}

def number_field_integrality_condition_44 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)) (j k : Fin 4), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → Corollaries_1.four_coordinate_relation_1 (a : F) x y t →
    IntermediateField.adjoin ℚ (Set.range t) = ⊤ → p.Prime → v.valuation F (p : F) < 1 → j ≠ k →
    (∀ j' k' : Fin 4, j' ≠ k' → ¬ (j' = j ∧ k' = k) → ¬ (j' = k ∧ k' = j) →
      Corollaries_1.finite_place_order v (t j' - t k') = 0) →
      Corollaries_1.finite_place_order v (p : F) ≤ 2

def field_divisor_condition : Prop :=
  Corollaries_1.dedekind_valuation_condition_4 → order_of_prime_eq_ramification_idx → inertia_field_condition → number_field_integrality_condition_44

def field_integral_condition : Prop :=
  Corollaries_1.dedekind_valuation_condition_4 → injective_of_four_coordinate_relation → number_field_valuation_condition_107 → number_field_integrality_condition_44 → Corollaries_1.number_field_height_condition_39

end w_arith.number_field_dedekind_domain_condition.number_field_valuation_comparison_condition_1
