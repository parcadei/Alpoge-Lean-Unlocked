module
public import P.PlanarRegion_M24760
public import P.BoundedIntegralPolynomialData_M73293

@[expose] public section

noncomputable section

namespace Corollaries_1.IntegralPolynomialModules

open NumberField IsDedekindDomain Module Polynomial AbcStatement_1

section Defs

variable {F : Type} [Field F] [NumberField F]

def prime_exponent_1 (v : HeightOneSpectrum (𝓞 F)) (y : F) : ℕ :=
  (-WithZero.log (v.valuation F y)).toNat

def relative_function_degree (v : HeightOneSpectrum (𝓞 F)) (y : F) : ℕ :=
  (WithZero.log (v.valuation F y)).toNat

def local_height (y : F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (relative_function_degree v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

def valuation_data_of_nat_units (y : F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (prime_exponent_1 v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

def loc_104 {M : ℕ} (v : HeightOneSpectrum (𝓞 F)) (p q : Fin M → F) : Prop :=
  (∀ i, v.valuation F (p i) ≤ 1) ∧ (∀ i, v.valuation F (q i) ≤ 1) ∧
    (∀ i j, i ≠ j → v.valuation F (p i - p j) = 1) ∧ ∀ i j, i ≠ j → v.valuation F (q i - q j) = 1

end Defs

def complex_region_1 (a b c : ℝ) : Set ℂ := {z | a * z.re + b * z.im = c}

def local_height_and_valuation_data_le_height : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F),
    local_height y ≤ ht y ∧ (y ≠ 0 → valuation_data_of_nat_units y ≤ ht y)

def dedekind_field_condition_16 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (p q : Fin M → F)
      (v : HeightOneSpectrum (𝓞 F)) (z w : F),
    1 ≤ M → loc_104 v p q → (∀ i, z ≠ p i) → (∀ i, w ≠ q i) →
      (∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) →
      (1 < v.valuation F z ∨ 1 < v.valuation F w ∨ (∃ i, v.valuation F (z - p i) < 1) ∨
        ∃ i, v.valuation F (w - q i) < 1) →
      2 ≤ ∑ i, prime_exponent_1 v (z - p i) + relative_function_degree v z + ∑ i, prime_exponent_1 v (w - q i) + relative_function_degree v w

open scoped Classical in
def number_field_ideal_condition_50 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (p q : Fin M → F), 1 ≤ M →
    Function.Injective p → Function.Injective q → ∃ C : ℝ, ∀ z w : F,
      (∀ i, z ≠ p i) → (∀ i, w ≠ q i) → (∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) →
        number_field_pair_height_1 (Finset.univ.image p) (Finset.univ.image q) z w ≤
          ((∑ i, ht (z - p i)) + ht z + (∑ i, ht (w - q i)) + ht w) / 2 + C

def dedekind_number_field_condition_holds_1 : Prop := local_height_and_valuation_data_le_height → dedekind_field_condition_16 → number_field_ideal_condition_50

def dedekind_prime_condition_39 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], exceptional_polynomial_height_bound F → ∀ (τ : F ≃ₐ[ℚ] F) (p : Fin 4 → F),
    Function.Injective p → ∃ (G : MvPolynomial (Fin 2) F) (B : ℝ), G ≠ 0 ∧ ∀ z : F,
      (∀ i, z ≠ p i) → (∀ i, ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2) →
        MvPolynomial.eval ![z, τ z] G ≠ 0 → ht z ≤ B

def dedekind_number_field_property_2 : Prop :=
  number_field_ideal_condition_50 → Corollaries_1.dedekind_height_condition_1 → Corollaries_1.ht_sub_le_add_log_two → dedekind_prime_condition_39

def number_field_integrality_condition_26 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], exceptional_polynomial_height_bound F → ∀ (τ : F ≃ₐ[ℚ] F) (p : Fin 4 → F),
    Function.Injective p → ∃ G : MvPolynomial (Fin 2) F, G ≠ 0 ∧ ∀ z : F,
      (∀ i, ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2) → MvPolynomial.eval ![z, τ z] G = 0

def dedekind_number_field_criterion : Prop := dedekind_prime_condition_39 → number_field_integrality_condition_26

def dedekind_extension_condition_17 : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NumberField F), finrank ℚ F = 2 ∧
    ∃ (τ : F ≃ₐ[ℚ] F) (j : F), j ^ 2 = -1 ∧ τ j = -j

def dedekind_extension_property_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ (τ : F ≃ₐ[ℚ] F) (j : F),
    j ^ 2 = -1 → τ j = -j → ∀ G : MvPolynomial (Fin 2) F, G ≠ 0 →
      ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ ∀ x y : ℚ,
        MvPolynomial.eval ![(x : F) + j * y, τ ((x : F) + j * y)] G = 0 →
          MvPolynomial.eval ![x, y] Q = 0

def dedekind_number_field_hypothesis : Prop :=
  dedekind_extension_condition_17 → dedekind_extension_property_1 → number_field_integrality_condition_26 → dedekind_field_hypothesis_8

def dedekind_number_field_relation : Prop := global_sieve_condition → rational_distance_locus_polynomial_vanishing

def dedekind_number_field_bound_2 : Prop := rational_distance_locus_polynomial_vanishing → uniform_sieve_condition

def finite_rational_points_of_separable_deg_ge_five : Prop :=
  ∀ f : ℚ[X], f.Separable → f.natDegree = 6 → {x : ℚ | ∃ y : ℚ, f.eval x = y ^ 2}.Finite

def dedekind_valuation_condition_14 : Prop := differential_exactness_dedekind_property → finite_rational_points_of_separable_deg_ge_five

def number_field_local_condition_9 : Prop :=
  ∀ S : Set ℂ, Corollaries_1.complex_set_condition_1 S → 0 ∈ S → 1 ∈ S →
    {z ∈ S | z.im = 0}.Infinite → {z ∈ S | z.im ≠ 0}.encard ≤ 4

def dedekind_number_field_estimate : Prop := finite_rational_points_of_separable_deg_ge_five → number_field_local_condition_9

def global_pair_condition : Prop :=
  ∀ S : Set ℂ, Corollaries_1.complex_set_condition_1 S → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    (S ∩ complex_region_1 a b c).Infinite → (S \ complex_region_1 a b c).encard ≤ 4

def dedekind_number_field_principle : Prop := number_field_local_condition_9 → global_pair_condition

def dedekind_arithmetic_condition_4 : Prop :=
  ∀ S : Set ℂ, Corollaries_1.complex_set_condition_1 S → ∀ (c : ℂ) (r : ℝ), 0 < r →
    (S ∩ Metric.sphere c r).Infinite → (S \ Metric.sphere c r).encard ≤ 4

def dedekind_number_field_assertion : Prop := global_pair_condition → dedekind_arithmetic_condition_4

def dedekind_number_field_conjecture : Prop :=
  global_pair_condition → dedekind_arithmetic_condition_4 → local_sieve_condition ∧ ideal_sieve_condition

end Corollaries_1.IntegralPolynomialModules
