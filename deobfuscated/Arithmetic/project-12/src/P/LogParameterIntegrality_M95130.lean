module
public import P.DifferentialExactness_M42899
public import P.SharpInequalityAt_M24050

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement_1

def dedekind_ideal_condition_18 : Prop := Uniform_1 → linear_discriminant_error_of_separable

def number_field_prime_condition_31 : Prop := abc_field_inequality → differential_exactness_dedekind_prime_condition

def ideal_norm_condition_24 : Prop := ∀ (F : Type) [Field F] [NumberField F], abc_height_radical_bound F → separable_polynomial_estimate_condition F

def dedekind_arithmetic_condition_52 : Prop := linear_discriminant_error_of_separable → differential_exactness_dedekind_property

def number_field_height_condition_11 (F : Type) [Field F] [NumberField F] (δ B : ℝ) : Prop :=
  ∀ y : F, y ≠ 0 → y ≠ 1 → ht y ≤ (1 + δ) * (logarithmicRadical_1 y + B)

def rational_polynomial_condition_1 (f : ℚ[X]) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (B : ℝ), number_field_height_condition_11 F δ B → rat_polynomial_number_field_condition F f ε (B + C)

def dedekind_ideal_hypothesis_4 : Prop := ∀ f : ℚ[X], f.Separable → rational_polynomial_condition_1 f

def tuple_height_weight {F : Type} [Field F] [NumberField F] (y : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F y < 1), log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def rational_polynomial_size (f : ℚ[X]) : ℕ := {z : ℂ | aeval z f = 0 ∧ ∀ q : ℚ, (q : ℂ) ≠ z}.ncard

def dedekind_place_condition_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ B : ℝ), 0 ≤ δ → number_field_height_condition_11 F δ B → -log 2 ≤ B

def tuple_height_weight_le_height : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → tuple_height_weight y ≤ ht y

def dedekind_discriminant_condition_3 : Prop :=
  ∀ p q : ℚ[X], IsCoprime p q → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : F), aeval x q ≠ 0 →
    |ht (aeval x p / aeval x q) - ((max p.natDegree q.natDegree : ℕ) : ℝ) * ht x| ≤ c

def normalized_log_norm_sum_le_log_nat : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), n ≠ 0 →
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : (n : 𝓞 F) ∈ v.asIdeal), log (Ideal.absNorm v.asIdeal)) / finrank ℚ F
      ≤ log n

def polynomial_estimate_of_dvd : Prop :=
  ∀ f g : ℚ[X], f ≠ 0 → g ∣ f → ∀ ε : ℝ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
    -log 2 ≤ B → rat_polynomial_number_field_condition F f ε B → rat_polynomial_number_field_condition F g ε (B + C)

def prime_decomposition_condition_5 : Prop :=
  ∀ l : Finset ℚ, 2 ≤ l.card → ∃ a c : ℚ → ℕ, (∀ i ∈ l, a i = 0 ∨ c i = 0) ∧
    (∏ i ∈ l, (X - Polynomial.C i) ^ a i).natDegree = (∏ i ∈ l, (X - Polynomial.C i) ^ c i).natDegree ∧
    (∏ i ∈ l, (X - Polynomial.C i) ^ a i) ≠ ∏ i ∈ l, (X - Polynomial.C i) ^ c i ∧
    ((∏ i ∈ l, (X - Polynomial.C i) ^ a i) - ∏ i ∈ l, (X - Polynomial.C i) ^ c i).natDegree + l.card =
      (∏ i ∈ l, (X - Polynomial.C i) ^ a i).natDegree + 1

def number_field_ramification_condition_3 : Prop :=
  ∀ (c : ℚ) (l : Finset ℚ), c ≠ 0 → rational_polynomial_condition_1 (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i))

def separable_composition_quotient_by_derivative : Prop :=
  ∀ p g : ℚ[X], 1 ≤ p.natDegree → g.Separable → (∀ z : ℂ, aeval z (derivative p) = 0 → aeval (aeval z p) g = 0) →
    ∃ G : ℚ[X], g.comp p = derivative p * G ∧ G.Separable ∧ ∃ N : ℕ, g.comp p ∣ G ^ N

def polynomial_condition_of_derivative_factor : Prop :=
  ∀ p g G : ℚ[X], 1 ≤ p.natDegree → g.comp p = derivative p * G → G ≠ 0 → (∃ N : ℕ, g.comp p ∣ G ^ N) →
    rational_polynomial_condition_1 g → rational_polynomial_condition_1 G

def splits_into_linear_factors_of_size_zero : Prop :=
  ∀ f : ℚ[X], f.Separable → rational_polynomial_size f = 0 →
    ∃ (c : ℚ) (l : Finset ℚ), c ≠ 0 ∧ f = Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)

def dedekind_localization_condition_1 : Prop :=
  ∀ f : ℚ[X], f.Separable → 0 < rational_polynomial_size f → ∃ p g G : ℚ[X], 1 ≤ p.natDegree ∧ g.Separable ∧
    rational_polynomial_size g < rational_polynomial_size f ∧ g.comp p = derivative p * G ∧ G ≠ 0 ∧
    (∃ N : ℕ, g.comp p ∣ G ^ N) ∧ f ∣ G

def dedekind_extension_condition_54 : Prop :=
  tuple_height_weight_le_height → dedekind_discriminant_condition_3 → normalized_log_norm_sum_le_log_nat → dedekind_place_condition_3 → prime_decomposition_condition_5 → number_field_ramification_condition_3

def arithmetic_degree_bound_18 : Prop := tuple_height_weight_le_height → dedekind_discriminant_condition_3 → normalized_log_norm_sum_le_log_nat → polynomial_estimate_of_dvd

def ideal_norm_condition_45 : Prop :=
  tuple_height_weight_le_height → dedekind_discriminant_condition_3 → normalized_log_norm_sum_le_log_nat → dedekind_place_condition_3 → polynomial_condition_of_derivative_factor

def prime_weight_condition_5 : Prop := separable_composition_quotient_by_derivative → dedekind_localization_condition_1

def ramification_bound_condition_1 : Prop :=
  dedekind_place_condition_3 → polynomial_estimate_of_dvd → number_field_ramification_condition_3 → polynomial_condition_of_derivative_factor → splits_into_linear_factors_of_size_zero → dedekind_localization_condition_1 → dedekind_ideal_hypothesis_4

def residue_degree_condition_7 : Prop := dedekind_ideal_hypothesis_4 → dedekind_ideal_condition_18

def discriminant_bound_condition : Prop := dedekind_ideal_hypothesis_4 → number_field_prime_condition_31

def dedekind_integrality_condition_27 : Prop := dedekind_ideal_hypothesis_4 → ideal_norm_condition_24

def integer_ideal_condition (m : ℤ) : Prop := ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → (p : ℤ) ^ 2 ∣ m

def log_parameter_integrality (m : ℕ) : ℕ := m.primeFactors.sup id

def integer_polynomial_size_1 (f : ℤ[X]) : ℕ :=
  {z : ℂ | (f.map (Int.castRingHom ℂ)).rootMultiplicity z = 1}.ncard

def separable_polynomial_radical_lower_bound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ a b : ℤ, IsCoprime a b →
    differential_exactness f a b ≠ 0 →
      c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 2 - ε) ≤ (naturalRadical_1 (differential_exactness f a b).natAbs : ℝ)

def separable_polynomial_radical_lower_bound_1 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n : ℤ, n ≠ 0 →
    f.eval n ≠ 0 → c * |(n : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) ≤ (naturalRadical_1 (f.eval n).natAbs : ℝ)

def log_parameter_lower_bound_at_large_integers : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n : ℤ,
    (N : ℤ) ≤ |n| → c * log |(n : ℝ)| ≤ (log_parameter_integrality (f.eval n).natAbs : ℝ)

def finite_powerful_polynomial_values_preimage : Prop :=
  ∀ f : ℤ[X], 3 ≤ integer_polynomial_size_1 f → {n : ℤ | f.eval n ≠ 0 ∧ integer_ideal_condition (f.eval n)}.Finite

def finite_coprime_five_term_progressions : Prop :=
  {q : ℤ × ℤ | q.2 ≠ 0 ∧ IsCoprime q.1 q.2 ∧ ∀ k : ℕ, k < 5 → q.1 + k * q.2 ≠ 0 ∧ integer_ideal_condition (q.1 + k * q.2)}.Finite

def prime_ideal_factorization_condition_1 : Prop :=
  ∀ α : ℝ, IsAlgebraic ℚ α → Irrational α → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (a : ℤ) (b : ℕ), 0 < b →
    c / (b : ℝ) ^ (2 + ε) ≤ |α - a / b|

def finite_points_of_valuation_constraints (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : ι → ℚ[X]) (m : ι → ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))),
    (∀ i, (f i).Separable) → Pairwise (fun i j => IsCoprime (f i) (f j)) → (∀ i, 1 ≤ m i) →
    2 < ∑ i, ((f i).natDegree : ℝ) * (1 - 1 / (m i : ℝ)) →
    {x : F | ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → v.valuation F x ≤ 1 → ∀ i,
      v.valuation F (aeval x (f i)) = 1 ∨ v.valuation F (aeval x (f i)) ≤ WithZero.exp (-(m i : ℤ))}.Finite

def dedekind_parameter_condition (x y m n : ℕ) : Prop :=
  2 ≤ x ∧ x < y ∧ 3 ≤ n ∧ n < m ∧ ∑ i ∈ Finset.range m, x ^ i = ∑ i ∈ Finset.range n, y ^ i

def dedekind_extension_criterion : Prop := {t : ℕ × ℕ × ℕ × ℕ | dedekind_parameter_condition t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite

def number_field_height_condition_34 : Prop := differential_exactness_dedekind_property → separable_polynomial_radical_lower_bound

def arithmetic_prime_bound_2 : Prop := differential_exactness_dedekind_property → separable_polynomial_radical_lower_bound_1

def ideal_factorization_condition_37 : Prop := separable_polynomial_radical_lower_bound_1 → log_parameter_lower_bound_at_large_integers

def finite_ramification_condition : Prop := differential_exactness_dedekind_property → finite_powerful_polynomial_values_preimage

def local_degree_bound_3 : Prop := differential_exactness_dedekind_property → finite_coprime_five_term_progressions

def global_degree_bound : Prop := differential_exactness_dedekind_property → prime_ideal_factorization_condition_1

def dedekind_height_bound_1 : Prop := ∀ (F : Type) [Field F] [NumberField F], separable_polynomial_estimate_condition F → finite_points_of_valuation_constraints F

def arithmetic_extension_bound_1 : Prop := SmoothHypersurfaceEstimates → finite_powerful_polynomial_values_preimage → dedekind_extension_criterion

end Corollaries_1
