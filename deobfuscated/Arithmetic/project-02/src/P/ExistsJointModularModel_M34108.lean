import P.WeightedNormMulLe_M80082
import P.ExistsCountableCompatibleExtension_M08416
import P.SlopeTwoWith_M51186

open scoped BigOperators
noncomputable section
namespace w_arith.Flat.LieFactorIsomorphism
open MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module IsDedekindDomain

section Defs
variable {F : Type} [Field F] [NumberField F]
def finite_place_norm_1 (v : HeightOneSpectrum (𝓞 F)) : ℕ := multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))
structure TrivialPolynomialReduction (x : F) (θ : ℝ) (a b : 𝓞 F) : Prop where
  eq : x * ((a + b : 𝓞 F) : F) = a ∧ a * b * (a + b) ≠ 0
  mem : a ∈ distinguished_ideal_1 F ∧ b ∈ distinguished_ideal_1 F
  le : lie_hom_of_commutator a ≤ θ ∧ lie_hom_of_commutator b ≤ θ ∧ lie_hom_of_commutator (a + b) ≤ θ ∧ number_field_bound_1 2 F ≤ θ
  ge : ∀ v : InfinitePlace F, Real.exp (θ - 3) ≤ max (v a) (v b)
def combined_theta_values {r : ℕ} (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) : SevenIndexConstraint r → 𝓞 F := Sum.elim ![a, b] fun x => t x.2
structure AdmissibleIntegralTuple {r : ℕ} (f : AdmissiblePolynomialFamily r) (θ : ℝ) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) : Prop where
  flat : t 3 = 1 ∧ ∀ i, ring_element_condition_1 2 (t i) ∧ lie_hom_of_commutator (t i) ≤ f.weighted_norm_mul_le i * θ
  rel : aeval (combined_theta_values a b t) f.rational_shadow_estimate = 0
  form : ∀ s, aeval (combined_theta_values a b t) (f.gram_form_eq_quadratic_of_sum s) ≠ 0 ∧ lie_hom_of_commutator (aeval (combined_theta_values a b t) (f.gram_form_eq_quadratic_of_sum s)) ≤ f.coordinate_growth_bound s * θ
def local_height_term_2 {r : ℕ} (f : AdmissiblePolynomialFamily r) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (s : Fin 6) : ℝ :=
  valuation_pow_degree_le_of_total_degree_le v (aeval (combined_theta_values a b t) (f.gram_form_eq_quadratic_of_sum s))
def archimedean_form_value {r : ℕ} (f : AdmissiblePolynomialFamily r) (θ : ℝ) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) (v : InfinitePlace F) (s : Fin 6) : ℝ :=
  f.coordinate_growth_bound s * θ - Real.log (v ((aeval (combined_theta_values a b t) (f.gram_form_eq_quadratic_of_sum s) : 𝓞 F) : F))
end Defs
def AuxiliarySizeBounds {r : ℕ} (f : AdmissiblePolynomialFamily r) (m δ y : ℕ) : Prop := f.isLeft ∧ δ + 1 ≤ f.e * y ∧ y ≤ max m (δ + 1) ∧
  if f.shift then m = 0 ∧ f.e = δ + 1 ∧ f.k = 1 ∧ y = 1 else f.k * y ≤ m
def local_log_height {r : ℕ} (f : AdmissiblePolynomialFamily r) (m δ y : ℕ) : ℕ := if f.shift then δ else max (f.e * y) (δ + 1 + m - f.k * y)

def polynomial_identity_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  ∃ a b, TrivialPolynomialReduction x (AbcStatement_1.ht x + number_field_bound_1 2 F) a b
def archimedean_bound_4 : Prop := ∀ (r m δ : ℕ) (j : Fin 3), 2 ≤ r → ∃ (f : AdmissiblePolynomialFamily r) (y : ℕ), f.valuation_comparison_of_linear_forms = j ∧ AuxiliarySizeBounds f m δ y ∧
  r * local_log_height f m δ y ≤ r * min m 1 + (r + 2) * δ + m
def witt_variable_renaming_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
  (c : HeightOneSpectrum (𝓞 F) → 𝓞 F) (e : HeightOneSpectrum (𝓞 F) → ℕ) (I : Ideal (𝓞 F)) (η : F) (ν : ℝ), I ≠ ⊥ →
  ∑ v ∈ S, e v * paired_integrals_eq_diagonal v + Real.log (Ideal.absNorm I) + ∑ v : InfinitePlace F, v.mult * Real.posLog (v η) ≤ finrank ℚ F * ν →
  ∃ z : 𝓞 F, z ≠ 0 ∧ (∀ v ∈ S, z - c v ∈ v.asIdeal ^ e v) ∧ (∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ I → z ∈ v.asIdeal ^ j) ∧
    ∀ v : InfinitePlace F, v z * max 1 (v η) ≤ 3 * degree_exponential_bound F * Real.exp ν
def dedekind_number_field_extension_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (f : AdmissiblePolynomialFamily r)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (m y : HeightOneSpectrum (𝓞 F) → ℕ), TrivialPolynomialReduction x θ a b → f.isLeft →
  (∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ valuation_pow_degree_le_of_total_degree_le v (![a, b, a + b] f.valuation_comparison_of_linear_forms) = valuation_pow_degree_le_of_total_degree_le v (![b, a, a] f.valuation_comparison_of_linear_forms) + m v ∧
    AuxiliarySizeBounds f (m v) (finite_place_norm_1 v) (y v)) → ∃ t, AdmissibleIntegralTuple f θ a b t ∧ ∀ v ∈ S,
    f.WeightedOrderConstraints (local_height_term_2 f a b t v) (local_height_term_2 f a b t v 0 + local_height_term_2 f a b t v 1 - local_log_height f (m v) (finite_place_norm_1 v) (y v)) ∧
    ∑ s, local_height_term_2 f a b t v s ≤ 6 * valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) + 3 * local_log_height f (m v) (finite_place_norm_1 v) (y v)
def dedekind_ring_condition_1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (j : Fin 3), 2 ≤ r →
  4 * r ≤ θ → TrivialPolynomialReduction x θ a b → ∃ t, AdmissibleIntegralTuple (.inr j : AdmissiblePolynomialFamily r) θ a b t ∧ ∀ v : InfinitePlace F,
    (∀ i, v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) →
    let o := archimedean_form_value (.inr j : AdmissiblePolynomialFamily r) θ a b t v
    AdmissiblePolynomialFamily.WeightedOrderConstraints (.inr j : AdmissiblePolynomialFamily r) o (o 0 + o 1 - (o 0 / r + 6 * r)) ∧ o 1 ≤ 4 ∧ ∑ s, o s ≤ 3 * o 0 + 20 * r
def dedekind_field_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (j : HeightOneSpectrum (𝓞 F) → Fin 3) (m : HeightOneSpectrum (𝓞 F) → ℕ)
  (j' : InfinitePlace F → Fin 3), TrivialPolynomialReduction x θ a b → (∀ v, v ∈ S ↔ a * b * (a + b) ∈ v.asIdeal) →
  (∀ v ∈ S, (∀ i, valuation_pow_degree_le_of_total_degree_le v (![a, b, a + b] i) ≤ valuation_pow_degree_le_of_total_degree_le v (![a, b, a + b] (j v))) ∧
    valuation_pow_degree_le_of_total_degree_le v (![a, b, a + b] (j v)) = valuation_pow_degree_le_of_total_degree_le v (![b, a, a] (j v)) + m v) →
  (∀ (v : InfinitePlace F) i, v ((![a, b, a + b] (j' v) : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) →
  let P := ∑ v : InfinitePlace F, v.mult * (θ - Real.log (v ((![a, b, a + b] (j' v) : 𝓞 F) : F)))
  finrank ℚ F * (θ - AbcStatement_1.ht x - 4) ≤ ∑ v ∈ S, valuation_pow_degree_le_of_total_degree_le v (![b, a, a] (j v)) * paired_integrals_eq_diagonal v ∧
  finrank ℚ F * (3 * AbcStatement_1.ht x - 8) ≤ ∑ v ∈ S, m v * paired_integrals_eq_diagonal v + P ∧
  ∑ v ∈ S, valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) * paired_integrals_eq_diagonal v + P ≤ finrank ℚ F * (3 * θ) ∧
  ∑ v ∈ S, (min (m v) 1 : ℕ) * paired_integrals_eq_diagonal v ≤ finrank ℚ F * AbcStatement_1.logarithmicRadical_1 x ∧
  ∑ v ∈ S, finite_place_norm_1 v * paired_integrals_eq_diagonal v ≤ finrank ℚ F * log_discriminant F

def exists_joint_modular_model (r : ℕ) : ℕ := 10 ^ 5 * r
def arithmetic_degree_bound_2 (r : ℕ) : ℕ := (exists_joint_modular_model r * iterated_square_bound r + 1) ^ 6
def binary_growth_bound_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ), 10 ≤ r →
  TrivialPolynomialReduction x θ a b → θ ≤ 500 * AbcStatement_1.ht x → 40 * r ^ 2 ≤ AbcStatement_1.ht x →
  AbcStatement_1.logarithmicRadical_1 x + (1 + 2 / r) * log_discriminant F ≤ (1 / 2 - 4 / r) * AbcStatement_1.ht x →
  ∃ c : SeparatingFormFamily F 2 (arithmetic_degree_bound_2 r) (SevenIndexConstraint r) (AdmissiblePolynomialFamily r) (AdmissiblePolynomialFamily r) (Fin 6 → Fin (exists_joint_modular_model r * iterated_square_bound r + 1)),
    c.θ = θ ∧ (∀ i, c.z (.inl i) = ![a, b] i ∧ c.w (.inl i) = 1) ∧ ∀ (p : ℕ) [Fact p.Prime], arithmetic_degree_bound_2 r < p →
      ∀ (B A : Fin 3 → MvPolynomial (Fin 2) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) (P : NormalizedMomentBounds p 2 (SevenIndexConstraint r)), (∀ v, monodromy_valuation_condition_1 (B v) (A v)) →
      (∀ f : AdmissiblePolynomialFamily r, hypersurface_of_finite_trdeg (B f.valuation_comparison_of_linear_forms) (A f.valuation_comparison_of_linear_forms) (symbol p 2 f.exists_level_three_translate) (symbol p 2 f.snd) = P) → c.invariant_moment_condition p (P ^ exists_joint_modular_model r)
def relation_term_weight (t : ℕ) : ℕ := 30 * (t + 1)
def diagonal_bound (C : ℕ → ℕ → ℕ) (t : ℕ) : ℕ := C (arithmetic_degree_bound_2 (relation_term_weight t)) (arithmetic_degree_bound_2 (relation_term_weight t)) + 40 * relation_term_weight t ^ 2

def auxiliary_core_condition : Prop := integral_basis_linear_independence_condition → polynomial_identity_condition
def dedekind_arithmetic_condition_15 : Prop := fractional_ideal_approximation_at_infinity → witt_variable_renaming_condition
def admissible_family_bound : Prop := dedekind_ideal_condition_4 → vanishing_differential_condition_1 → has_prime_decomposition → witt_variable_renaming_condition → dedekind_number_field_extension_condition
def dedekind_ring_of_linear_independence : Prop := dedekind_ideal_condition_4 → vanishing_differential_condition_1 → has_prime_decomposition → integral_basis_linear_independence_condition → dedekind_ring_condition_1
def weighted_norm_dedekind_bound : Prop := vanishing_differential_condition_1 → has_prime_decomposition → archimedean_bound_4 → dedekind_number_field_extension_condition → dedekind_ring_condition_1 → dedekind_field_bound → exists_bounded_singular_etale_chart →
  logarithmic_height_condition → is_squarefree_specialization → binary_growth_bound_condition
def slope_two_of_diagonal_degree_bounds : Prop := compatible_extension_ideal_condition → polynomial_identity_condition → binary_growth_bound_condition → The_100 → ∀ (E : ℕ) (C : ℕ → ℕ → ℕ), 2 ≤ E →
  (∀ a, 3 ≤ a → degree_sequence_bound E 2 a (C a)) → SlopeTwoWith_1 (diagonal_bound C) E

end w_arith.Flat.LieFactorIsomorphism
