import P.CoordinateDerivationData_M72587
import P.ExistsJointModularModel_M34108
import P.PoleBoundData_M70210
import P.PowFourHalfSizeSubOne_M84298

open scoped BigOperators
noncomputable section
namespace w_arith.Flat.One
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module IsDedekindDomain
open w_arith.ridout_form_condition w_arith.ridout_form_condition.ValuationOperatorBounds
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

abbrev AdmissiblePolynomialFamily (r : ℕ) : Type := Fin 3 × Option (Fin (r ^ 2))
abbrev SevenIndexConstraint (r : ℕ) : Type := Fin 2 ⊕ AdmissiblePolynomialFamily r × Fin 3
def coordinate_derivative_of_simple_root : Fin 3 → ℤ := ![0, 1, -1]
def exists_branched_fibers_and_pullback {R : Type} [CommRing R] (j : Fin 3) (a b : R) : R := b - coordinate_derivative_of_simple_root j * a
namespace AdmissiblePolynomialFamily
variable {r : ℕ} (f : AdmissiblePolynomialFamily r)
def e : ℕ := f.2.elim r (· + 1)
def weighted_norm_mul_le : Fin 3 → ℕ := f.2.elim ![1, 2, r + 1] fun _ => ![4, 8 * f.e + 9, 12 * f.e + 8]
def rational_shadow_estimate : MvPolynomial (SevenIndexConstraint r) ℤ :=
  X (.inr (f, 2)) * exists_branched_fibers_and_pullback f.1 (X (.inl 0)) (X (.inl 1)) - X (.inr (f, 0)) ^ f.e * X (.inr (f, 1))
def local_exponent_sum_sub_correction (s l m : ℕ) : ℕ := cross_ratios_in_subfield m * ((f.e - 1) * l - s * f.e) - (f.e + m + 1)
end AdmissiblePolynomialFamily
def weighted_norm_mul_le (r : ℕ) : SevenIndexConstraint r → ℕ := Sum.elim (fun _ => 1) fun x => x.1.weighted_norm_mul_le x.2
structure TrivialPolynomialReduction {F : Type} [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) : Prop where
  eq : 2 * x * b = (b - a : 𝓞 F) ∧ ∀ j, exists_branched_fibers_and_pullback j a b ≠ 0
  mem : Δ ∣ a ∧ Δ ∣ b ∧ Δ ≠ 0 ∧ 32 * (lie_hom_of_commutator Δ + Real.log (3 * degree_exponential_bound F)) ≤ θ
  le : lie_hom_of_commutator a ≤ θ ∧ ∀ j, lie_hom_of_commutator (exists_branched_fibers_and_pullback j a b) ≤ θ
  ge : ∀ v : InfinitePlace F, Real.exp (θ - 5) ≤ max (v a) (v b)
def AdmissibleIntegralTuple {F : Type} [Field F] [NumberField F] {r : ℕ} (f : AdmissiblePolynomialFamily r) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (t : Fin 3 → 𝓞 F) :
    Prop := (∀ i, t i ≠ 0 ∧ Δ ∣ t i ∧ lie_hom_of_commutator (t i) ≤ f.weighted_norm_mul_le i * θ) ∧ t 2 * exists_branched_fibers_and_pullback f.1 a b = t 0 ^ f.e * t 1

def finite_place_sum_bounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (f : AdmissiblePolynomialFamily r) (P : Pol_101 (padic_matrix_set_transform p) (exponent_vector 2 (m + 1))), 1 ≤ r →
  4 * (r ^ 2 + 2) * arithmetic_degree_bound_4 s l m + 1 ≤ k → P ∈ witt_family_submodule p (padic_matrix_set_transform p) m (fun j => (coordinate_derivative_of_simple_root j : witt_vector_ring p)) (r ^ 2) l (cross_ratios_in_subfield m) s →
  weighted_moment_condition p (m + 1) k AdmissiblePolynomialFamily.rational_shadow_estimate (weighted_norm_mul_le r) (X (.inr (f, 2)) ^ arithmetic_degree_bound_4 s l m)
    (fun _ : Unit => X (.inr (f, 0)) ^ f.local_exponent_sum_sub_correction s l m) (fun _ => f.local_exponent_sum_sub_correction s l m * f.weighted_norm_mul_le 0) Finset.univ
    (polynomial_index_count s l m + arithmetic_degree_bound_4 s l m * f.weighted_norm_mul_le 2)
    (ev (padic_matrix_set_transform p) (exponent_vector 2 (m + 1)) (fun i => exists_universal_support_polynomial p (fun _ : SevenIndexConstraint r => m + 1) (padic_matrix_set_transform p) (.inl i)) P)
def polynomial_identity_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (ν : ℝ), x ≠ 0 → x ≠ 1 → Δ ≠ 0 →
  4 * (lie_hom_of_commutator Δ + Real.log (3 * degree_exponential_bound F)) ≤ ν → 8 * ν ≤ AbcStatement_1.ht x → ∃ a b, TrivialPolynomialReduction x Δ (AbcStatement_1.ht x + ν) a b ∧
    Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * (ν + 1)
def dedekind_number_field_extension_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (f : AdmissiblePolynomialFamily r)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (y : HeightOneSpectrum (𝓞 F) → ℕ), TrivialPolynomialReduction x Δ θ a b → f.2.isSome →
  (∀ v ∈ S, 0 < y v ∧ valuation_pow_degree_le_of_total_degree_le v Δ ≤ y v ∧ f.e * y v ≤ valuation_pow_degree_le_of_total_degree_le v (exists_branched_fibers_and_pullback f.1 a b)) →
  ∃ t, AdmissibleIntegralTuple f Δ θ a b t ∧ ∀ v ∈ S, valuation_pow_degree_le_of_total_degree_le v (t 0) = y v ∧ valuation_pow_degree_le_of_total_degree_le v (t 2) = valuation_pow_degree_le_of_total_degree_le v Δ
def dedekind_ring_condition_1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (j : Fin 3),
  2 ≤ r → 4 * r ≤ θ → TrivialPolynomialReduction x Δ θ a b → ∃ t, AdmissibleIntegralTuple ((j, none) : AdmissiblePolynomialFamily r) Δ θ a b t ∧ ∀ v : InfinitePlace F,
    r * Real.log (v (t 0)) ≤ (r - 1) * θ + Real.log (v ((exists_branched_fibers_and_pullback j a b : 𝓞 F) : F)) ∧ (r + 1) * θ - 2 * r ≤ Real.log (v (t 2))
def dedekind_field_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F), TrivialPolynomialReduction x Δ θ a b →
  ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (j : HeightOneSpectrum (𝓞 F) → Fin 3) (j' : InfinitePlace F → Fin 3),
    let G := ∑ v ∈ S, valuation_pow_degree_le_of_total_degree_le v (exists_branched_fibers_and_pullback (j v) a b) * paired_integrals_eq_diagonal v +
      ∑ v : InfinitePlace F, v.mult * (θ - Real.log (v ((exists_branched_fibers_and_pullback (j' v) a b : 𝓞 F) : F)))
    finrank ℚ F * (3 * AbcStatement_1.ht x - 20) ≤ G ∧ G ≤ finrank ℚ F * (3 * θ) ∧
    ∑ v ∈ S, paired_integrals_eq_diagonal v ≤ finrank ℚ F * AbcStatement_1.logarithmicRadical_1 x ∧ ∑ v ∈ S, valuation_pow_degree_le_of_total_degree_le v Δ * paired_integrals_eq_diagonal v ≤ finrank ℚ F * lie_hom_of_commutator Δ

def relation_term_weight (t : ℕ) : ℕ := marked_ideal_order 3 t
def tuple_height (t : ℕ) : ℕ := six_mul_shifted_parameter_product (polynomial_size_bound_add_three 3) 3 t
def order (t : ℕ) : ℕ := pow_four_half_size_sub_one 3 (tuple_height t) + 1
def count_1 (t : ℕ) : ℕ := max (10 * relation_term_weight t ^ 2) (order t)
def residue_degree_eq_finrank_of_surjective (t : ℕ) : ℕ :=
  20 * relation_term_weight t ^ 2 * arithmetic_degree_bound_4 (polynomial_size_bound_add_three 3) (tuple_height t) (pow_four_half_size_sub_one 3 (tuple_height t)) + polynomial_complexity_bound_9 3 (tuple_height t)
def tangent_minor_cross_identity (t : ℕ) : ℕ := relation_term_weight t * (relation_term_weight t ^ 2 + order t)
def binary_growth_bound_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (t : ℕ), x ≠ 0 → x ≠ 1 →
  tangent_minor_cross_identity t * number_field_bound_1 (order t) F ≤ AbcStatement_1.ht x → AbcStatement_1.logarithmicRadical_1 x ≤ (1 - 1 / (t + 1)) * AbcStatement_1.ht x →
  ∃ c : SeparatingFormFamily F (order t) (residue_degree_eq_finrank_of_surjective t) (SevenIndexConstraint (relation_term_weight t)) (AdmissiblePolynomialFamily (relation_term_weight t)) (AdmissiblePolynomialFamily (relation_term_weight t)) Unit,
    AbcStatement_1.ht x ≤ c.θ ∧ c.CoordinateDerivationData .inl ∧ ∀ (p : ℕ) [Fact p.Prime], residue_degree_eq_finrank_of_surjective t < p →
      ∃ (h : MvPolynomial (Fin 2) (padic_matrix_set_transform p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ residue_degree_eq_finrank_of_surjective t ∧
        disjoint_average_norm_dist_bounds p (fun _ : SevenIndexConstraint (relation_term_weight t) => order t) (padic_matrix_set_transform p) (rename .inl h) ∈
          Submodule.span (padic_matrix_set_transform p) {P | c.invariant_moment_condition p P} * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (residue_degree_eq_finrank_of_surjective t)
def weighted_norm_parameter_bound (t : ℕ) : ℕ := 40 * order (t + 1) ^ 3 * tangent_minor_cross_identity (t + 1)

def auxiliary_core_condition : Prop := integral_basis_linear_independence_condition → polynomial_identity_condition
def admissible_family_bound : Prop := LieFactorIsomorphism.witt_variable_renaming_condition → dedekind_number_field_extension_condition
def dedekind_ring_of_linear_independence : Prop := integral_basis_linear_independence_condition → dedekind_ring_condition_1
def weighted_norm_dedekind_bound : Prop := exists_bounded_nonzero_multiplier → polynomial_identity_condition → dedekind_number_field_extension_condition → dedekind_ring_condition_1 → dedekind_field_bound → finite_place_sum_bounds →
  prime_sequence_growth 3 (polynomial_size_bound_add_three 3) (pow_four_half_size_sub_one 3) (polynomial_complexity_bound_9 3) → binary_growth_bound_condition
def is_principal_ideal_condition : Prop := binary_growth_bound_condition → ∀ (E : ℕ → ℕ) (C : ℕ → ℕ → ℕ), (∀ t, 2 ≤ E t) →
  (∀ t, polynomial_growth_condition_53 (E t) (order (t + 1)) (count_1 (t + 1)) (C t)) →
  SlopeOneWith_1 weighted_norm_parameter_bound (fun t => C t (residue_degree_eq_finrank_of_surjective (t + 1)) + weighted_norm_parameter_bound t) E
def has_bounded_discriminant : Prop := ∀ t, weighted_norm_parameter_bound t ≤ 2 ^ (2 ^ 13 * (t + 2))

end w_arith.Flat.One
