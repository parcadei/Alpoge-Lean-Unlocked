module
public import P.AffineRelationSystem_M56484
public import P.EtaleSolution_M71087
public import P.ExistsNonzeroHomogeneousAuxiliary_M29992
public import P.ExistsMultipleOfEigenvalueMem_M48689

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.translated_modular_norm
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField
open Ari_102.Pri_101.PrimeSupport_2 (ex)

abbrev IntegralLieBracketBasis (r : ℕ) : Type := Fin 11 ⊕ Fin 3 ⊕ Fin 3 × Fin (r ^ 2 + 1)
namespace IntegralLieBracketBasis
variable {r : ℕ}
abbrev exists_bounded_projective_scaling : IntegralLieBracketBasis r := .inl 0
abbrev loc_100 : IntegralLieBracketBasis r := .inl 1
abbrev exists_polynomial_circuit_coefficients : IntegralLieBracketBasis r := .inl 2
abbrev exi_122 : IntegralLieBracketBasis r := .inl 3
abbrev a : IntegralLieBracketBasis r := .inl 4
abbrev b : IntegralLieBracketBasis r := .inl 5
abbrev c : IntegralLieBracketBasis r := .inl 6
abbrev m : IntegralLieBracketBasis r := .inl 7
abbrev s : IntegralLieBracketBasis r := .inl 8
abbrev t : IntegralLieBracketBasis r := .inl 9
abbrev exists_bounded_degree_map : IntegralLieBracketBasis r := .inl 10
abbrev q (i : Fin 3) : IntegralLieBracketBasis r := .inr (.inl i)
abbrev u (v : Fin 3) (j : Fin (r ^ 2 + 1)) : IntegralLieBracketBasis r := .inr (.inr (v, j))
end IntegralLieBracketBasis

def exists_uniform_valuation_bound_of_is_algebraic (r : ℕ) (v : Fin 3) : MvPolynomial (IntegralLieBracketBasis r) ℤ := ∏ j, X (IntegralLieBracketBasis.u v j) ^ ex r j
def local_exponent_sum_sub_correction (r : ℕ) : MvPolynomial (IntegralLieBracketBasis r) ℤ := ∏ v, ∏ j, X (IntegralLieBracketBasis.u v j) ^ (ex r j - 1)
def rel (r : ℕ) : Fin 7 → MvPolynomial (IntegralLieBracketBasis r) ℤ :=
  ![X IntegralLieBracketBasis.exists_polynomial_circuit_coefficients - exists_uniform_valuation_bound_of_is_algebraic r 0 * (exists_uniform_valuation_bound_of_is_algebraic r 2 * X (IntegralLieBracketBasis.q 1) + X IntegralLieBracketBasis.loc_100 ^ r * exists_uniform_valuation_bound_of_is_algebraic r 1 * X (IntegralLieBracketBasis.q 2)),
    X IntegralLieBracketBasis.exi_122 - exists_uniform_valuation_bound_of_is_algebraic r 1 * (exists_uniform_valuation_bound_of_is_algebraic r 2 * X (IntegralLieBracketBasis.q 0) - X IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * exists_uniform_valuation_bound_of_is_algebraic r 0 * X (IntegralLieBracketBasis.q 2)),
    X IntegralLieBracketBasis.a - X IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * X IntegralLieBracketBasis.exists_polynomial_circuit_coefficients,
    X IntegralLieBracketBasis.b - X IntegralLieBracketBasis.loc_100 ^ r * X IntegralLieBracketBasis.exi_122,
    X IntegralLieBracketBasis.c - (X IntegralLieBracketBasis.a + X IntegralLieBracketBasis.b),
    X IntegralLieBracketBasis.m - (X IntegralLieBracketBasis.s * X IntegralLieBracketBasis.b + X IntegralLieBracketBasis.t * X IntegralLieBracketBasis.a),
    X IntegralLieBracketBasis.exists_bounded_degree_map - local_exponent_sum_sub_correction r]
def height_data_reindex (r : ℕ) : ℕ → IntegralLieBracketBasis r
  | 0 => IntegralLieBracketBasis.exists_bounded_degree_map
  | _ + 1 => IntegralLieBracketBasis.c

def cross_ratios_in_subfield (m : ℕ) : ℕ := 8 * (m + 1) ^ 2
def configuration_permutation_subgroup (d κ j : ℕ) : ℕ := (8 * d) ^ j * (κ + 1)
def bilinear_mem_span_of_mem_span (d s l m κ : ℕ) : ℕ → ℕ
  | 0 => cross_ratios_in_subfield m * (l - (2 * s + 1))
  | j + 1 => configuration_permutation_subgroup d κ (j + 1)
def recursive_weight_bound (d r s l m κ : ℕ) (τ : IntegralLieBracketBasis r → ℝ) : ℕ → ℝ
  | 0 => d * cross_ratios_in_subfield m * ((τ IntegralLieBracketBasis.exists_polynomial_circuit_coefficients + τ IntegralLieBracketBasis.exi_122) * (l + s) + (τ IntegralLieBracketBasis.exists_bounded_projective_scaling + τ IntegralLieBracketBasis.loc_100) * (l + 2 * s * r))
  | j + 1 => d * κ * max (τ IntegralLieBracketBasis.a) (max (τ IntegralLieBracketBasis.b) (τ IntegralLieBracketBasis.c)) +
      ((d - 1) * τ IntegralLieBracketBasis.c + τ IntegralLieBracketBasis.m) * ∑ i ∈ Finset.range (j + 1), (configuration_permutation_subgroup d κ (i + 1) : ℝ)
def pow_mul_unit_identity (d r s l m κ : ℕ) : ℕ := 100 * d * r ^ 4 * (cross_ratios_in_subfield m * (l + s + 1) + configuration_permutation_subgroup d κ (d + 1))

def polynomial_list_bound (s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      disjoint_average_norm_dist_bounds p _ K h ∈ perturbed_joint_filtration p K m r l (8 * (m + 1) ^ 2 : ℕ) s δ

def bounded_polynomial_subspace_1 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ) (τ : IntegralLieBracketBasis r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (Pol_101 K fun _ : IntegralLieBracketBasis r × Fin d => m + 1) :=
  null (κ := Fin 7 × Fin d) (φ := Unit) p K (m + 1) k
    (fun x => aeval (fun y => exists_universal_support_polynomial p (fun _ : IntegralLieBracketBasis r × Fin d => m + 1) K (y, x.2)) (rel r x.1)) (fun x => τ x.1) γ
    fun j _ => (∏ i, disjoint_average_norm_dist_bounds p _ K (X (height_data_reindex r j, i))) ^ g j

def number_field_polynomial_condition_17 : Prop :=
  ∀ s l m κ d r k : ℕ, polynomial_list_bound s l m κ → 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → pow_mul_unit_identity d r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ τ : IntegralLieBracketBasis r → ℝ, (∀ x, 0 ≤ τ x) → ∃ e e' : Fin d → ℕ,
      disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (∏ i, X (IntegralLieBracketBasis.c, i) ^ e i * X (IntegralLieBracketBasis.m, i) ^ e' i) ∈
        bounded_polynomial_subspace_1 p (PrimeLocalAnalysis.padic_matrix_set_transform p) d r m k τ (recursive_weight_bound d r s l m κ τ) (bilinear_mem_span_of_mem_span d s l m κ) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]
def lie_hom_of_commutator (x : 𝓞 F) : ℝ := Real.log (max 1 (house (x : F)))
def number_field_log_bound (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|

structure BoundedIntegralSolution (d r : ℕ) (δ h o : ℝ) (z : IntegralLieBracketBasis r → 𝓞 F) : Prop where
  rel : ∀ i, aeval z (rel r i) = 0
  ne : z IntegralLieBracketBasis.c ≠ 0 ∧ z IntegralLieBracketBasis.m ≠ 0
  all : ∀ x, lie_hom_of_commutator (z x) ≤ 10 * d * h
  exi_138 : ∀ x ∈ ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.a, IntegralLieBracketBasis.b, IntegralLieBracketBasis.c} : Set (IntegralLieBracketBasis r)), lie_hom_of_commutator (z x) ≤ h + o
  unit : lie_hom_of_commutator (z IntegralLieBracketBasis.exists_bounded_projective_scaling) ≤ h / r + o ∧ lie_hom_of_commutator (z IntegralLieBracketBasis.loc_100) ≤ h / r + o
  small : lie_hom_of_commutator (z IntegralLieBracketBasis.m) ≤ o
  not_countable_image_ball : d * (h - o) ≤ derivation_finset_prod (Algebra.norm ℤ (z IntegralLieBracketBasis.c))
  lo : d * (lie_hom_of_commutator (z IntegralLieBracketBasis.exists_polynomial_circuit_coefficients) + lie_hom_of_commutator (z IntegralLieBracketBasis.exi_122) + h * (δ - 6 / r) - o) ≤ derivation_finset_prod (Algebra.norm ℤ (z IntegralLieBracketBasis.exists_bounded_degree_map))
  hi : derivation_finset_prod (Algebra.norm ℤ (z IntegralLieBracketBasis.exists_bounded_degree_map)) ≤ 10 * d * h
end Field

def is_field_bound (cF : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d r : ℕ), Module.finrank ℚ F = d → 2 ≤ r →
    ∀ (δ : ℝ) (x : F), 0 < δ → δ ≤ 1 → x ≠ 0 → x ≠ 1 → AbcStatement_1.logarithmicRadical_1 x ≤ (1 - δ) * AbcStatement_1.ht x →
      cF d r * number_field_log_bound F ≤ AbcStatement_1.ht x →
      ∃ (h : ℝ) (z : IntegralLieBracketBasis r → 𝓞 F), AbcStatement_1.ht x ≤ h ∧ BoundedIntegralSolution d r (δ / 2 ^ (d + 2)) h (cF d r * number_field_log_bound F) z

def height_degree_bound_3 (d t : ℕ) : ℕ := 22 * (t + 2) * 2 ^ (d + 2)
def height_one_prime_weight (s d t : ℕ) : ℕ := 40 * (s + 1) * (t + 2) * 2 ^ (d + 2)
def theta_conjugation_inverse_matrix (cF : ℕ → ℕ → ℕ) (d t J₀ Q : ℕ) : ℕ := height_degree_bound_3 d t * cF d (height_degree_bound_3 d t) + J₀ + Q + 1

def PoleBoundData : Prop :=
  ∀ (cF : ℕ → ℕ → ℕ), is_field_bound cF → number_field_polynomial_condition_17 → ∀ s m κ d t J₀ Q : ℕ, 1 ≤ d → polynomial_list_bound s (height_one_prime_weight s d t) m κ →
    uniform_parameter_bounds d (IntegralLieBracketBasis (height_degree_bound_3 d t)) (Fin 7) (m + 1) (d + 1) (pow_mul_unit_identity d (height_degree_bound_3 d t) s (height_one_prime_weight s d t) m κ) J₀ Q →
    AbcStatement_1.EtaleSolution d (1 / (t + 1)) (theta_conjugation_inverse_matrix cF d t J₀ Q)

end w_arith.translated_modular_norm
