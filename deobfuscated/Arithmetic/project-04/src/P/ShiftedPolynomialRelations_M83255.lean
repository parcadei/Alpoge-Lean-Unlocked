import P.Bounded_M85888

noncomputable section
namespace w_arith.F
open NumberField Module w_arith.translated_modular_norm MvPolynomial
open Ari_102.Pri_101.PrimeSupport_2 (ex)

structure ShiftedPolynomialRelations (F : Type) [Field F] [NumberField F] (r : ℕ) where
  a : 𝓞 F
  c : 𝓞 F
  transform_germ_index : Fin (r ^ 2 + 1) → 𝓞 F
  ub : Fin (r ^ 2 + 1) → 𝓞 F
  unit_of_sub_mem_nonunits : Fin (r ^ 2 + 1) → 𝓞 F
  nonarchimedean_sum_le_one_mul : ℤ
  nb : ℤ
  not_countable_image_ball : ℤ
  a₂ : 𝓞 F
  b₂ : 𝓞 F
  c₂ : 𝓞 F
  ζ : 𝓞 F
  α : 𝓞 F
  ξ : 𝓞 F
  β : 𝓞 F
  uniform_bound_self_adjoint_integral_matrix : ℤ
  exists_subst_hom_preserving_constant : ℤ
  s₀ : 𝓞 F
  t₀ : 𝓞 F
  M₀ : ℤ
  complex_linear_part_basis : (nonarchimedean_sum_le_one_mul : 𝓞 F) * a = (∏ j, transform_germ_index j ^ ex r j) * a₂
  antilinear_part_eq : (nb : 𝓞 F) * (c - a) = (∏ j, ub j ^ ex r j) * b₂
  aeval_tower_eq_eval_map : (not_countable_image_ball : 𝓞 F) * c = (∏ j, unit_of_sub_mem_nonunits j ^ ex r j) * c₂
  eα : ζ * α = uniform_bound_self_adjoint_integral_matrix
  eβ : ξ * β = exists_subst_hom_preserving_constant
  leibniz_defect_le_1 : s₀ * a + t₀ * c = M₀
  hc : c ≠ 0
  hn : nonarchimedean_sum_le_one_mul ≠ 0 ∧ nb ≠ 0 ∧ not_countable_image_ball ≠ 0 ∧ uniform_bound_self_adjoint_integral_matrix ≠ 0 ∧ exists_subst_hom_preserving_constant ≠ 0 ∧ M₀ ≠ 0

namespace ShiftedPolynomialRelations
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : ShiftedPolynomialRelations F r)
def M₁ : ℤ := R.uniform_bound_self_adjoint_integral_matrix ^ r * R.exists_subst_hom_preserving_constant ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.not_countable_image_ball
def μ : ℤ := R.M₀ * R.M₁
def U : 𝓞 F := ∏ j, R.transform_germ_index j ^ ex r j
def V : 𝓞 F := ∏ j, R.ub j ^ ex r j
def W : 𝓞 F := ∏ j, R.unit_of_sub_mem_nonunits j ^ ex r j
def a₁ : 𝓞 F := R.ζ ^ r * (R.exists_subst_hom_preserving_constant : 𝓞 F) ^ r * R.nb * R.not_countable_image_ball * R.a₂
def b₁ : 𝓞 F := R.ξ ^ r * (R.uniform_bound_self_adjoint_integral_matrix : 𝓞 F) ^ r * R.nonarchimedean_sum_le_one_mul * R.not_countable_image_ball * R.b₂
def c₁ : 𝓞 F := (R.uniform_bound_self_adjoint_integral_matrix : 𝓞 F) ^ r * (R.exists_subst_hom_preserving_constant : 𝓞 F) ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.c₂
def s' : 𝓞 F := (R.s₀ + R.t₀) * R.a₁
def t' : 𝓞 F := R.t₀ * R.b₁
def φ : 𝓞 F := (∏ j, R.transform_germ_index j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) * (∏ j, R.unit_of_sub_mem_nonunits j ^ (ex r j - 1))
end ShiftedPolynomialRelations

def integral_presentation_values {F : Type} [Field F] [NumberField F] {r : ℕ} (R : ShiftedPolynomialRelations F r) : IntegralLieBracketBasis r → 𝓞 F
  | Sum.inl i => ![R.α, R.β, (R.μ : 𝓞 F) * R.U * R.a₁, (R.μ : 𝓞 F) * R.V * R.b₁,
      (R.μ : 𝓞 F) * R.M₁ * R.a, (R.μ : 𝓞 F) * R.M₁ * (R.c - R.a), (R.μ : 𝓞 F) * R.M₁ * R.c,
      (R.μ : 𝓞 F) ^ 2, R.t₀, R.s₀ + R.t₀, R.φ] i
  | Sum.inr (Sum.inl i) => ![R.t' * R.c₁, R.s' * R.c₁, R.t' * R.a₁ - R.s' * R.b₁] i
  | Sum.inr (Sum.inr vj) => ![R.transform_germ_index, R.ub, R.unit_of_sub_mem_nonunits] vj.1 vj.2

def ring_of_integers_tuple_condition {F : Type} [Field F] [NumberField F] (r : ℕ) (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ) (y : 𝓞 F) : Prop :=
  Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * number_field_log_bound F ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → lie_hom_of_commutator (∏ j, u j ^ k j) ≤ lie_hom_of_commutator y + (r : ℝ) ^ 4 * number_field_log_bound F) ∧
    (1 - 2 / (r : ℝ)) * log_residue_norm y - log_ideal_norm (Ideal.span {y}) ≤ log_residue_norm (∏ j, u j ^ (ex r j - 1))

def integral_power_relation {F : Type} [Field F] [NumberField F] (r : ℕ) (ζ α : 𝓞 F) (s : ℤ) (y : 𝓞 F) : Prop :=
  Real.log |(s : ℝ)| ≤ finrank ℚ F * number_field_log_bound F ∧ lie_hom_of_commutator (y * ζ ^ r) ≤ log_residue_norm y / finrank ℚ F + r * number_field_log_bound F ∧
    lie_hom_of_commutator α ≤ lie_hom_of_commutator y / r + finrank ℚ F * number_field_log_bound F

structure AbcRatioWitness {F : Type} [Field F] [NumberField F] {r : ℕ} (R : ShiftedPolynomialRelations F r) (X : F) : Prop where
  hX : (R.a : F) = X * R.c
  ha : R.a ≠ 0
  hb : R.c - R.a ≠ 0
  eval_eq_zero_of_aeval_eq_zero_of_indep : lie_hom_of_commutator R.c ≤ AbcStatement_1.ht X + number_field_log_bound F
  bounded_aeval_int : lie_hom_of_commutator R.a ≤ AbcStatement_1.ht X + number_field_log_bound F + (3 * finrank ℚ F + 1)
  map_polynomial_family_comp : lie_hom_of_commutator (R.c - R.a) ≤ AbcStatement_1.ht X + number_field_log_bound F + (3 * finrank ℚ F + 1) + 1
  not_countable_image_ball : finrank ℚ F * (AbcStatement_1.ht X - (3 * finrank ℚ F + 1)) ≤ log_residue_norm R.c
  gcd : Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) ≤ finrank ℚ F * number_field_log_bound F
  inv_product_pos_and_le_inv_mul_pow : log_ideal_norm (Ideal.span {R.a}) + log_ideal_norm (Ideal.span {R.c - R.a}) + log_ideal_norm (Ideal.span {R.c}) ≤
    finrank ℚ F * AbcStatement_1.logarithmicRadical_1 X + 3 * (finrank ℚ F * number_field_log_bound F)
  uniform_bound_self_adjoint_integral_matrix : ring_of_integers_tuple_condition r R.transform_germ_index R.nonarchimedean_sum_le_one_mul R.a
  exists_subst_hom_preserving_constant : ring_of_integers_tuple_condition r R.ub R.nb (R.c - R.a)
  sc : ring_of_integers_tuple_condition r R.unit_of_sub_mem_nonunits R.not_countable_image_ball R.c
  integer_data_eq : integral_power_relation r R.ζ R.α R.uniform_bound_self_adjoint_integral_matrix R.a
  integer_ring_data_1 : integral_power_relation r R.ξ R.β R.exists_subst_hom_preserving_constant (R.c - R.a)
  integer_ring_eq : Real.log |(R.M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) + integral_degree_bound_5 (finrank ℚ F) * number_field_log_bound F
  field_equality : lie_hom_of_commutator R.s₀ ≤ finrank ℚ F * lie_hom_of_commutator R.c + integral_degree_bound_5 (finrank ℚ F) * number_field_log_bound F

def exists_shifted_fraction_prime_power_window : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ X : F, X ≠ 0 → X ≠ 1 →
  (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) → ∃ R : ShiftedPolynomialRelations F r, AbcRatioWitness R X

def prime_power_window_vanishing : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (R : ShiftedPolynomialRelations F r) (i : Fin 7),
  aeval (integral_presentation_values R) (rel r i) = 0

def arithmetic_evaluation_condition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F) (R : ShiftedPolynomialRelations F r),
  AbcRatioWitness R X → δ * AbcStatement_1.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement_1.ht X - AbcStatement_1.logarithmicRadical_1 X →
  (ideal_complexity_bound (finrank ℚ F) r : ℝ) * number_field_log_bound F ≤ AbcStatement_1.ht X →
  BoundedIntegralSolution (finrank ℚ F) r δ (AbcStatement_1.ht X) (ideal_complexity_bound (finrank ℚ F) r * number_field_log_bound F) (integral_presentation_values R)

def arithmetic_degree_condition_13 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (X : F) (R : ShiftedPolynomialRelations F r),
  AbcRatioWitness R X → (ideal_complexity_bound (finrank ℚ F) r : ℝ) * number_field_log_bound F ≤ AbcStatement_1.ht X →
  (∀ x, lie_hom_of_commutator (integral_presentation_values R x) ≤ 10 * finrank ℚ F * AbcStatement_1.ht X) ∧
  (∀ x ∈ ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122, IntegralLieBracketBasis.a, IntegralLieBracketBasis.b, IntegralLieBracketBasis.c} : Set (IntegralLieBracketBasis r)), lie_hom_of_commutator (integral_presentation_values R x) ≤ AbcStatement_1.ht X + ideal_complexity_bound (finrank ℚ F) r * number_field_log_bound F) ∧
  (lie_hom_of_commutator (integral_presentation_values R IntegralLieBracketBasis.exists_bounded_projective_scaling) ≤ AbcStatement_1.ht X / r + ideal_complexity_bound (finrank ℚ F) r * number_field_log_bound F ∧
    lie_hom_of_commutator (integral_presentation_values R IntegralLieBracketBasis.loc_100) ≤ AbcStatement_1.ht X / r + ideal_complexity_bound (finrank ℚ F) r * number_field_log_bound F) ∧
  lie_hom_of_commutator (integral_presentation_values R IntegralLieBracketBasis.m) ≤ ideal_complexity_bound (finrank ℚ F) r * number_field_log_bound F

def arithmetic_height_condition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F) (R : ShiftedPolynomialRelations F r),
  AbcRatioWitness R X → δ * AbcStatement_1.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement_1.ht X - AbcStatement_1.logarithmicRadical_1 X →
  (ideal_complexity_bound (finrank ℚ F) r : ℝ) * number_field_log_bound F ≤ AbcStatement_1.ht X →
  integral_presentation_values R IntegralLieBracketBasis.c ≠ 0 ∧ integral_presentation_values R IntegralLieBracketBasis.m ≠ 0 ∧
  finrank ℚ F * (AbcStatement_1.ht X - ideal_complexity_bound (finrank ℚ F) r * number_field_log_bound F) ≤ derivation_finset_prod (Algebra.norm ℤ (integral_presentation_values R IntegralLieBracketBasis.c)) ∧
  finrank ℚ F * (lie_hom_of_commutator (integral_presentation_values R IntegralLieBracketBasis.exists_polynomial_circuit_coefficients) + lie_hom_of_commutator (integral_presentation_values R IntegralLieBracketBasis.exi_122) + AbcStatement_1.ht X * (δ - 6 / r) - ideal_complexity_bound (finrank ℚ F) r * number_field_log_bound F) ≤
    derivation_finset_prod (Algebra.norm ℤ (integral_presentation_values R IntegralLieBracketBasis.exists_bounded_degree_map)) ∧
  derivation_finset_prod (Algebra.norm ℤ (integral_presentation_values R IntegralLieBracketBasis.exists_bounded_degree_map)) ≤ 10 * finrank ℚ F * AbcStatement_1.ht X

def arithmetic_coefficient_condition_2 : Prop := exists_integral_fraction_with_height_bounds → differential_exactness_dedekind_property → MatrixSplittingConditions → number_field_ideal_condition_26 → ideal_norm_and_size_estimates → exists_shifted_fraction_prime_power_window
def arithmetic_specialization_condition_6 : Prop := arithmetic_point_stability → arithmetic_degree_condition_13
def number_field_polynomial_condition_225 : Prop := arithmetic_point_stability → arithmetic_height_condition_3

end w_arith.F
