import P.LogResidueNorm_M68960
import P.ExistsUniformValuationBoundOfIsAlgebra_M95527

section

noncomputable section

namespace ExplicitBounds_1.NumberFieldIdeals_2

open _root_.NumberField Module
open Ari_102.Pri_101.PrimeSupport_2 (ex)

structure IntegralCoefficientData (F : Type) [Field F] [NumberField F] (r : ℕ) where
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

namespace IntegralCoefficientData

variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : IntegralCoefficientData F r)

def integral_constant_1 : ℤ := R.uniform_bound_self_adjoint_integral_matrix ^ r * R.exists_subst_hom_preserving_constant ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.not_countable_image_ball

def eval_weighted_homogeneous_scale : ℤ := R.M₀ * R.integral_constant_1

def pow_le_uniform_bound : 𝓞 F := ∏ j, R.transform_germ_index j ^ ex r j

def degree_height_bounds_of_power_le : 𝓞 F := ∏ j, R.ub j ^ ex r j

def distinguished_integer : 𝓞 F := ∏ j, R.unit_of_sub_mem_nonunits j ^ ex r j

def first_integral_parameter : 𝓞 F := R.ζ ^ r * (R.exists_subst_hom_preserving_constant : 𝓞 F) ^ r * R.nb * R.not_countable_image_ball * R.a₂

def second_integral_parameter : 𝓞 F := R.ξ ^ r * (R.uniform_bound_self_adjoint_integral_matrix : 𝓞 F) ^ r * R.nonarchimedean_sum_le_one_mul * R.not_countable_image_ball * R.b₂

def distinguished_algebraic_integer : 𝓞 F := (R.uniform_bound_self_adjoint_integral_matrix : 𝓞 F) ^ r * (R.exists_subst_hom_preserving_constant : 𝓞 F) ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.c₂

def integral_numerator : 𝓞 F := (R.s₀ + R.t₀) * R.first_integral_parameter

def integral_denominator : 𝓞 F := R.t₀ * R.second_integral_parameter

def distinguished_integer_1 : 𝓞 F :=
  (∏ j, R.transform_germ_index j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) * (∏ j, R.unit_of_sub_mem_nonunits j ^ (ex r j - 1))

private theorem integral_product_bound :
    (R.integral_constant_1 : 𝓞 F) = (R.uniform_bound_self_adjoint_integral_matrix : 𝓞 F) ^ r * (R.exists_subst_hom_preserving_constant : 𝓞 F) ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.not_countable_image_ball := by
  push_cast [integral_constant_1]; ring

private theorem alpha_pow_mul_parameter :
    R.α ^ r * (R.pow_le_uniform_bound * R.first_integral_parameter) = R.integral_constant_1 * R.a := by
  have hz : R.ζ ^ r * R.α ^ r = (R.uniform_bound_self_adjoint_integral_matrix : 𝓞 F) ^ r := by rw [← mul_pow, R.eα]
  have complex_linear_part_basis : (R.nonarchimedean_sum_le_one_mul : 𝓞 F) * R.a = R.pow_le_uniform_bound * R.a₂ := R.complex_linear_part_basis
  rw [integral_product_bound, first_integral_parameter]
  linear_combination (R.pow_le_uniform_bound * (R.exists_subst_hom_preserving_constant : 𝓞 F) ^ r * R.nb * R.not_countable_image_ball * R.a₂) * hz -
    ((R.uniform_bound_self_adjoint_integral_matrix : 𝓞 F) ^ r * (R.exists_subst_hom_preserving_constant : 𝓞 F) ^ r * R.nb * R.not_countable_image_ball) * complex_linear_part_basis

private theorem beta_pow_mul_parameter :
    R.β ^ r * (R.degree_height_bounds_of_power_le * R.second_integral_parameter) = R.integral_constant_1 * (R.c - R.a) := by
  have hx : R.ξ ^ r * R.β ^ r = (R.exists_subst_hom_preserving_constant : 𝓞 F) ^ r := by rw [← mul_pow, R.eβ]
  have antilinear_part_eq : (R.nb : 𝓞 F) * (R.c - R.a) = R.degree_height_bounds_of_power_le * R.b₂ := R.antilinear_part_eq
  rw [integral_product_bound, second_integral_parameter]
  linear_combination (R.degree_height_bounds_of_power_le * (R.uniform_bound_self_adjoint_integral_matrix : 𝓞 F) ^ r * R.nonarchimedean_sum_le_one_mul * R.not_countable_image_ball * R.b₂) * hx -
    ((R.uniform_bound_self_adjoint_integral_matrix : 𝓞 F) ^ r * (R.exists_subst_hom_preserving_constant : 𝓞 F) ^ r * R.nonarchimedean_sum_le_one_mul * R.not_countable_image_ball) * antilinear_part_eq

private theorem integral_parameter_product : R.distinguished_integer * R.distinguished_algebraic_integer = R.integral_constant_1 * R.c := by
  have aeval_tower_eq_eval_map : (R.not_countable_image_ball : 𝓞 F) * R.c = R.distinguished_integer * R.c₂ := R.aeval_tower_eq_eval_map
  rw [integral_product_bound, distinguished_algebraic_integer]
  linear_combination -((R.uniform_bound_self_adjoint_integral_matrix : 𝓞 F) ^ r * (R.exists_subst_hom_preserving_constant : 𝓞 F) ^ r * R.nonarchimedean_sum_le_one_mul * R.nb) * aeval_tower_eq_eval_map

end IntegralCoefficientData

def integral_presentation_values {F : Type} [Field F] [NumberField F] {r : ℕ} (R : IntegralCoefficientData F r) : w_arith.translated_modular_norm.IntegralLieBracketBasis r → 𝓞
    F
  | Sum.inl i => ![R.α, R.β, (R.eval_weighted_homogeneous_scale : 𝓞 F) * R.pow_le_uniform_bound * R.first_integral_parameter,
      (R.eval_weighted_homogeneous_scale : 𝓞 F) * R.degree_height_bounds_of_power_le * R.second_integral_parameter, (R.eval_weighted_homogeneous_scale : 𝓞 F) * R.integral_constant_1 * R.a,
      (R.eval_weighted_homogeneous_scale : 𝓞 F) * R.integral_constant_1 * (R.c - R.a), (R.eval_weighted_homogeneous_scale : 𝓞 F) * R.integral_constant_1 * R.c,
      (R.eval_weighted_homogeneous_scale : 𝓞 F) ^ 2, R.t₀, R.s₀ + R.t₀, R.distinguished_integer_1] i
  | Sum.inr (Sum.inl i) => ![R.integral_denominator * R.distinguished_algebraic_integer, R.integral_numerator * R.distinguished_algebraic_integer,
      R.integral_denominator * R.first_integral_parameter - R.integral_numerator * R.second_integral_parameter] i
  | Sum.inr (Sum.inr vj) => ![R.transform_germ_index, R.ub, R.unit_of_sub_mem_nonunits] vj.1 vj.2

theorem eval_presentation_relation {F : Type} [Field F] [NumberField F] {r : ℕ} (R : IntegralCoefficientData F r)
    (i : Fin 7) : MvPolynomial.aeval (integral_presentation_values R) (w_arith.translated_modular_norm.rel r i) = 0 := by
  have hμ : (R.eval_weighted_homogeneous_scale : 𝓞 F) = R.M₀ * R.integral_constant_1 := by push_cast [IntegralCoefficientData.eval_weighted_homogeneous_scale]; rfl
  have hA := R.alpha_pow_mul_parameter
  have hB := R.beta_pow_mul_parameter
  have hC := R.integral_parameter_product
  have hM : R.s₀ * R.a + R.t₀ * R.c = R.M₀ := R.leibniz_defect_le_1
  fin_cases i <;>
    simp [w_arith.translated_modular_norm.rel, w_arith.translated_modular_norm.exists_uniform_valuation_bound_of_is_algebraic, w_arith.translated_modular_norm.local_exponent_sum_sub_correction, integral_presentation_values, IntegralCoefficientData.distinguished_integer_1,
        Fin.prod_univ_three,
      IntegralCoefficientData.integral_numerator, IntegralCoefficientData.integral_denominator, ← IntegralCoefficientData.pow_le_uniform_bound.eq_1,
      ← IntegralCoefficientData.degree_height_bounds_of_power_le.eq_1, ← IntegralCoefficientData.distinguished_integer.eq_1]
  · linear_combination (R.pow_le_uniform_bound * R.first_integral_parameter) * hμ - (R.pow_le_uniform_bound * R.first_integral_parameter * R.integral_constant_1) * hM -
      (R.pow_le_uniform_bound * ((R.s₀ + R.t₀) * R.first_integral_parameter)) * hC +
      (R.pow_le_uniform_bound * ((R.s₀ + R.t₀) * R.first_integral_parameter) - R.pow_le_uniform_bound * R.t₀ * R.first_integral_parameter) * hB
  · linear_combination (R.degree_height_bounds_of_power_le * R.second_integral_parameter) * hμ - (R.degree_height_bounds_of_power_le * R.second_integral_parameter * R.integral_constant_1) * hM -
      (R.degree_height_bounds_of_power_le * R.t₀ * R.second_integral_parameter) * hC +
      (R.degree_height_bounds_of_power_le * R.t₀ * R.second_integral_parameter - R.degree_height_bounds_of_power_le * (R.s₀ + R.t₀) * R.second_integral_parameter) * hA
  · linear_combination -(R.eval_weighted_homogeneous_scale : 𝓞 F) * hA
  · linear_combination -(R.eval_weighted_homogeneous_scale : 𝓞 F) * hB
  · ring
  · linear_combination (R.eval_weighted_homogeneous_scale : 𝓞 F) * hμ - (R.eval_weighted_homogeneous_scale * R.integral_constant_1 : 𝓞 F) * hM

def ring_of_integers_tuple_condition {F : Type} [Field F] [NumberField F] (r : ℕ) (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ)
    (y : 𝓞 F) : Prop :=
  Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * w_arith.translated_modular_norm.number_field_log_bound F ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) →
      w_arith.translated_modular_norm.lie_hom_of_commutator (∏ j, u j ^ k j) ≤ w_arith.translated_modular_norm.lie_hom_of_commutator y + (r : ℝ) ^ 4 * w_arith.translated_modular_norm.number_field_log_bound F) ∧
    (1 - 2 / (r : ℝ)) * log_residue_norm y - ideal_weight (Ideal.span {y}) ≤
      log_residue_norm (∏ j, u j ^ (ex r j - 1))

def integral_power_relation {F : Type} [Field F] [NumberField F] (r : ℕ) (ζ α : 𝓞 F) (s : ℤ) (y : 𝓞 F) :
    Prop :=
  Real.log |(s : ℝ)| ≤ finrank ℚ F * w_arith.translated_modular_norm.number_field_log_bound F ∧ w_arith.translated_modular_norm.lie_hom_of_commutator (y * ζ ^ r) ≤ log_residue_norm y /
      finrank ℚ F + r * w_arith.translated_modular_norm.number_field_log_bound F ∧
    w_arith.translated_modular_norm.lie_hom_of_commutator α ≤ w_arith.translated_modular_norm.lie_hom_of_commutator y / r + finrank ℚ F * w_arith.translated_modular_norm.number_field_log_bound F

structure IntegralCoefficientData.MultiplicativeMajorantFamily {F : Type} [Field F] [NumberField F] {r : ℕ} (R : IntegralCoefficientData F r)
    (X : F) : Prop where
  hX : (R.a : F) = X * R.c
  ha : R.a ≠ 0
  hb : R.c - R.a ≠ 0
  eval_eq_zero_of_aeval_eq_zero_of_indep : w_arith.translated_modular_norm.lie_hom_of_commutator R.c ≤ AbcStatement_1.ht X + w_arith.translated_modular_norm.number_field_log_bound F
  bounded_aeval_int : w_arith.translated_modular_norm.lie_hom_of_commutator R.a ≤ AbcStatement_1.ht X + w_arith.translated_modular_norm.number_field_log_bound F + (3 * finrank ℚ F + 1)
  map_polynomial_family_comp : w_arith.translated_modular_norm.lie_hom_of_commutator (R.c - R.a) ≤ AbcStatement_1.ht X + w_arith.translated_modular_norm.number_field_log_bound F + (3 * finrank ℚ F + 1) + 1
  not_countable_image_ball : finrank ℚ F * (AbcStatement_1.ht X - (3 * finrank ℚ F + 1)) ≤ log_residue_norm R.c
  gcd : Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) ≤ finrank ℚ F * w_arith.translated_modular_norm.number_field_log_bound F
  inv_product_pos_and_le_inv_mul_pow : ideal_weight (Ideal.span {R.a}) + ideal_weight (Ideal.span {R.c - R.a}) +
          ideal_weight (Ideal.span {R.c}) ≤ finrank ℚ F * AbcStatement_1.logarithmicRadical_1 X + 3 * (finrank ℚ F *
              w_arith.translated_modular_norm.number_field_log_bound F)
  uniform_bound_self_adjoint_integral_matrix : ring_of_integers_tuple_condition r R.transform_germ_index R.nonarchimedean_sum_le_one_mul R.a
  exists_subst_hom_preserving_constant : ring_of_integers_tuple_condition r R.ub R.nb (R.c - R.a)
  sc : ring_of_integers_tuple_condition r R.unit_of_sub_mem_nonunits R.not_countable_image_ball R.c
  integer_data_eq : integral_power_relation r R.ζ R.α R.uniform_bound_self_adjoint_integral_matrix R.a
  integer_ring_data_1 : integral_power_relation r R.ξ R.β R.exists_subst_hom_preserving_constant (R.c - R.a)
  integer_ring_eq : Real.log |(R.M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) +
          integral_degree_bound_5 (finrank ℚ F) * w_arith.translated_modular_norm.number_field_log_bound F
  field_equality : w_arith.translated_modular_norm.lie_hom_of_commutator R.s₀ ≤ finrank ℚ F * w_arith.translated_modular_norm.lie_hom_of_commutator R.c + integral_degree_bound_5 (finrank ℚ F) * w_arith.translated_modular_norm.number_field_log_bound
          F

end ExplicitBounds_1.NumberFieldIdeals_2
