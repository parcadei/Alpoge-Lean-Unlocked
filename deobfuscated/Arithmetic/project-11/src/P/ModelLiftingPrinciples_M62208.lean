import P.PolynomialSpecializationProperty_M84950
import P.SublatticeShiftAndTailConditions_M88220
import P.ProductRpowBound_M57341

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1 MvPolynomial _root_.NumberField _root_.AbcStatement_1 w_arith.V.EffectiveForm_1
  w_arith.V.AlgebraicSpecialization_1.PolynomialNorms
open Fintype (card)

def rational_specialization_condition {σ Φ : Type} [Fintype σ] (ξ : Φ → MvPolynomial σ ℤ) (c M : ℕ) (e : σ → ℚ) : Prop :=
  ∀ v : σ → ℚ,
  (∀ i, c * |map_of_equiv_add_smul e v (ξ i)| ≤ |aeval e (ξ i)| ∧ weighted_integer_polynomial_condition M e v (ξ i)) → v = 0

def rational_coordinate_condition {σ Φ : Type} (ξ : Φ → MvPolynomial σ ℤ) (η : ℝ) (e e' : σ → ℚ) : Prop :=
  ∀ i, |((aeval e (ξ i) - aeval e' (ξ i) : ℚ) : ℝ)| ≤ η * |((aeval e (ξ i) : ℚ) : ℝ)|

def lift_polynomial_family_1 (k : ℕ) {σ Φ : Type} (ξ : Φ → MvPolynomial σ ℤ) :
    Option (Fin k) × Φ ⊕ Fin k × Φ → MvPolynomial (Option (Fin k) × σ) ℤ :=
  Sum.elim (fun p => rename (Prod.mk p.1) (ξ p.2))
    fun p => rename (Prod.mk (some p.1)) (ξ p.2) - rename (Prod.mk none) (ξ p.2)

def nonarchimedean_bound_2 : Prop := ∀ (c M k ρ : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (η : ℝ)
  (e : Option (Fin k) → σ → ℚ), 0 < c → 0 < ρ → 4 * c * ρ * η ≤ 1 → (∀ j, rational_specialization_condition ξ c M (e j)) →
  (∀ j, rational_coordinate_condition ξ η (e (some j)) (e none)) → ∃ exists_bounded_column_map : _ → Fin ((8 * c * ρ + 1) ^ card Φ),
    ¬ bounded_column_condition (lift_polynomial_family_1 k ξ) (fun l => e l.1 l.2) M ρ exists_bounded_column_map

def polynomial_approximation_cell_partition : Prop := ∀ (c : ℕ) (σ Φ : Type) [Fintype Φ] (ξ : Φ → MvPolynomial σ ℤ) (L Λ : ℝ),
  (∀ i, Bounded_1 c (ξ i)) → 0 ≤ L → 0 ≤ Λ → ∃ (C : ℕ) (cell : (σ → ℤ) → Fin C),
    (C : ℝ) ≤ ((4 * c * (L + 1) + 3) * Real.exp Λ) ^ card Φ ∧ ∀ e e' : σ → ℤ,
      (∀ l, |(e l : ℝ)| ≤ Real.exp L ∧ |(e' l : ℝ)| ≤ Real.exp L) → cell e = cell e' →
        rational_coordinate_condition ξ (Real.exp (-Λ)) (fun l => e l) fun l => e' l

def number_field_absolute_value_condition_74 : Prop := ∀ (a c M m : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (i : σ)
  (J : ℝ) (e : Option (Fin (40 * a ^ 2)) → σ → ℤ), card σ + card Φ ≤ a →
      (∀ i, Bounded_1 (2 ^ a) (ξ i)) →
  c ≤ tower_1 2 a → 0 < M → (M : ℝ) ≤ Real.exp J → ((m + 2) ^ polynomial_height_index (243 * a ^ 3 + 2) : ℕ) ≤ J →
  (∀ j l, |(e j l : ℝ)| ≤ Real.exp (a * J)) → (∀ j, rational_specialization_condition ξ c M fun l => e j l) →
  (∀ j, rational_coordinate_condition ξ (Real.exp (-(J / (4 * a ^ 2)))) (fun l => e (some j) l) fun l => e none l) →
    rational_tuple_condition m (polynomial_height_index (243 * a ^ 3 + 2)) J fun j => (e (some j) i : ℚ)

def local_absolute_value_condition_17 : Prop := ∀ (a c M : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (J : ℝ)
  (T : Finset (σ → ℤ)), card σ + card Φ ≤ a → (∀ i, Bounded_1 (2 ^ a) (ξ i)) → c ≤ tower_1 2 a → 0 < M →
  (M : ℝ) ≤ Real.exp J → (tower_1 4 (10 ^ 7 * a ^ 6) : ℕ) ≤ J →
  (∀ e ∈ T, (∀ l, |(e l : ℝ)| ≤ Real.exp (a * J)) ∧ rational_specialization_condition ξ c M fun l => e l) → (T.card : ℝ) ≤
      Real.exp (J / a)

def iterated_square_genus_bound (g : ℕ) : ℕ := (8 * (g + 1)) ^ 2 ^ g

def bounded_polynomial_representation_1 {d : ℕ} {Φ : Type} (B : ℕ) (ξ : Φ → MvPolynomial (Fin d) ℤ)
    (x : MvPolynomial (Fin d) ℤ) : Prop :=
  ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (θ Λ : ℝ) (z β : Fin d → F) (r : F), SublatticeShiftAndTailConditions w B θ →
    Function.Injective z → 0 ≤ Λ → (∀ i, w (map_of_equiv_add_smul (exists_sum_mul_of_mem_gen z) (coordinate_factor z β) (ξ i)) ≤
      Λ * w (aeval (exists_sum_mul_of_mem_gen z) (ξ i))) → w (r * aeval z x) ≤ 1 → θ ^ B * w (r * map_of_equiv_add_smul z β x) ≤ Λ

def variables_and_bounded_linear_forms {d : ℕ} {Φ : Type} (B g : ℕ) (ξ : Φ → MvPolynomial (Fin d) ℤ) : Prop :=
  (∀ a, ∃ i, ξ i = X a) ∧
  ∀ lam : Fin d → ℤ, (∀ a, (lam a).natAbs ≤ g) → bounded_polynomial_representation_1 B ξ (∑ a, C (lam a) * X a)

def absolute_value_height_bound_4 : Prop := ∀ (g d : ℕ) (x : MvPolynomial (Fin d) ℤ), d ≤ g →
  Bounded_1 ((g + 2) ^ 2) x → ∃ ξ : (Option (Option (Fin d × Fin d)) → Fin (d ^ d + 1)) →
    MvPolynomial (Fin d) ℤ, (∀ i, Bounded_1 (tower_1 2 ((g + 2) ^ 4)) (ξ i)) ∧
        bounded_polynomial_representation_1 (tower_1 2 ((g + 2) ^ 2)) ξ x

def global_absolute_value_condition_3 : Prop := ∀ g d : ℕ, d ≤ g →
  ∃ (Φ : Type) (_ : Fintype Φ) (ξ : Φ → MvPolynomial (Fin d) ℤ), d + card Φ ≤ 2 ^ (g + 3) ^ 4 ∧
    (∀ i, Bounded_1 (tower_1 2 ((g + 3) ^ 4)) (ξ i)) ∧ variables_and_bounded_linear_forms (tower_1 2 ((g + 3) ^ 2)) g ξ

def absolute_value_extension_2 : Prop := ∀ (B d m : ℕ) (F Φ : Type) [Field F] [NumberField F] (τ : F →+* ℂ)
    (z : Fin d → F)
  (R : Polynomial ℚ) (e v : Fin d → ℚ) (a : Fin d) (ξ : Φ → MvPolynomial (Fin d) ℤ), d ≤ B →
      variables_and_bounded_linear_forms B 1 ξ →
  Function.Injective z → (∀ b, IsIntegral ℤ (z b)) → NumberFieldIdeals_1.complex_element_condition m (τ (z a)) →
      (exists_sum_mul_of_mem_gen z = fun i => (e i : F)) →
  ((coordinate_factor z fun b => Polynomial.aeval (z b) R) = fun i => (v i : F)) →
  (∀ i, weighted_integer_polynomial_condition (m * (B * B).factorial) e v (ξ i)) →
    IsIntegral ℤ (((B * B).factorial : F) * Polynomial.aeval (z a) R)

def place_bound_condition_2 : Prop := ∀ (B c d n m : ℕ) (Φ : Type) (π : Fin (n + 1) → Fin (n + 1))
    (z : Fin (n + 1) → ℂ)
  (ξ : Φ → MvPolynomial (Fin d) ℤ), n < B → (B * B).factorial * B ^ B < c →
      variables_and_bounded_linear_forms B (n + 1) ξ → NumberFieldIdeals_1.IntegralConjugateFamily m π z →
  (minpoly ℚ (z 0)).natDegree = d → rational_specialization_condition ξ c (m * (B * B).factorial) fun i : Fin d =>
      (minpoly ℚ (z 0)).coeff i

def number_field_local_bound : Prop := ∀ (g n m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (J : ℝ)
  (T : Finset ℂ), n ≤ g → (tower_1 5 (6 * (g + 4) ^ 4 + 24) : ℕ) ≤ J → 0 < m → (m : ℝ) ≤ Real.exp J →
  (∀ t ∈ T, ∃ z, NumberFieldIdeals_1.IntegralConjugateFamily m π z ∧ ‖z‖ ≤ Real.exp (2 ^ (g + 4) ^ 2 * J) ∧ z 0 = t) →
    (T.card : ℝ) ≤ Real.exp (J / 2 ^ (g + 4) ^ 2)

def archimedean_height_bound_2 : Prop := CountingFields_1.uniform_bivariate_bound fun g => tower_1 6 (7 * (g + 4) ^ 4)

def number_field_abs_value_condition_2 : Prop := CountingFieldsBounds_1.AllCountsWith_1 fun g => tower_1 6 ((g + 2) ^ 27)

def field_tower_constant_bound : Prop := bombieri_lang_height_conjecture_1 → polynomial_degree_condition_88 → nonarchimedean_bound_2 → number_field_absolute_value_condition_74
def local_abs_value_of_support_and_place_conditions : Prop := exists_tuple_avoiding_bounded_condition → polynomial_approximation_cell_partition → number_field_absolute_value_condition_74 → local_absolute_value_condition_17
def abs_value_comparison_at_odd_genus_bound : Prop := bombieri_lang_height_conjecture_1 → aeval_eq_prod_specializations → coeff_prod_linear_forms_formula fun g => iterated_square_genus_bound (2 * g + 1)
def height_bound_of_model_lifting : Prop := bombieri_lang_height_conjecture_1 → dual_number_evaluation_identities → weighted_height_inequality_with_error → is_measure_continuous → absolute_value_equivalence_2 →
  (coeff_prod_linear_forms_formula fun g => iterated_square_genus_bound (2 * g + 1)) → absolute_value_height_bound_4
def global_abs_value_of_height_bound : Prop := bombieri_lang_height_conjecture_1 → absolute_value_height_bound_4 → global_absolute_value_condition_3
def absolute_value_extension_reduction : Prop := LocalArithmetic_1.Moc_101.tower_local_absolute_value_condition → NumberFieldIdeals_1.finite_place_eval_integrality_criterion →
    bounded_sum_absolute_values → strict_coordinate_bound_1 →
    absolute_value_extension_2
def place_bound_of_sum_norm_and_extension : Prop := bounded_sum_absolute_values → separable_root_coordinate_interpolation → minpoly_splits_with_distinct_roots → absolute_value_extension_2 →
    place_bound_condition_2
def absolute_value_comparison_19 : Prop :=
  minpoly_coefficient_bound → global_absolute_value_condition_3 → place_bound_condition_2 → local_absolute_value_condition_17 → number_field_local_bound
def absolute_value_criterion_1 : Prop := NumberFieldIdeals_1.embedding_condition_of_discr_prime_support → bounded_conjugate_generating_family →
    number_field_local_bound →
    archimedean_height_bound_2
def absolute_value_implication : Prop := archimedean_height_bound_2 → number_field_abs_value_condition_2

structure WittHomogeneityHypotheses : Prop where
  exists_bihomogeneous_coordinates : bombieri_lang_height_conjecture_1
  finite_place_sum_bound : LocalArithmetic_1.directional_derivative_nonneg_criterion.intermediate_field_iteration_condition
  exists_finsupp_finite_place_exponents : LocalArithmetic_1.Moc_101.tower_local_absolute_value_condition
  radical : NumberFieldIdeals_1.finite_place_eval_integrality_criterion
  discriminant : NumberFieldIdeals_1.embedding_condition_of_discr_prime_support
  generated : bounded_conjugate_generating_family
  generated_cotangent_of_homogeneous_system : minpoly_coefficient_bound
  short : exists_distinct_bounded_vectors_same_image
  roots : PolynomialNorms.ModelLiftingPrinciples
  mono : NumberFieldPolynomials_7.dedekind_domain_field_condition_2.s_integer_polynomial_condition

structure ModelLiftingPrinciples : Prop where
  cut : polynomial_elimination_step
  presentation_relation : bounded_polynomial_coordinate_presentation
  local_exponent_sum_sub_correction : field_point_polynomial_reduction
  height : log_height_aeval_le_of_bounded_polynomial
  step : explicit_polynomial_bound
  frames : polynomial_specialization_property
  polynomial_family_2 : polynomial_degree_of_height_and_field_conditions
  avoid : exists_tuple_avoiding_bounded_condition
  nonarchimedean_bound_for_lifted_family : nonarchimedean_bound_2
  cells : polynomial_approximation_cell_partition
  cluster : field_tower_constant_bound
  count : local_abs_value_of_support_and_place_conditions
  analytic_immersion_algebraic_dependence : abs_value_comparison_at_odd_genus_bound
  speed : height_bound_of_model_lifting
  linear : global_abs_value_of_height_bound
  integral : absolute_value_extension_reduction
  eq_of_coefficient_map_eq : place_bound_of_sum_norm_and_extension
  minimal : absolute_value_comparison_19
  core : absolute_value_criterion_1
  all : absolute_value_implication

theorem absolute_value_condition_of_field_bound (k : WittHomogeneityHypotheses) (s : ModelLiftingPrinciples) (witt_transform_of_linear_independent : NumberFieldPolynomials_7.dedekind_domain_field_condition_2.arithmetic_polynomial_condition_107) :
    number_field_abs_value_condition_2 :=
  have polynomial_family_2 := s.polynomial_family_2 k.exists_bihomogeneous_coordinates k.short
      (s.frames s.cut (s.step s.presentation_relation (s.local_exponent_sum_sub_correction k.finite_place_sum_bound) k.mono s.height witt_transform_of_linear_independent))
  have linear := s.linear k.exists_bihomogeneous_coordinates (s.speed k.exists_bihomogeneous_coordinates k.roots.dual k.roots.product k.roots.separation
    k.roots.vector (s.analytic_immersion_algebraic_dependence k.exists_bihomogeneous_coordinates (k.roots.roots k.exists_bihomogeneous_coordinates)))
  s.all (s.core k.discriminant k.generated (s.minimal k.generated_cotangent_of_homogeneous_system linear
    (s.eq_of_coefficient_map_eq k.roots.inertia_action_of_finite_order k.roots.coordinate_factor k.roots.split
    (s.integral k.exists_finsupp_finite_place_exponents k.radical k.roots.inertia_action_of_finite_order k.roots.strict))
        (s.count s.avoid s.cells (s.cluster k.exists_bihomogeneous_coordinates polynomial_family_2 s.nonarchimedean_bound_for_lifted_family))))

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
