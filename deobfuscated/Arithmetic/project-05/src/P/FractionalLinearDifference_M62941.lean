module
public import P.DiagonalGrowthBound_M77528
public import P.IsDedekindBound_M41487
public import P.PolynomialPairEval_M35514

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField IsDedekindDomain Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1 IntegralPolynomialModules

def complex_lattice_condition (Γ : Set ℂ) : Prop :=
  (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Γ = complex_region_1 a b c) ∨
    ∃ (c : ℂ) (r : ℝ), 0 < r ∧ Γ = Metric.sphere c r

def complex_point_condition_1 (b : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ) : Prop :=
  bounded_tuple_condition b S p ∨ ∃ Γ, complex_lattice_condition Γ ∧ (∃ e : Fin 3 ↪ Fin 20, ∀ k, p (e k) ∈ Γ) ∧
    bounded_tuple_condition b (S \ Γ) p

def fractional_linear_difference {K : Type} [Field K] (α β γ δ z w : K) : K := α * (z * w) + β * z + γ * w + δ

def number_field_degree_bound_12 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (f : ℚ[X]), f.Separable → f.natDegree = 6 → (∀ k, rational_parameter_condition g (f.coeff k)) →
    ∀ x y : ℚ, f.eval x = y ^ 2 → rational_parameter_condition (G g) x

def uniform_polynomial_bound_of_growth : Prop :=
  ∀ G G', Lift G G' → dedekind_uniformity → arithmetic_place_condition_1 → extension_growth_bound_2 G → number_field_degree_bound_12 G'

def admissible_growth_function (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ), complex_set_condition_1 S → 0 ∈ S → 1 ∈ S → ∀ w : Fin 5 → ℂ,
    Function.Injective w → (∀ j, w j ∈ S ∧ (w j).im ≠ 0 ∧ distance_condition g (w j) 0 ∧
      distance_condition g (w j) 1) → ∀ z ∈ S, z.im = 0 → distance_condition (G g) z 0 ∧ distance_condition (G g) z 1

def number_field_ideal_condition_12 : Prop := ∀ G G', Lift G G' → number_field_degree_bound_12 G → admissible_growth_function G'

def rational_distance_bound_transfer (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (u₀ u₁ z o : ℂ), u₀ ≠ u₁ → distance_condition g u₀ u₁ → distance_condition g z u₀ →
    distance_condition g z u₁ → distance_condition g o u₀ → distance_condition g o u₁ → (∃ t : ℚ, dist z o = t) →
      distance_condition (G g) z o

def dedekind_growth_of_lift_1 : Prop := ∀ G G', Lift G G' → rational_distance_bound_transfer G'

def complex_set_line_count_condition (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ), complex_set_condition_1 S → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    relative_counting_condition 2 g (G g) S (complex_region_1 a b c)

def field_height_condition : Prop := ∀ G G', Lift G G' → admissible_growth_function G → complex_set_line_count_condition G'

def complex_circle_counting_spec (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ), complex_set_condition_1 S → ∀ (c : ℂ) (r : ℝ), 0 < r →
    relative_counting_condition 3 g (G g) S (Metric.sphere c r)

def field_degree_condition_4 : Prop :=
  ∀ G G', Lift G G' → rational_distance_bound_transfer G → complex_set_line_count_condition G → complex_circle_counting_spec G'

def log_abs_le_height_of_primitive_tuple : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (x : ι → F),
    Height.logHeight x ≤ ∑ i, Height.logHeight₁ (x i)

open scoped Classical in
def number_field_height_bound_14 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (M : ℕ) (p : Fin M → F)
    (A B : F[X]), M ≤ g → (∀ i, ht (p i) ≤ g) → polynomial_growth_in_rational_combinations g A → polynomial_growth_in_rational_combinations g B →
      (∀ i, polynomial_pair_eval_1 A B (p i) (τ (p i)) = 0) → ∀ z : F,
        (∀ i, ∃ q : ℚ, (z - p i) * τ (z - p i) = (q : F) ^ 2) → z ∉ conjugate_coordinate_set τ p →
          polynomial_pair_eval_1 A B z (τ z) ≠ 0 →
          finite_set_proximity (conjugate_coordinate_set τ p) z ≤ ht z + ht (τ z) +
            ((∑ i, ht (z - p i)) + ht (polynomial_pair_eval_1 A B z (τ z))) / 2 +
              ∑ ρ ∈ conjugate_coordinate_set τ p \ Finset.univ.image p, ht (z - ρ) + G g

def field_discriminant_condition_1 : Prop := ∀ G G', Lift G G' → valuation_condition_on_number_fields_2 → number_field_height_bound_14 G'

def number_field_coordinate_bound_3 (G : ℕ → ℕ) : Prop :=
  ∀ (g n : ℕ) (F : Type) [Field F] [NumberField F] (A B : F[X]), n ≤ g → A.natDegree ≤ n →
    B.natDegree ≤ n → polynomial_growth_in_rational_combinations g A → polynomial_growth_in_rational_combinations g B → ∀ z w : F,
      ht (polynomial_pair_eval_1 A B z w) ≤ ht z + n * ht w + G g

def field_ideal_condition_3 : Prop :=
  ∀ G G', Lift G G' → log_abs_le_height_of_primitive_tuple → number_field_uniformity_hypothesis → number_field_coordinate_bound_3 G'

def field_sequence_bound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], genus_field_condition g F → number_field_growth_condition_3 F G g

def ideal_counting_bound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (T : Set F) (p : Fin 20 → F)
    (A B : F[X]), genus_field_condition g F → automorphism_set_condition_1 τ T → Function.Injective p → (∀ i, p i ∈ T) →
      (∀ i, ht (p i) ≤ g) → A.natDegree ≤ 10 → B.natDegree ≤ 10 → polynomial_growth_in_rational_combinations g A →
      polynomial_growth_in_rational_combinations g B → (∀ i, polynomial_pair_eval_1 A B (p i) (τ (p i)) = 0) →
        ∀ z ∈ T, polynomial_pair_eval_1 A B z (τ z) ≠ 0 → ht z ≤ G g

def dedekind_bound_condition_5 : Prop :=
  ∀ G G', Lift G G' → field_sequence_bound G → number_field_height_bound_14 G → number_field_coordinate_bound_3 G →
    ideal_counting_bound G'

def number_field_embedding_bound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (x y : Fin 20 → F), (∀ i, ht (x i) ≤ g) →
    (∀ i, ht (y i) ≤ g) → ∃ A B : F[X], (A ≠ 0 ∨ B ≠ 0) ∧ A.natDegree ≤ 10 ∧ B.natDegree ≤ 10 ∧
      polynomial_growth_in_rational_combinations (G g) A ∧ polynomial_growth_in_rational_combinations (G g) B ∧ ∀ i, polynomial_pair_eval_1 A B (x i) (y i) = 0

def field_norm_condition : Prop := ∀ G G', Lift G G' → exists_mul_vec_solution_height_bound → number_field_embedding_bound G'

def rational_function_height_lower_bound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (A B : F[X]), polynomial_growth_in_rational_combinations g A →
    polynomial_growth_in_rational_combinations g B → IsCoprime A B → ∀ w : F, A.eval w ≠ 0 →
      (max A.natDegree B.natDegree : ℕ) * ht w ≤ ht (B.eval w / A.eval w) + G g

def dedekind_growth_of_lift_and_prime_weight : Prop :=
  ∀ G G', Lift G G' → number_field_uniformity_hypothesis → prime_weight_growth_condition G → rational_function_height_lower_bound G'

def number_field_point_bound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (T : Set F) (p : Fin 20 → F),
    genus_field_condition g F → automorphism_set_condition_1 τ T → Function.Injective p → (∀ i, p i ∈ T) →
      (∀ i, ht (p i) ≤ g) → (∀ z ∈ T, ht z ≤ G g) ∨ ∃ α β γ δ : F,
        (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) ∧
        (∃ e : Fin 3 ↪ Fin 20, ∀ k, fractional_linear_difference α β γ δ (p (e k)) (τ (p (e k))) = 0) ∧
          ∀ z ∈ T, fractional_linear_difference α β γ δ z (τ z) ≠ 0 → ht z ≤ G g

def field_prime_condition : Prop :=
  ∀ G G', Lift G G' → dedekind_uniformity → number_field_embedding_bound G → ideal_counting_bound G →
    rational_function_height_lower_bound G → is_dedekind_bound G → local_degree_growth_condition G → number_field_point_bound G'

def number_field_parameter_bound_2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (w : ℂ), complex_set_condition_1 S → 0 ∈ S → 1 ∈ S → w ∈ S →
    w.im ≠ 0 → distance_condition g w 0 → distance_condition g w 1 →
      ∃ (F : Type) (_ : Field F) (_ : NumberField F) (τ : F ≃ₐ[ℚ] F) (φ : F →+* ℂ),
        genus_field_condition (G g) F ∧ (∀ x, φ (τ x) = starRingEnd ℂ (φ x)) ∧ S ⊆ Set.range φ ∧
          ∀ x, distance_condition g (φ x) 0 → distance_condition g (φ x) 1 → ht x ≤ G g

def field_ramification_condition : Prop := ∀ G G', Lift G G' → arithmetic_place_condition_1 → number_field_parameter_bound_2 G'

def number_field_boundedness : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (φ : F →+* ℂ),
    (∀ x, φ (τ x) = starRingEnd ℂ (φ x)) → ∀ (b : ℕ) (x y : F), ht x ≤ b → ht y ≤ b →
      (∃ t : ℚ, dist (φ x) (φ y) = t) → distance_condition (3 ^ (2 * b + 1)) (φ x) (φ y)

def field_extension_condition_23 : Prop := arithmetic_place_condition_1 → number_field_boundedness

def fractional_linear_conjugate_zeros_in_lattice : Prop :=
  ∀ α β γ δ u₀ u₁ : ℂ, (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) → u₀ ≠ u₁ →
    fractional_linear_difference α β γ δ u₀ (starRingEnd ℂ u₀) = 0 → fractional_linear_difference α β γ δ u₁ (starRingEnd ℂ u₁) = 0 →
      ∃ Γ, complex_lattice_condition Γ ∧ ∀ u, fractional_linear_difference α β γ δ u (starRingEnd ℂ u) = 0 → u ∈ Γ

def number_field_extension_bound_5 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), complex_set_condition_1 S → bounded_polynomial_configuration g S p →
    p 0 = 0 → p 1 = 1 → (p 2).im ≠ 0 → complex_point_condition_1 (G g) S p

def field_integrality_condition_1 : Prop :=
  ∀ G G', Lift G G' → number_field_boundedness → fractional_linear_conjugate_zeros_in_lattice → number_field_parameter_bound_2 G →
    number_field_point_bound G → number_field_extension_bound_5 G'

def uniform_arithmetic_growth (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), complex_set_condition_1 S → bounded_polynomial_configuration g S p →
    ¬ Collinear ℝ {p 0, p 1, p 2} → complex_point_condition_1 (G g) S p

def field_uniformity_condition : Prop := ∀ G G', Lift G G' → number_field_extension_bound_5 G → uniform_arithmetic_growth G'

def number_field_specialization_bound_1 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), complex_set_condition_1 S → bounded_polynomial_configuration g S p →
    ¬ Collinear ℝ {p 0, p 1, p 2} →
      (∃ Γ, complex_lattice_condition Γ ∧ (S \ Γ).encard ≤ 4) ∨ bounded_tuple_condition (G g) S p

def field_local_condition : Prop :=
  ∀ G G', Lift G G' → rational_distance_bound_transfer G → complex_set_line_count_condition G → complex_circle_counting_spec G →
    uniform_arithmetic_growth G → number_field_specialization_bound_1 G'

def number_field_uniform_bound_3 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), complex_set_condition_1 S → bounded_polynomial_configuration g S p →
    ¬ Collinear ℝ {p 0, p 1, p 2} →
      (∃ Γ, complex_lattice_condition Γ ∧ (S \ Γ).encard ≤ 4 ∧ bounded_tuple_condition (G g) (S \ Γ) p) ∨
        bounded_tuple_condition (G g) S p

def dedekind_valuation_condition : Prop :=
  ∀ G G', Lift G G' → rational_distance_bound_transfer G → complex_set_line_count_condition G → complex_circle_counting_spec G →
    uniform_arithmetic_growth G → number_field_uniform_bound_3 G'

def rational_pairing_obstruction : Prop := ∀ G, number_field_uniform_bound_3 G → polynomial_reduction_bound_condition G

def dedekind_height_condition_43 : Prop :=
  ∀ G, (complex_set_line_count_condition G → planar_set_line_count_condition G) ∧ (complex_circle_counting_spec G → polynomial_height_bound_condition G)

def field_global_condition : Prop :=
  ∀ G, (uniform_arithmetic_growth G → planar_counting_bound G) ∧
    (number_field_specialization_bound_1 G → uniform_coefficient_bound_1 G)

def field_finiteness_condition : Prop := ∀ G G', Lift G G' → uniform_coefficient_bound_1 G → polynomial_bound_condition_5 G'

def number_field_ideal_condition_9 : Prop :=
  ∀ G G', Lift G G' → polynomial_bound_condition_5 G → diagonal_growth_bound_condition G'

def field_effectivity_condition : Prop :=
  ∀ G G', Lift G G' → polynomial_bound_condition_5 G → polynomial_height_bound_condition_2 G'

end Corollaries_1.NumberFieldPolynomials_4
