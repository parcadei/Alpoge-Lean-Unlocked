module
public import P.IsDedekindBound_M41487
public import P.RoundedIndexBoundOfNotMem_M57460
public import P.AevalAuxiliaryAtIterate_M46856

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField IsDedekindDomain Module MvPolynomial AbcStatement_1 w_arith.V.EffectiveForm_1 ProjectiveLineMap

section Field

variable {F : Type} [Field F] {d : ℕ}

def bounded_projective_map [NumberField F] (g : ℕ) (f : ProjectiveLineMap F d) : Prop :=
  d ≤ g ∧ ∀ e, genus_condition g (f.form e)

def iterate_polynomial_condition (f : ProjectiveLineMap F d) (β : F) (i : ℕ) (P : Polynomial F) : Prop :=
  P.Monic ∧ P.Separable ∧ P ∣ exists_nonzero_integer_specialization (f.binary_auxiliary_polynomial_1 β i) ∧
    ∀ s < i, IsCoprime P (exists_nonzero_integer_specialization (f.binary_auxiliary_polynomial_1 β s))

end Field

def number_field_parameter_condition_3 (F : Type) [Field F] [NumberField F] (g n₀ : ℕ) : Prop :=
  ∀ (d : ℕ) (f : ProjectiveLineMap F d) (α : Fin 2 → F) (β : F), 2 ≤ d → bounded_projective_map g f → ht β ≤ g →
    α ≠ 0 → ¬ f.exists_zero_pair_determinant α → f.height_parameter_condition_1 β →
      ∀ n ≥ n₀, ∃ v, f.local_pair_congruence α β n v

def eventual_projective_orbit_place_condition (F : Type) [Field F] [NumberField F] (g n₀ : ℕ) : Prop :=
  ∀ (d : ℕ) (f : ProjectiveLineMap F d) (α : Fin 2 → F) (β : F), 2 ≤ d → bounded_projective_map g f → ht β ≤ g →
    α ≠ 0 → ¬ f.exists_zero_pair_determinant α → f.is_admissible_element β →
      ∀ n ≥ n₀, ∃ v, f.local_pair_congruence α β n v ∧ is_maximal_valuation_ratio_error v β (f.theta_bound_of_reduced_periods α n)

def number_field_parameter_bound_spec (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) : Prop :=
  ∀ g, finrank ℚ F ≤ g → number_field_parameter_condition_3 F g (B g)

def number_field_bound_spec_2 (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) : Prop :=
  ∀ g, finrank ℚ F ≤ g → eventual_projective_orbit_place_condition F g (B g)

def uniform_field_parameter_and_growth_bound (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], genus_field_condition g F →
    number_field_parameter_condition_3 F g (B g) ∧ eventual_projective_orbit_place_condition F g (B g)

def eventual_primitive_prime_divisor_bound (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (f : Polynomial ℤ) (α : ℤ), genus_polynomial_condition_1 g f → 2 ≤ f.natDegree →
    (∀ c : ℤ, f ≠ Polynomial.C c * Polynomial.X ^ f.natDegree) →
    (Set.range fun n : ℕ => (fun t => f.eval t)^[n] α).Infinite →
    ∀ n ≥ B g, ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ (fun t => f.eval t)^[n] α ∧
      ∀ m < n, (fun t => f.eval t)^[m] α ≠ 0 → ¬ (p : ℤ) ∣ (fun t => f.eval t)^[m] α

def specialized_growth_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := unimodular_lift_bound_2 (jump_1 (jump_1 (specialize_arithmetic_bound A))) 9

def index_condition_of_homogeneous_specialization : Prop :=
  ∀ (g n : ℕ) (F : Type) [Field F] [NumberField F] (P : MvPolynomial (Fin 2) F),
    P.IsHomogeneous n → genus_condition g P → polynomial_growth_in_rational_combinations g (exists_nonzero_integer_specialization P)

def uniform_atlas_condition (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveLineMap F d), 1 ≤ d →
    bounded_projective_map g f → ∃ q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) F,
      (∀ a, (q a).IsHomogeneous (d - 1) ∧ genus_condition (G g) (q a)) ∧
        ∀ k, ∑ j, q (k, j) * f.form j = X k ^ (d - 1 + d)

def dedekind_degree_condition_2 : Prop :=
  ∀ G G', Lift G G' → index_condition_of_homogeneous_specialization → prime_weight_growth_condition G → uniform_atlas_condition G'

def dedekind_bound_spec_1 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveLineMap F d), 1 ≤ d →
    bounded_projective_map g f → ∀ x : Fin 2 → F, d * pair_height x ≤ pair_height (f.apply x) + G g

def dedekind_integrality_condition_7 : Prop :=
  ∀ G G', Lift G G' → number_field_uniformity_hypothesis → uniform_atlas_condition G → dedekind_bound_spec_1 G'

def field_growth_bound_1 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveLineMap F d) (α : Fin 2 → F),
    finrank ℚ F ≤ g → 2 ≤ d → bounded_projective_map g f → α ≠ 0 → ¬ f.exists_zero_pair_determinant α → ∀ N : ℕ,
      ∑ m ∈ Finset.range N, pair_height (f.theta_bound_of_reduced_periods α m) ≤ pair_height (f.theta_bound_of_reduced_periods α N) + N * G g ∧
        (G g ≤ N → (2 : ℝ) ^ (N - G g) ≤ pair_height (f.theta_bound_of_reduced_periods α N))

def dedekind_ideal_condition_32 : Prop := ∀ G G', Lift G G' → dedekind_bound_spec_1 G → uniform_bounded_height_cardinality_bound G → field_growth_bound_1 G'

def number_field_reduction_condition_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : ℕ → Fin 2 → F) (β : F) (N : ℕ),
    ∃ T : Finset (HeightOneSpectrum (𝓞 F)),
      finite_prime_weight T ≤ ∑ m ∈ Finset.range N, pair_height (x m) + N * (ht β + 1) ∧
        ∀ v ∉ T, ∀ m < N, x m 0 ≠ β * x m 1 → ¬ ideal_relation_condition v β (x m)

def dedekind_bound_exists : Prop :=
  ∀ (P : Type) (Φ : P → P) (β : P), Function.Surjective Φ →
    (∀ y₁ y₂ y₃, FinitePredicates.point_condition Φ y₁ → FinitePredicates.point_condition Φ y₂ →
      FinitePredicates.point_condition Φ y₃ → y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ → False) →
    (∃ γ, Φ^[2] γ = β ∧ γ ≠ β) → ∀ D : ℕ, ∃ i ≤ D + 4, ∃ S : Finset P,
      (∀ p ∈ S, FinitePredicates.index_admissible_1 Φ β i p) ∧ D ≤ S.card

def exists_bounded_iterate_high_degree_polynomial : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveLineMap F d) (β : F), 2 ≤ d →
    f.height_parameter_condition_1 β → ∃ i ≤ 10, ∃ P : Polynomial F, 5 ≤ P.natDegree ∧ iterate_polynomial_condition f β i P

def dedekind_integrality_condition_31 : Prop := dedekind_bound_exists → exists_bounded_iterate_high_degree_polynomial

def number_field_local_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveLineMap F d) (β : F), 2 ≤ d →
    f.is_admissible_element β → ∀ i : ℕ, ∃ x : Fin 2 → AlgebraicClosure F, x ≠ 0 ∧
      f.conjugate_pair_condition β i x ∧ ∀ s < i, aeval x (f.binary_auxiliary_polynomial_1 β s) ≠ 0

def exists_bounded_iterate_algebraic_set : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveLineMap F d) (β : F), 2 ≤ d →
    f.is_admissible_element β → ∃ i ≤ 8 * d + 12, ∃ s : Finset (AlgebraicClosure F),
      8 ≤ s.card ∧ ∀ a ∈ s, f.algebraic_element_condition β i a

def number_field_integral_condition_5 : Prop := number_field_local_condition → exists_bounded_iterate_algebraic_set

def iterate_polynomial_coprime_factorization : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveLineMap F d) (β : F) (i : ℕ)
    (s : Finset (AlgebraicClosure F)), s.Nonempty → (∀ a ∈ s, f.algebraic_element_condition β i a) →
      ∃ P Q : Polynomial F, s.card ≤ P.natDegree ∧ iterate_polynomial_condition f β i P ∧
        exists_nonzero_integer_specialization (f.binary_auxiliary_polynomial_1 β i) = P * Q ∧ IsCoprime P Q

def binary_auxiliary_specialization_ne_zero : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (f : ProjectiveLineMap F d) (β : F) (i : ℕ), 1 ≤ d →
    exists_nonzero_integer_specialization (f.binary_auxiliary_polynomial_1 β i) ≠ 0

def projective_growth_condition (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveLineMap F d) (β : F) (i : ℕ),
    bounded_projective_map g f → ht β ≤ g → i ≤ g →
      polynomial_growth_in_rational_combinations (G g) (exists_nonzero_integer_specialization (f.binary_auxiliary_polynomial_1 β i)) ∧ polynomial_growth_in_rational_combinations (G g) (exists_nonzero_integer_specialization (f.iterate_forms i 1))

def dedekind_field_condition_27 : Prop :=
  ∀ G G', theta_locus_at 1 G G' → index_condition_of_homogeneous_specialization → prime_growth_condition G → projective_growth_condition G'

def integral_growth_bound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveLineMap F d) (β : F) (i : ℕ)
    (P : Polynomial F), 1 ≤ d → bounded_projective_map g f → ht β ≤ g → i ≤ g → iterate_polynomial_condition f β i P →
      polynomial_growth_in_rational_combinations (G g) P ∧ ∃ S : Finset (HeightOneSpectrum (𝓞 F)), finite_prime_weight S ≤ G g ∧
        ∀ v ∉ S, ∀ a : F, v.valuation F a ≤ 1 → v.valuation F (P.eval a) < 1 →
          ideal_relation_condition v β (f.apply^[i] ![a, 1]) ∧ ∀ s < i, ¬ ideal_relation_condition v β (f.apply^[s] ![a, 1])

def dedekind_norm_condition_5 : Prop :=
  ∀ G G', Lift G G' → valuation_condition_on_number_fields_2 → binary_auxiliary_specialization_ne_zero → projective_growth_condition G → is_dedekind_bound G →
    bounded_polynomial_bezout_coefficients G → local_degree_growth_condition G → integral_growth_bound G'

def dedekind_growth_bound_spec (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveLineMap F d) (β : F) (i : ℕ)
    (P Q : Polynomial F), 1 ≤ d → bounded_projective_map g f → ht β ≤ g → i ≤ g → P.Monic →
      exists_nonzero_integer_specialization (f.binary_auxiliary_polynomial_1 β i) = P * Q → IsCoprime P Q →
      ∃ S : Finset (HeightOneSpectrum (𝓞 F)), finite_prime_weight S ≤ G g ∧
        ∀ v ∉ S, ∀ a : F, v.valuation F a ≤ 1 → v.valuation F (P.eval a) < 1 →
          (∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)) →
            is_maximal_valuation_ratio_error v β (f.apply^[i] ![a, 1])

def dedekind_prime_condition_18 : Prop :=
  ∀ G G', Lift G G' → valuation_condition_on_number_fields_2 → binary_auxiliary_specialization_ne_zero → projective_growth_condition G → is_dedekind_bound G →
    bounded_polynomial_bezout_coefficients G → local_degree_growth_condition G → dedekind_growth_bound_spec G'

def number_field_growth_threshold (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (P : Polynomial F), g₀ ≤ g → polynomial_growth_in_rational_combinations g P → P.Separable → ∀ x : F,
    P.eval x ≠ 0 → ((P.natDegree : ℝ) - 3) * ht x ≤ polynomial_complexity P x + G g ∧
      ((P.natDegree : ℝ) - 6) * ht x ≤ polynomial_value_height P x + G g

def dedekind_factorization_condition_4 : Prop :=
  ∀ G G', Lift G G' → uniform_global_condition → ∀ (F : Type) [Field F] [NumberField F] (g₀ : ℕ),
    field_bound_from F G g₀ → number_field_growth_threshold F G' g₀

def dedekind_class_condition : Prop :=
  ∀ G G', Lift G G' → dedekind_uniformity → number_field_reduction_condition_3 → exists_bounded_iterate_high_degree_polynomial → field_growth_bound_1 G →
    integral_growth_bound G → ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
      number_field_growth_threshold F G g → number_field_parameter_condition_3 F g (G' g)

def dedekind_extension_condition_49 : Prop :=
  ∀ G G', Lift G G' → dedekind_uniformity → number_field_reduction_condition_3 → exists_bounded_iterate_algebraic_set → iterate_polynomial_coprime_factorization →
    field_growth_bound_1 G → integral_growth_bound G → dedekind_growth_bound_spec G →
      ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
        number_field_growth_threshold F G g → eventual_projective_orbit_place_condition F g (G' g)

def number_field_specialization_condition_3 : Prop :=
  ∀ B, arithmetic_place_condition_1 → number_field_parameter_bound_spec ℚ B → eventual_primitive_prime_divisor_bound B

end Corollaries_1.NumberFieldPolynomials_4
