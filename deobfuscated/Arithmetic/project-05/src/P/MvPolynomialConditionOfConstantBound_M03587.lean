module
public import P.DiagonalBound_M89310
public import P.BoundedProjectiveMap_M62262
public import P.DiagonalGrowthBound_M77528
public import P.MultivariateSpecializationCondition_M69445

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open IntegralPolynomialModules

theorem mv_polynomial_condition_of_constant_bound {M : ℕ} (h : uniform_integer_condition M) : buchi_integer_squares_conjecture := ⟨M, h⟩

theorem integer_ring_condition_of_bound {M : ℕ → ℕ} (h : field_polynomial_bound_condition_2 M) : uniform_nonpowerful_value_condition :=
  fun r hr => ⟨M r, h r hr⟩

theorem mv_polynomial_bound_of_polynomial_bound {M : ℕ → ℕ} (h : diagonal_bound_condition M) : monic_power_values_force_shifted_power :=
  fun r hr => ⟨M r, h r hr⟩

theorem dedekind_condition_of_polynomial_bound {M : ℕ → ℕ} (h : auxiliary_polynomial_bound_condition M) : intermediate_field_valuation_extension_condition.uniform_nonsquare_value_of_separable :=
  fun r hr => ⟨M r, h r hr⟩

theorem mv_polynomial_condition_of_polynomial_bound {M : ℕ → ℕ} (h : nonsquare_polynomial_test_bound M) :
    intermediate_field_valuation_extension_condition.multivariate_specialization_condition :=
  fun r => ⟨M r, fun f hf hr => h r f hf hr⟩

theorem dedekind_condition_of_fixed_bound {M : ℕ} (h : fixed_number_field_bound M) :
    intermediate_field_valuation_extension_condition.ideal_density_condition := ⟨M, h⟩

def number_field_extension_property_9 : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ),
    (number_field_parameter_bound_spec F B → field_prime_bound F) ∧
      (number_field_bound_spec_2 F B → number_field_arithmetic_condition_4 F)) ∧
    ∀ B, eventual_primitive_prime_divisor_bound B → uniform_field_prime_bound

def number_field_degree_condition_22 : Prop :=
  ∀ B, (planar_set_line_count_condition B → local_sieve_condition) ∧ (polynomial_height_bound_condition B → ideal_sieve_condition)

def number_field_height_condition_7 : Prop :=
  ∀ B, (polynomial_bound_condition_5 B → line_or_circle_with_at_most_four_exceptions) ∧ (diagonal_growth_bound_condition B → rational_distance_set_algebraicity)

theorem finite_condition_of_bound {B : ℕ → ℕ} (h : polynomial_reduction_bound_condition B) :
    uniform_coefficient_bound_1 B :=
  fun g S p hp => (h g S p hp).imp_left fun ⟨Γ, h₁, h₂, _⟩ => ⟨Γ, h₁, h₂⟩

def number_field_uniform_bound : Prop :=
  ∀ B, (uniform_coefficient_bound_1 B → line_or_circle_with_at_most_four_exceptions) ∧ (polynomial_height_bound_condition_2 B → planar_set_not_dense) ∧
    (planar_counting_bound B → large_prime_tail_condition)

def number_field_descent_condition_9 : Prop :=
  (∀ B, (polynomial_complexity_bound_condition B → global_sieve_condition) ∧ (uniform_planar_bound B → rational_distance_locus_polynomial_vanishing)) ∧
    ∀ b, bounded_elimination_condition b → uniform_sieve_condition

end Corollaries_1.NumberFieldPolynomials_4
