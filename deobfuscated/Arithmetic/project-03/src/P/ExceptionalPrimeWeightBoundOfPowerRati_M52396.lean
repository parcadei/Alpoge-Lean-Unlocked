module
public import P.MatrixSplittingConditions_M06465
public import P.FiniteSupportFinitePlaceOrder_M46181

@[expose] public section

noncomputable section

namespace w_arith.quadratic_field_conjugate_height_bound

open NumberField Height IsDedekindDomain Real Module w_arith.IntegralWeierstrassModels_2

def dedekind_local_condition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x : L), field_tuple_condition ρ → specialized_monomial_linear_map ρ x ≠ 0 →
    logHeight₁ x ≤ tuple_local_size ρ x + finrank ℚ L * log 2 ∧
      projective_tuple_height ρ ≤ 3 * (k + 1) * (tuple_local_size ρ x + finrank ℚ L * log 2)

def dedekind_lattice_condition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ z : L)
    (v : HeightOneSpectrum (𝓞 L)), field_tuple_condition ρ → specialized_monomial_linear_map ρ x ≠ 0 → specialized_monomial_linear_map ρ x₀ ≠ 0 →
    z ^ N * specialized_monomial_linear_map ρ x₀ = specialized_monomial_linear_map ρ x → v ∉ coordinate_prime_support ρ → v ∉ exceptional_prime_set_1 ρ x₀ → v ∈ exceptional_prime_set_1 ρ x →
    ∀ m : ℤ, (∀ a, m ≤ finite_place_order v (x - integral_family_over_fraction_field ρ a)⁻¹) →
      ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℤ) ≤
        finite_place_order v (tuple_eval_1 ρ x) - ((k + 3).choose 2 : ℤ) * m

def number_field_prime_condition_62 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x : L)
    (T : Set (HeightOneSpectrum (𝓞 L))) (w : HeightOneSpectrum (𝓞 L) → ℕ), field_tuple_condition ρ → specialized_monomial_linear_map ρ x ≠ 0 →
    (∀ v ∈ T, ∀ m : ℤ, (∀ a, m ≤ finite_place_order v (x - integral_family_over_fraction_field ρ a)⁻¹) →
      (w v : ℤ) ≤ finite_place_order v (tuple_eval_1 ρ x) - ((k + 3).choose 2 : ℤ) * m) →
    ∑ᶠ v ∈ T, (w v : ℝ) * log_residue_norm v ≤
      ((k + 3).choose 2 : ℝ) * tuple_local_size ρ x + ((k + 2).choose 2 : ℝ) * (finrank ℚ L * log 2)

def exceptional_prime_weight_bound_of_power_ratio : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ z : L), field_tuple_condition ρ →
    specialized_monomial_linear_map ρ x ≠ 0 → specialized_monomial_linear_map ρ x₀ ≠ 0 → z ^ N * specialized_monomial_linear_map ρ x₀ = specialized_monomial_linear_map ρ x →
    ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ) * prime_power_weight_bound (exceptional_prime_set_1 ρ x \ (coordinate_prime_support ρ ∪ exceptional_prime_set_1 ρ x₀)) ≤
      ((k + 3).choose 2 : ℝ) * tuple_local_size ρ x + ((k + 2).choose 2 : ℝ) * (finrank ℚ L * log 2)

def dedekind_field_condition_34 : Prop := dedekind_lattice_condition → number_field_prime_condition_62 → exceptional_prime_weight_bound_of_power_ratio

def ideal_extension_condition_5 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (y : L), prime_power_weight_bound {v : HeightOneSpectrum (𝓞 L) | finite_place_order v y ≠ 0} ≤
    2 * logHeight₁ y

def dedekind_number_field_condition_29 : Prop := ideal_norm_estimate_2 → dedekind_ideal_factorization_condition → finite_support_finite_place_order → ideal_extension_condition_5

def ideal_divisibility_condition : Prop :=
  ∀ k : ℕ, ∃ c : ℝ, ∀ (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L) (x x₀ : L), field_tuple_condition ρ →
    specialized_monomial_linear_map ρ x ≠ 0 → specialized_monomial_linear_map ρ x₀ ≠ 0 → logHeight₁ x₀ ≤ logHeight₁ x →
      prime_power_weight_bound (coordinate_prime_support ρ ∪ exceptional_prime_set_1 ρ x₀) ≤ c * (tuple_local_size ρ x + finrank ℚ L)

def arithmetic_ideal_hypothesis : Prop := dedekind_local_condition → ideal_extension_condition_5 → finite_support_finite_place_order → ideal_divisibility_condition

end w_arith.quadratic_field_conjugate_height_bound
