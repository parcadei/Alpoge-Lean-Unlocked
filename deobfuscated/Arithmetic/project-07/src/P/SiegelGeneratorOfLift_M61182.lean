module
public import P.ExceptionalPrimeWeightBoundOfPowerRati_M52396
public import P.MemAndValuationLtOneOfSpecialization_M84898
public import P.LogHeightLeSumOfFirstEqOne_M09773
public import P.NumberRingIdealFactorizationCondition_M07829

@[expose] public section

noncomputable section

namespace w_arith.quadratic_field_conjugate_height_bound

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def dedekind_number_field_condition : Prop :=
  ∀ (m : ℕ) (L : ℕ → Type) [∀ j, Field (L j)] [∀ j, CharZero (L j)] (ρ : ∀ j, Fin m → L j) (U : Ultrafilter ℕ),
    ∃ P₀ : Ideal (MvPolynomial (Fin m) ℚ), P₀.IsPrime ∧ (∀ G, G ∈ P₀ ↔ ∀ᶠ j in U, aeval (ρ j) G = 0) ∧
      ∀ᶠ j in U, ∀ G ∈ P₀, aeval (ρ j) G = 0

def exceptional_grid_density : Prop :=
  ∀ (k n : ℕ) (P₀ : Ideal (MvPolynomial (Fin (k + 1)) ℚ)) (q : MvPolynomial (Fin (k + n + 1)) ℚ), P₀.IsPrime →
    q ∉ Ideal.map (rename (block_relation_term (n := n))) P₀ →
    ∃ (G₀ : MvPolynomial (Fin (k + 1)) ℚ) (D : ℕ), G₀ ∉ P₀ ∧
      ∀ (L : Type) [Field L] [CharZero L] (ρ : Fin (k + 1) → L), (∀ G ∈ P₀, aeval ρ G = 0) → aeval ρ G₀ ≠ 0 →
        ∀ Z : Finset L, D < Z.card → ∃ x : Fin n → L, (∀ i, x i ∈ Z) ∧ aeval (mem_and_valuation_lt_one_of_specialization ρ x) q ≠ 0

def tangent_coordinate_measure_condition : Prop :=
  ∀ (N k e : ℕ) (κ : ℝ), Hyperbolic_1 N (k + 2) → ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ C : ℝ, ∃ C' : ℝ,
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, field_tuple_condition ρ →
      ∀ (x₀ : L) (x : Fin (n + 1) → L), specialized_monomial_linear_map ρ x₀ ≠ 0 →
        (∀ i, specialized_monomial_linear_map ρ (x i) ≠ 0 ∧ (∃ z : L, z ^ N * specialized_monomial_linear_map ρ x₀ = specialized_monomial_linear_map ρ (x i)) ∧
          logHeight₁ x₀ ≤ logHeight₁ (x i) ∧
          log |(discr L : ℝ)| ≤ κ * (logHeight₁ (x i) + projective_tuple_height ρ + e)) →
        ∑ i, tuple_local_size ρ (x i) ≤ prime_power_weight_bound (coordinate_prime_support ρ ∪ ⋃ i, exceptional_prime_set_1 ρ (x i)) +
          ε * logHeight (mem_and_valuation_lt_one_of_specialization ρ x) + log |(discr L : ℝ)| + e * C →
        logHeight₁ (x 0) ≤ C'

def siegel_generator_of_lift : Prop :=
  dedekind_local_condition → exceptional_prime_weight_bound_of_power_ratio → ideal_divisibility_condition → w_arith.V.Bounded_1.log_height_le_sum_of_first_eq_one →
    w_arith.IntegralWeierstrassModels_2.finite_support_finite_place_order → tangent_coordinate_measure_condition

def dedekind_arithmetic_condition_37 : Prop :=
  dedekind_number_field_bound_10 → dedekind_number_field_condition → exceptional_grid_density → tangent_coordinate_measure_condition → w_arith.uniform_boundedness_of_preperiodic_points.dedekind_field_condition →
    ∀ (N k e : ℕ) (κ : ℝ), Hyperbolic_1 N (k + 2) → arithmetic_growth_condition N k e κ

end w_arith.quadratic_field_conjugate_height_bound
