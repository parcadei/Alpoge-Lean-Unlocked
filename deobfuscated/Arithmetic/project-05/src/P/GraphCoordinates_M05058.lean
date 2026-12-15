module
public import P.VanishingOfOppositeLinearForms_M23309
public import P.Data_M97282
public import P.RealPolynomialExponentCondition_M64819

@[expose] public section

namespace w_arith.Roth_1

def degree_growth_bound_6 (δ n : ℕ) : ℕ := (3 * δ + 4) * (n + 1)
def degree_dimension_bound (δ n : ℕ) : ℕ := (δ + degree_growth_bound_6 δ n + 2) ^ 8
def polynomial_degree_budget (B : ℕ → ℕ) (_a _b δ n : ℕ) : ℕ := B (degree_dimension_bound δ n) + 1
def polynomial_coefficient_budget (B : ℕ → ℕ) (_a _b δ n : ℕ) : ℕ := B (degree_dimension_bound δ n) + 1
def initial_degree_bound (C0 : ℕ → ℕ → ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := C0 1 1 d n + 4 * d * (n + 1) + 4
def secondary_degree_bound (C1 : ℕ → ℕ → ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := C1 1 1 d n + 4 * (d + 1) * (n + 1)
def combined_polynomial_bound_2 (C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ (C0 2 3 6 n + 2 * C1 2 3 6 n)

end w_arith.Roth_1

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def lift_binary_equation (Φ : MvPolynomial (Fin 2) ℤ) : Unit → MvPolynomial (Fin 3) ℤ :=
  fun _ => X 2 - rename (Fin.castSucc : Fin 2 → Fin 3) Φ

def signed_trivariate_family (i : Fin 2) (σ : ℤ) : ℕ → Unit → MvPolynomial (Fin 3) ℤ := fun _ _ => C σ * X (Fin.castSucc i)

def graph_coordinates (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : Fin 3 → ℤ := ![x, y, exists_partial_specialization_lift Φ x y]

def padic_approximation_condition (p : ℕ) [Fact p.Prime] (k K : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (i : Fin 2) (σ x y : ℤ)
    (τ : Fin 3 → ℝ) (γ : ℝ) : Prop :=
  ∃ F ∈ null p (PrimeLocalAnalysis.padic_matrix_set_transform p) 2 k (fun j => aeval (exists_universal_support_polynomial p (fun _ : Fin 3 => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (lift_binary_equation Φ j)) τ
      (fun _ => γ) (fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (signed_trivariate_family i σ j f)) ^ K) 1,
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin 3 => 2) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (graph_coordinates Φ x y)) F ≠ 0

def degree_exponent_condition (a b δ k K : ℕ) (e μ : ℝ) : Prop :=
  ∀ Φ : MvPolynomial (Fin 2) ℤ, Data_1 a b δ Φ → ∃ D : ℤ, D ≠ 0 ∧ derivation_finset_prod D ≤ k * (1 + Real.log (CompatibleTorsionAction Φ)) ∧
    ∀ (i : Fin 2) (σ x y : ℤ), (σ = 1 ∨ σ = -1) → x ≠ 0 → y ≠ 0 → exists_partial_specialization_lift Φ x y ≠ 0 →
    ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * exists_partial_specialization_lift Φ x y * D →
    ∀ (s : ℝ) (τ : Fin 3 → ℝ), 0 ≤ s → 0 ≤ τ 0 → τ 0 ≤ a * s → 0 ≤ τ 1 → τ 1 ≤ b * s → 0 ≤ τ 2 →
      τ 2 ≤ δ * s → padic_approximation_condition p k K Φ i σ x y τ (s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ)

def polynomial_size_condition_1 (a b δ n k K : ℕ) (e μ : ℝ) : Prop :=
  3 ≤ k ∧ δ ≤ k ∧ K ≤ k ∧ 0 < μ ∧ (δ : ℝ) * μ ≤ a * K + e ∧
    e + 4 * ((max δ b : ℕ) : ℝ) / k ≤ μ * (derivation_compatibility_transform a b δ + 1 / ((n : ℝ) + 1))

def size_and_degree_parameter_existence : Prop :=
  ∀ a b δ n : ℕ, 0 < a → a ≤ b → a + b < δ → 1 / ((n : ℝ) + 1) ≤ δ - derivation_compatibility_transform a b δ →
    ∃ (K : ℕ) (e μ : ℝ), polynomial_size_condition_1 a b δ n (degree_dimension_bound δ n) K e μ ∧ degree_exponent_condition a b δ (degree_dimension_bound δ n) K e μ

def polynomial_filtration_property_1 : Prop :=
  ∀ (a b δ n k K J₀ Q : ℕ) (e μ : ℝ), 0 < a → a ≤ b → a + b < δ → polynomial_size_condition_1 a b δ n k K e μ →
    degree_exponent_condition a b δ k K e μ → DifferentialHypotheses (Fin 3) Unit Unit 2 1 k J₀ Q →
    ∀ Φ : MvPolynomial (Fin 2) ℤ, Data_1 a b δ Φ → derivation_scalar_integrality a b δ (1 / ((n : ℝ) + 1)) (J₀ + 1) (Q + 1) Φ

def multivariate_polynomial_condition_5 : Prop := derivation_scalar_integrality_criterion → weighted_polynomial_hypothesis
def uniform_polynomial_estimate_of_weighted : Prop := weighted_polynomial_hypothesis → uniform_polynomial_estimate
def polynomial_coefficient_condition_17 : Prop := derivation_scalar_integrality_criterion → weighted_polynomial_conclusion
def polynomial_growth_condition_15 : Prop :=
  ∀ β first_variable_not_mem_ideal : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → real_pair_condition β first_variable_not_mem_ideal → weighted_exponent_condition β first_variable_not_mem_ideal ∧ real_polynomial_exponent_condition β first_variable_not_mem_ideal
def mv_polynomial_reduction_condition : Prop := ∀ C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ, paired_bound_condition C0 C1 → bivariate_bounds_condition (initial_degree_bound C0) (secondary_degree_bound C1)
def polynomial_lifting_condition_17 : Prop := ∀ C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ, paired_bound_condition C0 C1 → univariate_bound_condition (combined_polynomial_bound_2 C0 C1)

end w_arith.Roth_1
