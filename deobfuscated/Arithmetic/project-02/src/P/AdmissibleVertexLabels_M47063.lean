import P.ConstantH_M44363
import P.NumberFieldBound_M28987
import P.DedekindFactorialBound_M57941

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField translated_modular_norm
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

abbrev witt_vector_ring (p : ℕ) [Fact p.Prime] : Type := WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)

def log_residue_norm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ := derivation_finset_prod (Algebra.norm ℤ x) / Module.finrank ℚ F

def integral_polynomial_height_condition {F : Type} [Field F] [NumberField F] {ι : Type} (k Q : ℕ) (J : ℝ) (ρ : MvPolynomial ι (𝓞 F)) : Prop :=
  ρ.totalDegree ≤ k ∧ ∀ a, Q * lie_hom_of_commutator (ρ.coeff a) ≤ J

def weighted_poly_filtration (p : ℕ) [Fact p.Prime] {ι κ : Type} (n k : ℕ) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) : ℕ → Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n) :=
  null (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k
    (fun i => eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ i)) τ γ
    fun j _ => disjoint_average_norm_dist_bounds p _ _ (X (u j)) ^ g j

def witt_polynomial_weight_condition (p : ℕ) [Fact p.Prime] {ι κ : Type} (n s k : ℕ) (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ weighted_poly_filtration p n k ρ u g τ γ s, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) z G = 0

section Calculus
variable (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k Q : ℕ) (J : ℝ)

def integer_admissibility (ok : 𝓞 F → Prop) : Prop :=
  ∀ (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F),
    (∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) → (∀ i, integral_polynomial_height_condition k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ ok (z (u j)) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (log_residue_norm (z (u j)) / J)) →
    M ≠ 0 → log_residue_norm M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* witt_vector_ring p), IsUnit (σ M) ∧ k < p ∧
      witt_polynomial_weight_condition p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ

def arithmetic_polynomial_bound_condition_1 : Prop := integer_admissibility F ι κ n s k Q J fun u => u ≠ 0

def house_le_three_mul_embedding_norm_condition : Prop := integer_admissibility F ι κ n s k Q J fun u => ∀ φ : F →+* ℂ, house (u : F) ≤ 3 * ‖φ u‖

def exists_witt_specialization_at_large_prime : Prop :=
  ∀ (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ log_residue_norm (w j) ≤ J / 4 ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (log_residue_norm (w j) / J)) →
    M ≠ 0 → log_residue_norm M ≤ k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)),
      (∀ l, e l * Real.log q ≤ τ l * J ∧ Q * (lie_hom_of_commutator (y l) - e l * Real.log q) ≤ J) →
      (∀ i, integral_polynomial_height_condition k Q J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
      (∀ j < s, y (pl j) = w j) →
      ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* witt_vector_ring p), p ≠ q ∧ IsUnit (σ M) ∧ k < p ∧
        ∀ z : ι → witt_vector_ring p, (∀ l, (q : witt_vector_ring p) ^ e l * z l = σ (y l)) →
          witt_polynomial_weight_condition p n s k z (fun i => MvPolynomial.map σ (ρ i)) pl g τ γ
end Calculus

def uniform_number_field_predicate_bound (P : ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ], ℕ → ℕ → ℕ → ℕ → ℝ → Prop)
    (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (J : ℝ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k → recursive_complexity_bound (B k) F ≤ J → P F ι κ n s k (B k) J

def polynomial_height_bound_5 (B : ℕ → ℕ) : Prop := uniform_number_field_predicate_bound (fun F _ _ ι κ _ _ => arithmetic_polynomial_bound_condition_1 F ι κ) B
def polynomial_degree_bound_condition (B : ℕ → ℕ) : Prop := uniform_number_field_predicate_bound (fun F _ _ ι κ _ _ => house_le_three_mul_embedding_norm_condition F ι κ) B
def polynomial_height_bound_condition_1 (B : ℕ → ℕ) : Prop := uniform_number_field_predicate_bound (fun F _ _ ι κ _ _ => exists_witt_specialization_at_large_prime F ι κ) B

section Mirror
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → witt_vector_ring p)
def constraint_submodule : SevenIndexConstraint ι V → Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (height_parameter_space p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N)
  | .t z T θ => exists_bounded_integral_polynomial p dep _ N (weight_filtration_submodule dep _ (y z) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ * N))
  | .c ω γ => exists_bounded_integral_polynomial p dep _ N (weight_filtration p dep _ (fun l => (ω l : ℝ)) (γ * N))
def lattice_pair_comparison (x x' : BoundedLatticePairs (SevenIndexConstraint ι V)) : ℝ :=
  subspace_distance_3 (x.eval (constraint_submodule p dep N y)) (x'.eval (constraint_submodule p dep N y)) /
    Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (height_parameter_space p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N)
end Mirror

section Machine
variable {F : Type} [Field F] [NumberField F] (T : FiniteVariableData)

structure AdmissibleVertexLabels (Q : ℕ) (J : ℝ) (q : ℕ) (M : 𝓞 F) (y : T.V → T.ι → 𝓞 F) (e : T.V → T.ι → ℕ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, e v l * Real.log q ≤ (T.τ l - 1 / T.k) * J ∧ Q * (lie_hom_of_commutator (y v l) - e v l * Real.log q) ≤ J
  small : ∀ v ∈ T.small, e v = 0
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  height_data_reindex : ∀ r ∈ T.rules, ∀ f ∈ r.pl, y r.z f.ϖ ∣ M ∧ 2 * log_residue_norm (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J
  flat : number_field_bound_1 T.n F ≤ J ∧ (∀ l, number_field_bound_1 T.n F ≤ T.τ l * J) ∧ (∀ v l, ring_element_condition_1 T.n (y v l)) ∧
    ∀ v ∈ T.small, ∀ l, ∃ c : ℤ, y v l = c

variable (F) in
def number_field_parameter_bound_1 (Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : 𝓞 F, M ≠ 0 → log_residue_norm M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmissibleVertexLabels T Q J q M y e → ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* witt_vector_ring p) (N : ℝ),
      p ≠ q ∧ IsUnit (σ M) ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      ∀ y' : T.V → T.ι → witt_vector_ring p,
        (∀ v l, (q : witt_vector_ring p) ^ e v l * y' v l = (WittVector.frobenius)^[T.n - T.dep l] (σ (y v l))) →
        E.lattice_length_condition T (lattice_pair_comparison p T.dep N y') (fun v l => log_residue_norm (y v l) / J) (1 / T.k)
end Machine

def finite_variable_condition (T : FiniteVariableData) : Prop := ∀ r ∈ T.rules, r.pl.length ≤ 1

def parameter_bound_of_recursive_complexity (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : FiniteVariableData) (J : ℝ), T.AdmissibleHeightParameters → finite_variable_condition T → (∀ l, T.τ l ≤ 1) →
    recursive_complexity_bound (B T.k) F ≤ J → number_field_parameter_bound_1 F T (B T.k) J

def number_field_coefficient_condition_5 : Prop := ∀ B : ℕ → ℕ, parameter_bound_of_recursive_complexity B → polynomial_height_bound_condition_1 (E.constantC_1 B)
def arithmetic_polynomial_condition_15 : Prop := ∀ B : ℕ → ℕ, polynomial_height_bound_condition_1 B → polynomial_degree_bound_condition (E.constantH_1 B)
end w_arith.AllDegreesForm_1

namespace w_arith.AllDegreesForm_1
def degree_bound_of_function (B : ℕ → ℕ) (k : ℕ) : ℕ := 100 * k ^ 2 * (B (8 * k ^ 2) + 1)
def polynomial_height_bound_of_degree_bound : Prop := ∀ B : ℕ → ℕ, polynomial_degree_bound_condition B → polynomial_height_bound_5 (degree_bound_of_function B)

theorem auxiliary_polynomial_degree_bound {B : ℕ → ℕ} (hM : parameter_bound_of_recursive_complexity B) (h₁ : number_field_coefficient_condition_5) (h₂ : arithmetic_polynomial_condition_15) (h₃ : polynomial_height_bound_of_degree_bound) :
    polynomial_height_bound_5 (degree_bound_of_function (E.constantH_1 (E.constantC_1 B))) := h₃ _ (h₂ _ (h₁ _ hM))
end w_arith.AllDegreesForm_1
