module
public import P.DedekindDomainExtensionCondition_M78959
public import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.FixedPairDecomposition
open Polynomial

def is_integral_solution {m : ℕ} (I : Set (MvPolynomial (Fin m) ℚ)) (x : Fin m → ℤ) : Prop :=
  ∃ p : Fin m → ℚ[X], (∃ i, 0 < (p i).natDegree) ∧ (∀ i, (p i).eval 0 = x i) ∧ ∀ F ∈ I, MvPolynomial.aeval p F = 0

def nat_sequence_growth_condition (V : ℕ → ℕ) : Prop := ∀ g m : ℕ, m ≤ g → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ g) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ is_integral_solution I x) →
      (T.card : ℝ) ≤ V g * X ^ (1 / (g + 1) : ℝ)

def weighted_linear_operator (G : ℚ[X][X]) : MvPolynomial (Fin 2) ℚ :=
  G.eval₂ (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

def bivariate_evaluation : Prop := ∀ (S : Type) [CommRing S] [Algebra ℚ S] (G : ℚ[X][X]) (s t : S),
  MvPolynomial.aeval ![s, t] (weighted_linear_operator G) = G.eval₂ (eval₂RingHom (algebraMap ℚ S) s) t

def bivariate_total_degree_bound : Prop := ∀ (G : ℚ[X][X]) (r : ℕ), bivariate_order_condition G r → (weighted_linear_operator G).totalDegree ≤ r

def plane_curve_dimension_bound : Prop := ∀ G : ℚ[X][X], G ≠ 0 →
  ringKrullDim (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {weighted_linear_operator G}) ≤ 1

def polynomial_solutions_constant : Prop := ∀ (G : ℚ[X][X]) (g : ℕ) (p q : ℚ[X]), rational_bivariate_condition G → rational_bivariate_degree_condition G g → 1 ≤ g →
  G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ[X]) p) q = 0 → p.natDegree = 0 ∧ q.natDegree = 0

def polynomial_bound_hypothesis_2 : Prop := ∀ (G : ℚ[X][X]) (r : ℕ) (p q : ℚ[X]), bivariate_order_condition G r →
  bivariate_order_bound G r → G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ[X]) p) q = 0 → p.natDegree = 0 ∧ q.natDegree = 0

def polynomial_degree_growth_1 (V : ℕ → ℕ) : Prop := ∀ (r g : ℕ), r ≤ g → 2 ≤ g → ∀ (G : ℚ[X][X]) (a b : ℤ) (N : ℝ),
  rational_bivariate_condition G → bivariate_order_condition G r → (∃ e, 1 ≤ e ∧ rational_bivariate_degree_condition G e) → 1 ≤ N →
    ((bounded_integer_pairs G a b N).ncard : ℝ) ≤ V g * N ^ (1 / (g + 1) : ℝ)

def polynomial_growth_condition_44 (V : ℕ → ℕ) : Prop := ∀ (r g : ℕ), r ≤ g → 2 ≤ g → ∀ (G : ℚ[X][X]) (X : ℝ), G ≠ 0 →
  bivariate_order_condition G r → bivariate_order_bound G r → 1 ≤ X → ((bounded_integer_locus G X).ncard : ℝ) ≤ V g * X ^ (1 / (g + 1) : ℝ)

def polynomial_krull_dimension_bound_2 : Prop := ∀ V : ℕ → ℕ, nat_sequence_growth_condition V → eval_eval_shift → polynomial_matrix_estimate_2 → absolute_irreducibility_shift_condition →
  curve_genus_shift_condition → bivariate_evaluation → bivariate_total_degree_bound → plane_curve_dimension_bound → polynomial_solutions_constant → polynomial_degree_growth_1 V

def krull_dimension_condition : Prop := ∀ V : ℕ → ℕ, nat_sequence_growth_condition V → bivariate_evaluation → bivariate_total_degree_bound → plane_curve_dimension_bound →
  polynomial_bound_hypothesis_2 → polynomial_growth_condition_44 V

def binary_polynomial_property : Prop := ∀ V : ℕ → ℕ, polynomial_degree_growth_1 V → polynomial_matrix_hypothesis

def binary_specialization_property : Prop := ∀ V : ℕ → ℕ, polynomial_growth_condition_44 V → matrix_polynomial_condition

def exists_uniform_sharp_mordell_bound : Prop := ∀ m r : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ r) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ is_integral_solution I x) →
      (T.card : ℝ) ≤ C * X ^ ε

def polynomial_family_specialization_condition : Prop := ∀ V : ℕ → ℕ, nat_sequence_growth_condition V → exists_uniform_sharp_mordell_bound

end w_arith.PolynomialMeasure_10.FixedPairDecomposition
