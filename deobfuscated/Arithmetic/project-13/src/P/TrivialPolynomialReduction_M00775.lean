import P.ExistsUniformModelThreshold_M90124
import P.IntegralPolynomialTests_M18430

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

def TrivialPolynomialReduction {r n : ℕ} (S : Set (RelationTerm (exponent_vector r n))) : Prop :=
  ∀ v ∈ S, ∀ u : RelationTerm (exponent_vector r n), u.1.1 = v.1.1 → u.1.2 ≤ v.1.2 → u ∈ S

def ideal_relation_condition {K : Type} [Field K] {r n : ℕ} (J : Ideal (Pol_101 K (exponent_vector r n)))
    (S : Set (RelationTerm (exponent_vector r n))) : Prop :=
  ∃ R ∈ J, R ≠ 0 ∧ R ∈ supported K S

def weighted_ideal_condition (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}
    (q : Ideal (Pol_101 K (exponent_vector r n))) (θ : ℝ)
    (F : Pol_101 K (exponent_vector r n)) : Prop := ∀ I, finrank_adjoin_le_card_of_galois_labels p 1 I ≤ θ → D p K I F ∈ q

def trivial_reduction_polynomial_relation_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (S : Set (RelationTerm (exponent_vector r n))), TrivialPolynomialReduction S →
    ∀ I, ∀ F ∈ supported K S, D p K I F ∈ supported K S

def polynomial_degree_condition_9 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (S : Set (RelationTerm (exponent_vector r n))), TrivialPolynomialReduction S →
    ∃ τ : Pol_101 K (exponent_vector r n) →ₐ[K] MvPolynomial {v // v ∉ S} (Pol_101 K (exponent_vector r n)),
      WeightedTriangularSubstitution (fun v => p ^ v.1.2) (Function.Embedding.subtype (· ∉ S)) τ ∧
      ∀ Q β, (τ Q).coeff β = D p K (β.mapDomain Subtype.val) Q

def ratio_multiplier_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] (r m : ℕ)
      (S : Set (RelationTerm (exponent_vector r (m + 1))))
    (Q : Pol_101 K (exponent_vector r (m + 1))) (c : ℝ) (γ δ e : ℕ), TrivialPolynomialReduction S → Q ∈ weight_filtration_1 p _ K 1 γ → 0 < δ → δ ≤ γ →
        γ + 1 ≤ e * δ →
    ideal_relation_condition (polynomial_threshold_ideal p c Q) S → ∃ (ρ : ℕ) (R : Pol_101 K (exponent_vector r (m + 1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K S ∧
      R ∈ polynomial_threshold_ideal p (c + δ) Q ^ ρ ∧ R ∈ weight_filtration_1 p _ K 1 (γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * ρ : ℕ)

def weighted_ideal_of_threshold_power : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (q : Ideal (Pol_101 K (exponent_vector r n)))
      (Q R : Pol_101 K (exponent_vector r n))
    (c δ : ℝ) (ρ : ℕ), 0 < ρ → polynomial_threshold_ideal p (c + δ) Q ≤ q → R ∈ polynomial_threshold_ideal p c Q ^ ρ → weighted_ideal_condition p q (ρ * δ) R

def mul_support_weight_bracketing : Prop :=
  ∀ (σ A : Type) [CommRing A] [IsDomain A] (w : σ → ℝ) (F G : MvPolynomial σ A), ∀ a ∈ F.support,
      ∀ b ∈ G.support,
    (∃ c ∈ (F * G).support, weight w c ≤ weight w a + weight w b) ∧
      ∃ c ∈ (F * G).support, weight w a + weight w b ≤ weight w c

def polynomial_dependence_condition_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (q : Ideal (Pol_101 K (exponent_vector r n)))
      (R : Pol_101 K (exponent_vector r n)) (θ : ℝ),
    q.IsPrime → R ≠ 0 → R ∈ weight_filtration_1 p _ K 1 (p * θ) → weighted_ideal_condition p q θ R →
    ∃ F, Irreducible F ∧ F ∣ R ∧ ∀ a ∈ F.support, weighted_ideal_condition p q (finrank_adjoin_le_card_of_galois_labels p 1 a / p) F

def polynomial_evaluation_condition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r n : ℕ)
      (F : Pol_101 K (exponent_vector r n)),
    Irreducible F → ∃ v : RelationTerm (exponent_vector r n), v.1.2 = 0 ∧ D p K (single v 1) F ≠ 0

def trivial_reduction_polynomial_lifting_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r m : ℕ)
    (S : Set (RelationTerm (exponent_vector r (m + 1)))) (y : RelationTerm (exponent_vector r (m + 1))) (Q : Pol_101 K (exponent_vector r (m + 1))) (c : ℝ)
    (γ δ e : ℕ),
    TrivialPolynomialReduction S → y.1.2 ≠ 0 → Q ∈ weight_filtration_1 p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ →
    Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p → ideal_relation_condition (polynomial_threshold_ideal p c Q) S →
        ideal_relation_condition (polynomial_threshold_ideal p (c + 2 * δ) Q) (S \ {y})

def reduction_elimination_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r m : ℕ)
      (Q : Pol_101 K (exponent_vector r (m + 1)))
    (γ δ e : ℕ), Q ≠ 0 → Q ∈ weight_filtration_1 p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ →
        (r * m).factorial * e ^ (r * m) ≤ p →
    ∃ (ρ : ℕ) (R : Pol_101 K (exponent_vector r (m + 1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K {v | v.1.2 = 0} ∧
      R ∈ polynomial_threshold_ideal p ((2 * (r * m) + 1) * δ) Q ^ ρ ∧
          R ∈ weight_filtration_1 p _ K 1 (γ * (r * m).factorial * e ^ (r * m) * ρ : ℕ)

def polynomial_elimination_condition_51 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ) (G : Pol_101 K (exponent_vector r (m + 1)))
      (γ : ℝ), G ≠ 0 →
    G ∈ supported K {v | v.1.2 = 0} → G ∈ weighted_polynomial_subspace p _ K 1 γ →
    ∃ (I : Mat_100 (exponent_vector r (m + 1))) (h : MvPolynomial (Fin r) K) (δ : ℕ), finrank_adjoin_le_card_of_galois_labels p 1 I ≤ r ∧ h ≠ 0 ∧
        h.IsHomogeneous δ ∧
      (δ : ℝ) ≤ γ ∧ disjoint_average_norm_dist_bounds p _ K h = D p K I G

def polynomial_elimination_condition_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m B : ℕ) (θ : ℝ)
      (R : Pol_101 K (exponent_vector 1 (m + 1))), B < p →
    0 ≤ θ → R ∈ supported K {v | v.1.2 = 0} → R ∈ weight_filtration_1 p _ K 1 (B * θ) →
    (∀ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → R ∈ weight_filtration_submodule _ K (integer_witt_lift p K ω) 1 θ) → R = 0

def tower_relation_index {d n : ℕ} (l : Fin d) (v : RelationTerm (exponent_vector 1 n)) : RelationTerm (exponent_vector d n) := ⟨(l, v.1.2), v.2⟩

def trivial_reduction_specialization_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d n : ℕ) (l : Fin d) (b : Mat_100 (exponent_vector d n)),
    (∀ v ∈ b.support, v.1.1 ≠ l) → ∃ c : Pol_101 K (exponent_vector d n) →ₗ[K] Pol_101 K (exponent_vector 1 n),
      (∀ Q I, (c Q).coeff I = Q.coeff (b + Finsupp.mapDomain (tower_relation_index l) I)) ∧
      ∀ (Q : Pol_101 K (exponent_vector d n)) (z : ℤ), c (trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K (Pi.single l z)) Q) =
          trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K fun _ => z) (c Q)

def polynomial_symmetry_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p],
    prime_field_polynomial_condition p K

def ratio_multiplier_criterion : Prop := polynomial_vanishing_condition → polynomial_degree_condition_9 → ratio_multiplier_condition
def polynomial_dependence_of_degree_condition : Prop := mul_support_weight_bracketing → polynomial_dependence_condition_1
def polynomial_lifting_of_relation_hypotheses : Prop := trivial_reduction_polynomial_relation_condition → polynomial_representation_condition → polynomial_power_condition → mul_support_weight_bracketing →
    ratio_multiplier_condition →
  weighted_ideal_of_threshold_power → polynomial_dependence_condition_1 → polynomial_evaluation_condition_2 → trivial_reduction_polynomial_lifting_condition
def elimination_of_ratio_multiplier_and_lifting : Prop := ratio_multiplier_condition → trivial_reduction_polynomial_lifting_condition → reduction_elimination_condition
def degree_condition_one_of_elimination : Prop := reduction_elimination_condition → weighted_ideal_of_threshold_power → polynomial_elimination_condition_4 → polynomial_condition_at_degree 1
def all_degrees_of_specialization_and_degree_one : Prop := trivial_reduction_specialization_condition → polynomial_condition_at_degree 1 → ∀ d, polynomial_condition_at_degree d
def multivariate_polynomial_condition_11 : Prop := (∀ d, polynomial_condition_at_degree d) → bounded_period_expansion four_parameter_polynomial_complexity_bound
def polynomial_symmetry_of_elimination : Prop := reduction_elimination_condition → polynomial_dependence_condition_3 → polynomial_elimination_condition_51 → polynomial_symmetry_condition
def polynomial_action_condition_1 : Prop := polynomial_symmetry_condition → IntegralPolynomialTests
def polynomial_generators_of_integral_tests : Prop := IntegralPolynomialTests → polynomial_generator_condition_2
def reduction_polynomial_generation_condition : Prop := polynomial_generator_condition_2 → finite_family_growth_condition_1 E.ValuationOperatorBounds.dependent_of_analytic_membership E.ValuationOperatorBounds.level_bound polynomial_complexity_bound_9

theorem polynomial_criterion_of_dependence (dep : polynomial_compatibility_condition) (exists_spanning_field_generators : siegel_family_integral_extension_condition) (rem : exists_unique_bounded_remainder)
    (wt : exists_weighted_bounded_remainder)
    (dvd : polynomial_representation_condition) (two : polynomial_power_condition) (mon : polynomial_separation_condition) (det : polynomial_vanishing_of_elimination_and_factors_1)
    (red : index_block_hypothesis_1)
    (ranked_height_criterion : polynomial_interpolation_condition_11) (aev_100 : trivial_reduction_polynomial_relation_condition) (h_arg_9728 : polynomial_degree_condition_9) (pow : ratio_multiplier_criterion)
    (h_loc_24892 : weighted_ideal_of_threshold_power)
    (ext : mul_support_weight_bracketing) (h_arg_12787 : polynomial_dependence_of_degree_condition) (local_test_mul_left : polynomial_evaluation_condition_2) (h_arg_3980 : polynomial_lifting_of_relation_hypotheses)
    (homogeneous_pullback_vanishing : elimination_of_ratio_multiplier_and_lifting)
    (low : polynomial_elimination_condition_51) (mem_span_bounded_kernel_vectors : polynomial_elimination_condition_4) (scaled_matrix_product_expansion : trivial_reduction_specialization_condition) (g₁ : degree_condition_one_of_elimination) (g_of_lefschetz_and_symmetric_operators : all_degrees_of_specialization_and_degree_one)
    (canonical_height_of_finite_fibers : multivariate_polynomial_condition_11)
    (aeval_tower_eq_eval_map : polynomial_symmetry_of_elimination) (el : polynomial_action_condition_1) (cc : polynomial_generators_of_integral_tests) (bounded_weighted_family_estimate : reduction_polynomial_generation_condition) :
    bounded_period_expansion four_parameter_polynomial_complexity_bound ∧ IntegralPolynomialTests ∧ polynomial_generator_condition_2 ∧ finite_family_growth_condition_1 E.ValuationOperatorBounds.dependent_of_analytic_membership E.ValuationOperatorBounds.level_bound polynomial_complexity_bound_9 ∧ ∀ d,
        polynomial_condition_at_degree d :=
  have hp := pow (det rem wt dvd (mon dep exists_spanning_field_generators)) h_arg_9728
  have hz := homogeneous_pullback_vanishing hp (h_arg_3980 aev_100 dvd two ext hp h_loc_24892 (h_arg_12787 ext) local_test_mul_left)
  have he := el (aeval_tower_eq_eval_map hz (ranked_height_criterion (red dep exists_spanning_field_generators)) low)
  ⟨canonical_height_of_finite_fibers (g_of_lefschetz_and_symmetric_operators scaled_matrix_product_expansion (g₁ hz h_loc_24892 mem_span_bounded_kernel_vectors)), he, cc he, bounded_weighted_family_estimate (cc he), g_of_lefschetz_and_symmetric_operators scaled_matrix_product_expansion (g₁ hz h_loc_24892 mem_span_bounded_kernel_vectors)⟩

end w_arith.MultivariatePolynomialCoefficients
