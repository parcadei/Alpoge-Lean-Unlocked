module
public import P.PowFourHalfSizeSubOne_M84298
public import P.EvalReindexRelationTerms_M90144

@[expose] public section

noncomputable section
namespace w_arith.ridout_form_condition.ValuationOperatorBounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def mv_polynomial_lifting_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (S : Type) [CommRing S] [Algebra K S]
    (φ : Pol_101 K (exponent_vector 3 (m + 1)) →ₐ[K] S) (θ : WittVector p K) (e : ℕ),
    WittCoordinateLift.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* S) (witt_coordinate_lift_of_vector_1 p K m θ e) =
      MultivariatePolynomial_2.arithmeticAction_1 (parameter_matrix_2 θ)
        ![WittCoordinateLift.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* S) (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K) 1 ^ e *
            WittCoordinateLift.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* S) (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K) 2,
          WittCoordinateLift.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* S) (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K) 0]

def support_exponent_lower_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (m q : ℕ)
    (θ : Fin q → WittVector p K) (μ₁ μ₂ T : ℕ) (Q : Pol_101 K (exponent_vector 2 (m + 1))),
    MultivariatePolynomial_2.WittAuxiliaryPolynomial (fun v => parameter_matrix_2 (θ v)) m μ₁ μ₂ T (rename (fun v : RelationTerm (exponent_vector 2 (m + 1)) => v.1) Q) →
    ∀ (v : Fin q) (e : ℕ), ¬ p ∣ e → ∀ (I : Mat_100 (exponent_vector 2 (m + 1))) (a : Mat_100 (exponent_vector 3 (m + 1))),
      a ∈ (ev K _ (witt_coordinate_lift_of_vector_1 p K m (θ v) e) (D p K I Q)).support →
      μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * PolynomialIdentities_1.wt p I ≤ a (relation_term_value m)

def adjoint_span_weight_formula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (a : Mat_100 (exponent_vector 2 (m + 1))),
    finrank_adjoin_le_card_of_galois_labels p 1 a = (Finsupp.weight (MultivariatePolynomial_2.vector_weight_1 p) (a.mapDomain fun v : RelationTerm (exponent_vector 2 (m + 1)) => v.1) : ℝ) / (p : ℝ) ^ m

def polynomial_lattice_condition : Prop := ∀ q c m l : ℕ, polynomial_degree_parameters 2 q c m l → polynomial_reconstruction_bound_1 q (c + 2) m l

end w_arith.ridout_form_condition.ValuationOperatorBounds
