module
public import P.SubstMemHomogeneousSubmodule_M13480

@[expose] public section

noncomputable section

namespace w_arith.AmpleCotangent_1.PolynomialHeights

open MvPolynomial

def coordinate_minor_linearity_and_span : Prop :=
  ∀ (K : Type) [Field K] (r n : ℕ) (z : Fin (r + 1) → K) (y : Fin n → Fin (r + 1) → K),
    (∀ p, (coordinate_minor_polynomial_1 z y p).IsHomogeneous 1) ∧
      (augmented_minor z y ≠ 0 → ∀ j, (X j : MvPolynomial (Fin n) K) ∈ Submodule.span K (Set.range (coordinate_minor_polynomial_1 z y)))

def mvpoly_relation : Prop :=
  ∀ (K : Type) [CommRing K] (κ : Type) (n : ℕ) (z : κ → K) (y : Fin n → κ → K) (G : Matrix (Fin n) (Fin n) K)
    (c : Fin n → K) (I : Fin (n + 1) → κ),
    augmented_minor z (fun j => ∑ k, G j k • y k + c j • z) I = G.det * augmented_minor z y I

def homogeneous_span_by_selected_products : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (α π : Type) (ω : α → MvPolynomial (Fin n) K) (l : π → MvPolynomial (Fin n) K)
    (m N₀ : ℕ), 0 < m → (∀ e, (ω e).IsHomogeneous m) → (∀ p, (l p).IsHomogeneous 1) →
    (∀ j, (X j : MvPolynomial (Fin n) K) ∈ Submodule.span K (Set.range l)) →
    (∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous N₀ → q ∈ Ideal.span (Set.range ω)) →
    ∀ (a : ℕ) (q : MvPolynomial (Fin n) K), q.IsHomogeneous (N₀ + a * m) →
      q ∈ Submodule.span K (Set.range fun AB : (Fin a → α) × (Fin N₀ → π) => selected_polynomial_product ω l AB.1 AB.2)

def polynomial_filtration_condition_6 : Prop :=
  ∀ (K : Type) [Field K] (n k : ℕ) (J : Ideal (MvPolynomial (Fin n) K)), 0 < n → (∀ j, X j ^ k ∈ J) →
    ∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous (n * k) → q ∈ J

def multivariate_height_condition_1 : Prop :=
  ∀ (K : Type) [Field K] (n N D : ℕ) (τ : Fin D → Fin n → ℤ), bounded_exponent_condition K τ N →
    ∀ (β : Type) (e : β → MvPolynomial (Fin n) K), (∀ b, (e b).IsHomogeneous N) →
      (∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous N → q ∈ Submodule.span K (Set.range e)) →
      ∃ complexity_select_option : Fin D → β, (polynomial_evaluation_matrix_1 τ (e ∘ complexity_select_option)).det ≠ 0

def multivariate_degree_condition_20 : Prop :=
  ∀ n N : ℕ, ∃ (D : ℕ) (τ : Fin D → Fin n → ℤ), ∀ (K : Type) [Field K] [CharZero K], bounded_exponent_condition K τ N

def multivariate_specialization_condition_1 : Prop :=
  ∀ (K : Type) [Field K] (n N D : ℕ) (τ : Fin D → Fin n → ℤ), bounded_exponent_condition K τ N →
    Module.finrank K (homogeneousSubmodule (Fin n) K N) = D ∧
      ∀ (G : Matrix (Fin n) (Fin n) K) (e : Fin D → MvPolynomial (Fin n) K), (∀ k, (e k).IsHomogeneous N) →
        (polynomial_evaluation_matrix_1 τ fun k => subst G (e k)).det = LinearMap.det (homogeneous_matrix_action G N) * (polynomial_evaluation_matrix_1 τ e).det

def homogeneous_matrix_action_mul : Prop :=
  ∀ (K : Type) [Field K] (n N : ℕ) (G H : Matrix (Fin n) (Fin n) K),
    homogeneous_matrix_action (G * H) N = (homogeneous_matrix_action H N).comp (homogeneous_matrix_action G N)

def multivariate_polynomial_condition_81 : Prop :=
  ∀ (K : Type) [Field K] (n N : ℕ) (d : Fin n → K),
    LinearMap.det (homogeneous_matrix_action (Matrix.diagonal d) N) ^ n =
      (∏ i, d i) ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N))

def polynomial_substitution_condition_32 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (i j : Fin n) (c : K), i ≠ j →
    LinearMap.det (homogeneous_matrix_action (Matrix.transvection i j c) N) = 1

def effective_coset_bound_1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (G : Matrix (Fin n) (Fin n) K),
    LinearMap.det (homogeneous_matrix_action G N) ^ n = G.det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N))

def multivariate_polynomial_hypothesis_11 : Prop := homogeneous_matrix_action_mul → multivariate_polynomial_condition_81 → polynomial_substitution_condition_32 → effective_coset_bound_1

end w_arith.AmpleCotangent_1.PolynomialHeights
