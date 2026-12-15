module
public import P.SequenceBound_M61491
public import P.EvalSectionAtPoint_M88671

@[expose] public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

open NumberField Module Polynomial
open Corollaries_1.Curves_1 Corollaries_1.DedekindExtensions_1

def finite_norm_condition : Prop :=
  ∀ (K : Type) [Field K] (G : K[X][X]),
    (∀ n, DegreeLe_1 G n ↔ G.natDegree ≤ n ∧ (Bivariate.swap G).natDegree ≤ n) ∧
      Bivariate.swap (Bivariate.swap G) = G ∧
      (Irreducible G → Irreducible (Bivariate.swap G)) ∧
      ∀ x y : K, (Bivariate.swap G).evalEval x y = G.evalEval y x

def multivariate_height_estimate_1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (P : MvPolynomial (Fin 2) ℤ) (n : ℕ), P ≠ 0 →
    (∀ i, P.degreeOf i ≤ n) → ∃ G : K[X][X], G ≠ 0 ∧ DegreeLe_1 G n ∧
      ∀ x y : K, G.evalEval x y = MvPolynomial.aeval ![x, y] P

def multivariate_extension_condition : Prop :=
  ∀ (K : Type) [Field K] (Z : Set (K × K)) (n N : ℕ),
    (∀ Q : K[X][X], Irreducible Q → DegreeLe_1 Q n →
      {p ∈ Z | Q.evalEval p.1 p.2 = 0}.encard ≤ N) →
    ∀ G : K[X][X], G ≠ 0 → DegreeLe_1 G n →
      {p ∈ Z | G.evalEval p.1 p.2 = 0}.encard ≤ (2 * n * N : ℕ)

def multivariate_height_condition_6 : Prop := finite_norm_condition → multivariate_extension_condition

def extension_growth_bound_1 (B N : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K), finrank ℚ K = 2 →
    automorphism_set_condition_2 σ S → bounded_galois_orbit σ S B → S.encard ≤ N

def intermediate_field_generator_condition_1 : Prop :=
  cross_ratio_injectivity_and_orbit_preservation → finite_norm_condition → multivariate_height_estimate_1 → multivariate_extension_condition → ∀ B n N N' : ℕ, extension_iteration_condition B n N →
    iterate_growth_condition_1 n 2 N' → extension_growth_bound_1 B (N + 2 * n * (B + N') + 1)

def squarefree_sextic_solution_card_bound (B : ℕ) : Prop :=
  ∀ f : ℚ[X], f.natDegree = 6 → Squarefree f → (polynomial_solution_set 2 f).encard ≤ B

def multivariate_size_bound (B : ℕ) : Prop :=
  ∀ S : Set ℂ, complex_set_condition_1 S → 0 ∈ S → 1 ∈ S → B < {z ∈ S | z.im = 0}.encard →
    {z ∈ S | z.im ≠ 0}.encard ≤ 4

def multivariate_number_field_condition_1 : Prop := ∀ B : ℕ, squarefree_sextic_solution_card_bound B → multivariate_size_bound B

def bounded_polynomial_property (B : ℕ) : Prop :=
  ∀ S T : Set ℂ, complex_set_condition_1 S → T ⊆ S → B < T.encard → Collinear ℝ T →
    ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ Collinear ℝ T'

def multivariate_degree_condition_19 : Prop := ∀ B : ℕ, multivariate_size_bound B → bounded_polynomial_property (B + 1)

def number_field_polynomial_bound_11 (B : ℕ) : Prop :=
  ∀ S T : Set ℂ, complex_set_condition_1 S → T ⊆ S → B < T.encard →
    (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T) →
      ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ (Collinear ℝ T' ∨ EuclideanGeometry.Cospherical T')

def multivariate_coefficient_condition_2 : Prop := ∀ B : ℕ, bounded_polynomial_property B → number_field_polynomial_bound_11 (B + 1)

def collinear_or_cospherical_of_affine_norm_eq : Prop :=
  ∀ (α β a b c d : ℂ) (T : Set ℂ), α ≠ 0 → (a, b, c, d) ≠ (0, 0, 0, 0) →
    (∀ z ∈ T, a * (α * z + β) * starRingEnd ℂ (α * z + β) + b * (α * z + β) +
      c * starRingEnd ℂ (α * z + β) + d = 0) → Collinear ℝ T ∨ EuclideanGeometry.Cospherical T

def multivariate_height_condition_5 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K), (∀ x, σ (σ x) = x) →
    (∀ x, σ x = x → ∃ q : ℚ, x = q) → (∃ x, σ x ≠ x) → finrank ℚ K = 2

def multivariate_dimension_bound (N : ℕ) : Prop :=
  ∀ S : Set ℂ, complex_set_condition_1 S → N < S.encard →
    ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def number_field_polynomial_condition_89 : Prop :=
  dedekind_domain_place_condition → number_field_dedekind_domain_condition_2 → multivariate_height_condition_5 → collinear_or_cospherical_of_affine_norm_eq → ∀ B N : ℕ,
    extension_growth_bound_1 B N → number_field_polynomial_bound_11 B → multivariate_dimension_bound (B + N + 1)

def extension_degree_condition_1 (N : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), planar_set_condition_1 S → N < S.encard →
    ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def intermediate_field_embedding_condition_4 : Prop := ∀ N : ℕ, multivariate_dimension_bound N → extension_degree_condition_1 N

def planar_general_position_card_bound (N : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), planar_set_condition_1 S →
    (∀ T ⊆ S, T.encard = 3 → ¬ Collinear ℝ T) →
      (∀ T ⊆ S, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T) → S.encard ≤ N

def intermediate_field_uniformity_condition : Prop :=
  ∀ N : ℕ, extension_degree_condition_1 N → planar_general_position_card_bound (N + 7)

end Corollaries_1.ArithmeticHeights_1
