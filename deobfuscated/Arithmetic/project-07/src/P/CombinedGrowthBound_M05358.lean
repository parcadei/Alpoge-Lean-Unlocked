module
public import P.SpecializedPolynomialSystem_M47243
public import P.PrimeMatrixConditionOfSiegelGeometry_M52362

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.FinitePolynomialFamily_1
open MvPolynomial w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel

def polynomial_lattice_bound (K : ℕ → ℕ) : Prop := ∀ n D : ℕ, D ≤ n → ∀ X ≥ (1 : ℝ), ∀ (q : MvPolynomial (Fin 2) ℤ) (h : ℤ)
  (T : Finset (Fin 2 → ℤ)), q.IsHomogeneous D → h ≠ 0 → (∀ a, |(q.coeff a : ℝ)| ≤ X) →
    (¬ ∃ c a b : ℚ, map (Int.castRingHom ℚ) q = C c * (C a * MvPolynomial.X 0 + C b * MvPolynomial.X 1) ^ D) →
    (∀ z ∈ T, (∀ i, |(z i : ℝ)| ≤ X) ∧ eval z q = h) → (T.card : ℝ) ≤ K n * X ^ (1 / (n + 1) : ℝ)

def finite_polynomial_bound_8 (K : ℕ → ℕ) : Prop := ∀ n : ℕ, ∀ X ≥ (1 : ℝ), ∀ (a b : ℤ) (T : Finset (ℚ × ℚ)),
  4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → |(a : ℝ)| ≤ X → |(b : ℝ)| ≤ X →
    (∀ z ∈ T, |(z.1.num : ℝ)| ≤ X ∧ (z.1.den : ℝ) ≤ X ∧ z.2 ^ 2 = z.1 ^ 3 + a * z.1 + b) →
      (T.card : ℝ) ≤ K n * X ^ (1 / (n + 1) : ℝ)

def uniform_polynomial_bound_18 (U : ℕ → ℕ) : Prop := ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℚ K] (P : Polynomial (Polynomial ℚ))
  (t y : K), Corollaries_1.Curves_1.IsCurveFunctionField ℚ K → 2 ≤ Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry ℚ K → Corollaries_1.Curves_1.IntegralProjectiveFamily P t y →
    Corollaries_1.Curves_1.DegreeLe_1 P n → P.IsPrimitive → {p : ℚ × ℚ | P.evalEval p.1 p.2 = 0}.encard ≤ U n

section local_function_bound_1
variable {m : ℕ}

def integer_vector_set_condition (N : ℕ) (S : Finset (Fin m → ℤ)) : Prop := S.card ≤ N

def integer_set_degree_bound (N g : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)) : Prop :=
  ∃ (D : ℕ) (q : MvPolynomial (Fin 2) ℤ) (H : Finset ℤ) (φ : (Fin m → ℤ) → Fin 2 → ℤ), D ≤ N ∧
    q.IsHomogeneous D ∧ (∀ a, |(q.coeff a : ℝ)| ≤ X ^ N) ∧
    (¬ ∃ c a b : ℚ, map (Int.castRingHom ℚ) q = C c * (C a * MvPolynomial.X 0 + C b * MvPolynomial.X 1) ^ D) ∧ 0 ∉ H ∧
    (H.card : ℝ) ≤ N * X ^ (1 / (2 * (g + 1)) : ℝ) ∧
    (∀ x ∈ S, (∀ i, |(φ x i : ℝ)| ≤ X ^ N) ∧ eval (φ x) q ∈ H) ∧ ∀ w, (S.filter fun x => φ x = w).card ≤ N

def integer_set_scale_bound (N : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)) : Prop :=
  ∃ (a b : ℤ) (φ : (Fin m → ℤ) → ℚ × ℚ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 ∧ |(a : ℝ)| ≤ X ^ N ∧ |(b : ℝ)| ≤ X ^ N ∧
    (∀ x ∈ S, |((φ x).1.num : ℝ)| ≤ X ^ N ∧ ((φ x).1.den : ℝ) ≤ X ^ N ∧
      (φ x).2 ^ 2 = (φ x).1 ^ 3 + a * (φ x).1 + b) ∧ ∀ w, (S.filter fun x => φ x = w).card ≤ N

def integer_set_size_bound (N : ℕ) (S : Finset (Fin m → ℤ)) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (P : Polynomial (Polynomial ℚ)) (t y : K) (φ : (Fin m → ℤ) → ℚ × ℚ),
    Corollaries_1.Curves_1.IsCurveFunctionField ℚ K ∧ 2 ≤ Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry ℚ K ∧ Corollaries_1.Curves_1.IntegralProjectiveFamily P t y ∧
    Corollaries_1.Curves_1.DegreeLe_1 P N ∧ P.IsPrimitive ∧ (∀ x ∈ S, P.evalEval (φ x).1 (φ x).2 = 0) ∧
    ∀ w, (S.filter fun x => φ x = w).card ≤ N

end local_function_bound_1

def integer_vector_bound_condition (M : ℕ → ℕ) : Prop := ∀ n m : ℕ, m ≤ n → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ n) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ CoreHypotheses.is_integral_solution I x) →
    ∃ P : Fin (M n) → Finset (Fin m → ℤ), T ⊆ Finset.univ.biUnion P ∧ ∀ j,
      integer_vector_set_condition (M n) (P j) ∨ integer_set_degree_bound (M n) n X (P j) ∨ integer_set_scale_bound (M n) X (P j) ∨ integer_set_size_bound (M n) (P j)

def combined_growth_bound_1 (M K₀ K₁ U : ℕ → ℕ) (n : ℕ) : ℕ :=
  M n * (M n + M n * (M n * K₀ (2 * (n + 1) * M n)) + M n * K₁ ((n + 1) * M n) + M n * U (M n))

def integer_set_card_bound_of_degree_bound : Prop := ∀ (K₀ : ℕ → ℕ) (m N g : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)), polynomial_lattice_bound K₀ →
  1 ≤ X → integer_set_degree_bound N g X S → (S.card : ℝ) ≤ N * (N * K₀ (2 * (g + 1) * N)) * X ^ (1 / (g + 1) : ℝ)

def integer_set_card_bound_of_scale_bound : Prop := ∀ (K₁ : ℕ → ℕ) (m N g : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)), finite_polynomial_bound_8 K₁ →
  1 ≤ X → integer_set_scale_bound N X S → (S.card : ℝ) ≤ N * K₁ ((g + 1) * N) * X ^ (1 / (g + 1) : ℝ)

def integer_set_card_bound_of_size_bound : Prop := ∀ (U : ℕ → ℕ) (m N : ℕ) (S : Finset (Fin m → ℤ)), uniform_polynomial_bound_18 U →
  integer_set_size_bound N S → S.card ≤ N * U N

def multivariate_specialization_property : Prop := ∀ M K₀ K₁ U : ℕ → ℕ, integer_vector_bound_condition M → polynomial_lattice_bound K₀ →
  finite_polynomial_bound_8 K₁ → uniform_polynomial_bound_18 U → CoreHypotheses.nat_sequence_growth_condition (combined_growth_bound_1 M K₀ K₁ U)

def multivariate_evaluation_condition : Prop := ∀ G G', Lift G G' → linear_ideal_degree_growth_condition G → polynomial_lattice_bound G'

def multivariate_specialization_condition_4 : Prop := ∀ G G', Lift G G' → linear_ideal_degree_growth_condition G → finite_polynomial_bound_8 G'

end w_arith.PolynomialMeasure_10.FinitePolynomialFamily_1
