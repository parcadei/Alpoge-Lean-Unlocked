module
public import P.RationalBivariateDegreeCondition_M50495

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.FixedPairDecomposition
open Polynomial Matrix

def common_rational_zeros_encard_bound : Prop := ∀ (r : ℕ) (G H : ℚ[X][X]), Irreducible G → ¬ G ∣ H → bivariate_order_condition G r →
  bivariate_order_condition H r → {p : ℚ × ℚ | G.evalEval p.1 p.2 = 0 ∧ H.evalEval p.1 p.2 = 0}.encard ≤ (2 * r ^ 3 : ℕ)

def polynomial_matrix_condition_15 : Prop := ∀ (m N : ℕ) (M : Matrix (Fin m) (Fin N) ℤ) (A : ℝ), 1 ≤ A → (∀ i k, |(M i k : ℝ)| ≤ A) →
  (∃ v : Fin N → ℚ, v ≠ 0 ∧ (M.map (Int.cast : ℤ → ℚ)) *ᵥ v = 0) →
    ∃ w : Fin N → ℤ, w ≠ 0 ∧ M *ᵥ w = 0 ∧ ∀ k, |(w k : ℝ)| ≤ (N.factorial : ℝ) * A ^ N

def matrix_degree_bound_2 (r : ℕ) : ℕ := 16 * r ^ 3 + ((r + 1) ^ 2).factorial + 2 * r * (r + 1) ^ 2

def dedekind_domain_extension_condition : Prop := ∀ (r : ℕ) (G : ℚ[X][X]) (X : ℝ), Irreducible G → bivariate_order_condition G r → 1 ≤ X →
  (matrix_degree_bound_2 r : ℝ) < (bounded_integer_locus G X).ncard → ∃ c : ℚ, c ≠ 0 ∧
    rat_bivariate_polynomial_size_condition (C (C c) * G) (matrix_degree_bound_2 r * (X + 1) ^ matrix_degree_bound_2 r)

def matrix_polynomial_bound : Prop := ∀ G : ℚ[X][X], Irreducible G → 0 < G.natDegree →
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (t y : K), Corollaries_1.Curves_1.IntegralProjectiveFamily G t y

def polynomial_matrix_rank_bound : Prop := ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K),
  rational_bivariate_condition G → Corollaries_1.Curves_1.IntegralProjectiveFamily G t y → ∀ x : K, IsAlgebraic ℚ x → ∃ c : ℚ, algebraMap ℚ K c = x

def polynomial_matrix_kernel_condition : Prop := ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K),
  Corollaries_1.Curves_1.IntegralProjectiveFamily G t y → (∀ x : K, IsAlgebraic ℚ x → ∃ c : ℚ, algebraMap ℚ K c = x) →
    Corollaries_1.Curves_1.IsCurveFunctionField ℚ K

def bivariate_irreducibility_criterion : Prop := ∀ G : ℚ[X][X], rational_bivariate_condition G → Irreducible G

def polynomial_matrix_condition_9 : Prop := ∀ r : ℕ, ∃ B : ℕ, ∀ G : ℚ[X][X], Irreducible G → bivariate_order_condition G r →
  (∃ g, 2 ≤ g ∧ rational_bivariate_degree_condition G g) → {p : ℤ × ℤ | G.evalEval (p.1 : ℚ) (p.2 : ℚ) = 0}.encard ≤ B

def polynomial_matrix_determinant_bound : Prop := ∀ (r : ℕ) (A δ : ℝ), 0 < δ → ∃ J₀ : ℝ, ∀ J, J₀ ≤ J →
  ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K), bivariate_order_condition G r →
    rat_bivariate_polynomial_size_condition G (Real.exp (A * J)) → Corollaries_1.Curves_1.IntegralProjectiveFamily G t y → Corollaries_1.Curves_1.IsCurveFunctionField ℚ K →
      Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry ℚ K = 0 → bivariate_order_bound G r → ((bounded_integer_locus G (Real.exp J)).ncard : ℝ) ≤ Real.exp (δ * J)

def polynomial_matrix_condition_3 : Prop := ∀ (r : ℕ) (A δ : ℝ), 0 < δ → ∃ J₀ : ℝ, ∀ J, J₀ ≤ J →
  ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K), bivariate_order_condition G r →
    rat_bivariate_polynomial_size_condition G (Real.exp (A * J)) → Corollaries_1.Curves_1.IntegralProjectiveFamily G t y → Corollaries_1.Curves_1.IsCurveFunctionField ℚ K →
      Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry ℚ K = 1 → ((bounded_integer_locus G (Real.exp J)).ncard : ℝ) ≤ Real.exp (δ * J)

def eval_eval_shift : Prop := ∀ (G : ℚ[X][X]) (a b x y : ℚ), (shift G a b).evalEval x y = G.evalEval (x + a) (y + b)

def polynomial_matrix_estimate_2 : Prop := ∀ (G : ℚ[X][X]) (a b : ℚ) (r : ℕ), bivariate_order_condition G r → bivariate_order_condition (shift G a b) r

def absolute_irreducibility_shift_condition : Prop := ∀ (G : ℚ[X][X]) (a b : ℚ), rational_bivariate_condition G → rational_bivariate_condition (shift G a b)

def curve_genus_shift_condition : Prop := ∀ (G : ℚ[X][X]) (a b : ℚ) (g : ℕ), rational_bivariate_degree_condition G g → rational_bivariate_degree_condition (shift G a b) g

def matrix_polynomial_condition : Prop := ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ (G : ℚ[X][X]) (X : ℝ), rational_bivariate_condition G →
  bivariate_order_condition G r → bivariate_order_bound G r → 1 ≤ X → ((bounded_integer_locus G X).ncard : ℝ) ≤ C * X ^ ε

def polynomial_matrix_hypothesis : Prop := ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ (G : ℚ[X][X]) (a b : ℤ) (N : ℝ),
  rational_bivariate_condition G → bivariate_order_condition G r → (∃ g, 1 ≤ g ∧ rational_bivariate_degree_condition G g) → 1 ≤ N →
    ((bounded_integer_pairs G a b N).ncard : ℝ) ≤ C * N ^ ε

def laurent_uniformizer_of_slope_comparison : Prop :=
  bivariate_irreducibility_criterion → matrix_polynomial_bound → polynomial_matrix_rank_bound → polynomial_matrix_kernel_condition →
    ∀ G : ℚ[X][X], rational_bivariate_condition G → 0 < G.natDegree → ∃ g, rational_bivariate_degree_condition G g

def formal_derivative_reduction : Prop := common_rational_zeros_encard_bound → polynomial_matrix_condition_15 → dedekind_domain_extension_condition

def polynomial_matrix_condition_25 : Prop := Corollaries_1.Curves_1.uniform_plane_curve_point_bound → polynomial_matrix_condition_9

def polynomial_matrix_rank_condition : Prop := bivariate_irreducibility_criterion → (∀ G : ℚ[X][X], rational_bivariate_condition G → 0 < G.natDegree → ∃ g, rational_bivariate_degree_condition G g) →
  dedekind_domain_extension_condition → polynomial_matrix_condition_9 → polynomial_matrix_determinant_bound → polynomial_matrix_condition_3 → matrix_polynomial_condition

def polynomial_matrix_degree_condition_1 : Prop := bivariate_irreducibility_criterion → eval_eval_shift → polynomial_matrix_estimate_2 → absolute_irreducibility_shift_condition → curve_genus_shift_condition →
  dedekind_domain_extension_condition → polynomial_matrix_condition_9 → polynomial_matrix_condition_3 → polynomial_matrix_hypothesis

end w_arith.PolynomialMeasure_10.FixedPairDecomposition
