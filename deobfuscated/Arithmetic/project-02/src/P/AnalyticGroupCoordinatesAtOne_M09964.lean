module
public import P.RatFuncDerivation_M77348

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

section Algebra

variable {R S : Type} [CommRing R] [CommRing S]

def bivariate_total_degree_le_1 (d : ℕ) (q : R[X][Y]) : Prop :=
  ∀ i j : ℕ, (q.coeff j).coeff i ≠ 0 → i + j ≤ d

def polynomial_map_of_coefficients [Algebra R S] (d : ℕ) (q : R[X][Y]) (w u v : S) : S :=
  ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - j),
    algebraMap R S ((q.coeff j).coeff i) * u ^ i * v ^ j * w ^ (d - i - j)

def polynomial_ring_condition (R : Type) [CommRing R] (c : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ c → (i : R) ≠ 0

def labelled_family_value {io : Type} [Fintype io] {c : ℕ} (e : io → S) (la : io → Fin (c + 1)) : S :=
  ∑ a, ((la a : ℕ) : S) * e a

def bounded_monomial_span (R : Type) [CommRing R] [Algebra R S] {io : Type} (e : io → S) (m : ℕ) :
    Submodule R S :=
  (MvPolynomial.homogeneousSubmodule io R m).map (MvPolynomial.aeval e).toLinearMap

def outer_coeff (n : ℕ) (G : R[X][Y]) : R[X] :=
  resultant G (derivative G) n (n - 1)

def polynomial_transform_over_rat_algebra [Algebra ℚ R] (r : ℕ) (B : R[X]) : R[X] :=
  Matrix.charpoly (Matrix.of fun i j : Fin r =>
    ((B * X ^ (j : ℕ)) %ₘ (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B)).coeff i)

def recursive_polynomial_comp [Algebra ℚ R] : ℕ → R[X] → R[X]
  | 0, _ => X
  | r + 1, B => (recursive_polynomial_comp r (polynomial_transform_over_rat_algebra r B)).comp B

def recursive_matrix_polynomial_data [Algebra ℚ R] : (r : ℕ) → R[X] → Fin r → R
  | 0, _ => Fin.elim0
  | r + 1, B => Fin.cons ((recursive_polynomial_comp r (polynomial_transform_over_rat_algebra r B)).eval 0) (recursive_matrix_polynomial_data r (polynomial_transform_over_rat_algebra r B))

def indexed_polynomial_transform {F : Type} [Field F] (r : ℕ) (N : F[X]) : F[X] :=
  X ^ (r - N.natDegree) * (N * C N.leadingCoeff⁻¹)

end Algebra

section FixedPairDecomposition

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def derivation_regular_at (A : Isr_100 k L) (s : L) (P : PadicComplexValuation k L) : Prop :=
  P.1 s = WithZero.exp (A P)

structure PlaneFunctionFieldPresentation (x y : L) (G : k[X][Y]) : Prop where
  transcendental : Transcendental k x
  monic : G.Monic
  aeval_eq_zero : aevalAeval x y G = 0
  adjoin_eq_top_of_consecutive_orders : adjoin k {x, y} = ⊤
  natDegree_eq : G.natDegree = finrank k⟮x⟯ L

def iterated_derivative_bound (x y : L) (G : k[X][Y]) (P : PadicComplexValuation k L) : Prop :=
  P.1 x ≤ 1 ∧ P.1 (aevalAeval x y (derivative G)) = 1

def triple_invariant (s : Fin 3 → L) : L := s 1 / s 0

def ternary_expression (s : Fin 3 → L) : L := s 2 / s 0

structure AnalyticGroupCoordinatesAtOne (A : Isr_100 k L) (s : Fin 3 → L) : Prop where
  mem : ∀ i, s i ∈ galois_double_theta_translate A
  free : ∀ P, derivation_regular_at A (s 0) P ∨ derivation_regular_at A (s 1) P
  transcendental : Transcendental k (triple_invariant s)
  adjoin_eq_top_of_consecutive_orders : adjoin k {triple_invariant s, ternary_expression s} = ⊤

structure SmoothPlanePresentation (A : Isr_100 k L) (s : Fin 3 → L) (G : k[X][Y]) : Prop extends AnalyticGroupCoordinatesAtOne A s where
  energy_gap_le_perturbed_norm_sq : PlaneFunctionFieldPresentation (triple_invariant s) (ternary_expression s) G
  degree_condition_2 : bivariate_total_degree_le_1 G.natDegree G
  valuation_growth_of_transcendental : valuation_tuple_condition k (triple_invariant s)

def eval_bivariate_triple (s : Fin 3 → L) (G : k[X][Y]) : L :=
  s 0 ^ G.natDegree * aevalAeval (triple_invariant s) (ternary_expression s) (derivative G)

def monomial_triple {io : Type} [Fintype io] {c : ℕ} (e : io → L) (la : Fin 3 → io → Fin (c + 1)) :
    Fin 3 → L :=
  fun i => labelled_family_value e (la i)

end FixedPairDecomposition

end w_arith.scalar_extension_condition_1
