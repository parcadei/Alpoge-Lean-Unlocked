import P.PolynomialRelationStep_M21349

noncomputable section
namespace ExplicitBounds_1.Curves_1
open Polynomial

abbrev polynomial_algebra (K : Type) [CommRing K] := MvPolynomial (Fin 3 × Fin 2) K

def witt_coordinate_triple (p : ℕ) (K : Type) [CommRing K] : Fin 3 → WittVector p (polynomial_algebra K) :=
  fun j => WittVector.mk p fun i =>
    if i = 0 then MvPolynomial.X (j, 0) else if i = 1 then MvPolynomial.X (j, 1) else 0

def constant_degree_atlas (K : Type) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] polynomial_algebra K :=
  MvPolynomial.rename fun j => (j, 0)

def ternary_exponent (a : ℕ) : Fin 3 → ℕ := ![1, a, 1]

def exponent_table_1 (a p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p)
    * ternary_exponent a v.1

def flatten_trivariate {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial (Fin 3) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom (MvPolynomial.X 1)

section
variable {K : Type} [Field K]

def tripotent_polynomial (Δ : w_arith.D.OrthogonalTripotentDecomposition K) : K[X] := MvPolynomial.aeval ![(1 : K[X]),
    (Polynomial.X : K[X])] Δ

def atlas_endomorphism (G : (w_arith.D.OrthogonalTripotentDecomposition K)[X]) : K[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom

def ternary_to_bivariate (C0 : MvPolynomial (Fin 3) K) : K[X][X] :=
  MvPolynomial.aeval ![(1 : K[X][X]), (Polynomial.X : K[X][X]), Polynomial.C
    (Polynomial.X : K[X])] C0

def transform_at_variable (a e : ℕ) (u : K[X][X]) : polynomial_algebra K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : polynomial_algebra K) *
    MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (e - j - a * i) *
    MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ j * MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i

def polynomial_algebra_element (p : ℕ) : polynomial_algebra K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (2, 1) -
    MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (0, 1)

def weighted_power_minor (p a : ℕ) : polynomial_algebra K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (1, 1) -
    (a : polynomial_algebra K) * MvPolynomial.X (1, 0) ^ p * MvPolynomial.X (0, 1)

def auxiliary_polynomial_algebra_element (p a N : ℕ) (q qs definable_chart_fiber_condition : K[X][X]) : polynomial_algebra K :=
  transform_at_variable a (prime_power_degree_bound p a N) q +
    transform_at_variable a (prime_power_degree_bound p a N - (a + 1) * p) qs * weighted_power_minor p a +
    transform_at_variable a (prime_power_degree_bound p a N - 2 * p) definable_chart_fiber_condition * polynomial_algebra_element p

end

def weighted_derivative_seq {B : Type} [CommRing B] (derivation_triple : B → B) (g u : B) : ℕ → B
  | 0 => u
  | 1 => derivation_triple u
  | j + 2 => g * derivation_triple (weighted_derivative_seq derivation_triple g u (j + 1)) -
      ((2 * j + 1 : ℕ) : B) * (derivation_triple g * weighted_derivative_seq derivation_triple g u (j + 1))

def derivation_combination (p : ℕ) {K B : Type} [Field K] [CommRing B] [Algebra K B] (derivation_triple : Derivation K B B)
    (g wei_121 u : B) : B :=
  g ^ (2 * p) * u + ∑ j ∈ Finset.Ico 1 p,
    (-wei_121) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j)
      * weighted_derivative_seq derivation_triple g u j

def prime_derivation (p : ℕ) (K : Type) [CommRing K] : Derivation K (polynomial_algebra K) (polynomial_algebra K) :=
  (MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) : Derivation K (polynomial_algebra K)
    (polynomial_algebra K)) -
    (MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) : polynomial_algebra K) ^ (p - 1) •
      (MvPolynomial.pderiv ((1 : Fin 3), (1 : Fin 2)) : Derivation K (polynomial_algebra K)
        (polynomial_algebra K))

structure WittPolynomialWitness_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ)
    (chart_arithmetic_condition : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) : Prop where
  polynomial_data_3 : WeightedHomogeneousMonic a N chart_arithmetic_condition
  exists_orthogonal_tripotent_decomposition : ∃ (α β : K) (lam : w_arith.D.OrthogonalTripotentDecomposition K),
    PointedSingularEtaleChart a N (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff)) α β lam
  residue_eval_ne_zero : MvPolynomial.eval ![0, 1] (w_arith.D.exists_residue_specialization (chart_arithmetic_condition.map
    (MvPolynomial.map witt_constant_coeff))
    (derivative (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff)))) ≠ 0
  is_weighted_homogeneous_of_mem : C0.IsWeightedHomogeneous (ternary_exponent a) (p * (a * N))
  witt_eval : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_coordinate_triple p K)
      (flatten_trivariate chart_arithmetic_condition)).coeff 1 =
    ∑ j, constant_degree_atlas K (MvPolynomial.pderiv j
        (MvPolynomial.map witt_constant_coeff (flatten_trivariate chart_arithmetic_condition)) ^ p) * MvPolynomial.X (j, 1) +
      constant_degree_atlas K C0
  pderiv_eq : ∀ j, MvPolynomial.pderiv j C0 =
    MvPolynomial.pderiv j (MvPolynomial.map witt_constant_coeff (flatten_trivariate chart_arithmetic_condition)) ^ p *
      MvPolynomial.X j ^ (p - 1) - MvPolynomial.map witt_constant_coeff (flatten_trivariate chart_arithmetic_condition) ^ (p - 1) *
        MvPolynomial.pderiv j (MvPolynomial.map witt_constant_coeff (flatten_trivariate chart_arithmetic_condition))

def ideal_neighborhood_eval_nonvanishing : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
  (a N : ℕ) (chart_arithmetic_condition : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K)
  (b : K[X][X]), WittPolynomialWitness_2 p K a N chart_arithmetic_condition C0 → 12 * a * N ^ 2 < p →
  MonicDegreeHypotheses p a N (atlas_endomorphism (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff))) b (ternary_to_bivariate C0)
    (tripotent_polynomial (w_arith.D.exists_residue_specialization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff))
      (derivative (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff))))) →
  ∀ q qs definable_chart_fiber_condition R R' : K[X][X],
    prime_cutoff_bound p (atlas_endomorphism (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff))) b
      (ternary_to_bivariate C0)
      (tripotent_polynomial (w_arith.D.exists_residue_specialization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff))
        (derivative (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff))))) q qs definable_chart_fiber_condition R R' →
    polynomial_congruence_condition_2 p a N (ideal_degree_bound_2 p N : ℤ) R R' →
    iterated_polynomial_condition_1 a (prime_power_degree_bound p a N : ℕ) q →
    iterated_polynomial_condition_1 a ((prime_power_degree_bound p a N : ℤ) - (a + 1) * p) qs →
    iterated_polynomial_condition_1 a ((prime_power_degree_bound p a N : ℤ) - 2 * p) definable_chart_fiber_condition →
    (auxiliary_polynomial_algebra_element p a N q qs definable_chart_fiber_condition).IsWeightedHomogeneous (exponent_table_1 a p)
      (prime_power_degree_bound p a N) ∧
    constant_degree_atlas K (MvPolynomial.rename ![(0 : Fin 3), 2]
        (w_arith.D.exists_residue_specialization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff))
          (derivative (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff))))) ^ p *
        auxiliary_polynomial_algebra_element p a N q qs definable_chart_fiber_condition ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (prime_power_degree_bound p a N + ideal_degree_bound_2 p N),
        constant_degree_atlas K (flatten_trivariate (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff))),
        (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_coordinate_triple p K)
          (flatten_trivariate chart_arithmetic_condition)).coeff 1} ∧
    ∀ ξ : Fin 3 × Fin 2 → K,
      MvPolynomial.eval ξ (constant_degree_atlas K (flatten_trivariate (chart_arithmetic_condition.map
        (MvPolynomial.map witt_constant_coeff)))) = 0 →
      MvPolynomial.eval ξ ((MvPolynomial.eval₂ (WittVector.map MvPolynomial.C)
        (witt_coordinate_triple p K) (flatten_trivariate chart_arithmetic_condition)).coeff 1) = 0 →
      ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (w_arith.D.exists_residue_specialization (chart_arithmetic_condition.map
        (MvPolynomial.map witt_constant_coeff))
        (derivative (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff)))) ≠ 0 →
      bivariate_eval R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        bivariate_eval R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
          (MvPolynomial.eval ξ (polynomial_algebra_element p) / ξ (0, 0) ^ (2 * p)) ≠ 0 →
      MvPolynomial.eval ξ (auxiliary_polynomial_algebra_element p a N q qs definable_chart_fiber_condition) ≠ 0

end ExplicitBounds_1.Curves_1
