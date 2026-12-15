import P.AevalSectionEqInvSmul_M28426

noncomputable section
namespace w_arith.IntegralPoints_1
open Polynomial D

section
variable {K : Type} [Field K]
structure MonicPlanePolynomialData (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  monic : G.Monic
  deg : G.natDegree = N
  witt_polynomial_component : DifferentialHeightData a (a * N) G
  minimal_relation_of_independent_eval : Irreducible G
  norm : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  ne : Δ ≠ 0
  nat_degree_discriminant : Δ.natDegree ≤ a * N * (N - 1)
  exists_diagonalizing_matrix : DifferentialHeightData a (a * (N - 1) * (N - 1)) b
  hb : G ∣ C Δ - b * derivative G
  exists_bounded_analytic_order : DifferentialHeightData a (p * a * N) c
  cs : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  matrix_reduction_of_auxiliary_bounds : det_eq_vandermonde_sum c = det_eq_vandermonde_sum G ^ p * sum_vanishes_iff_on_uniqueness_sets p - G ^ (p - 1) * det_eq_vandermonde_sum G
  R : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ → h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * det_eq_vandermonde_sum G)) →
    h.natDegree + N < Δ.natDegree

def exists_integral_adjoint_separator (p N : ℕ) : ℕ := p + (p + 2 * N - 1) / (2 * N)
def WeightedIrreducibilityBounds (p a N : ℕ) (Δ : K[X]) (k : ℤ) (R R' : K[X][X]) : Prop :=
  DifferentialHeightData a ((p * Δ.natDegree : ℕ) - k) R ∧ DifferentialHeightData a ((p * Δ.natDegree : ℕ) - k - exists_integral_adjoint_separator p N) R'
end

def shifted_commutator_sandwich_eq_zero (p N : ℕ) : ℕ := (p + 8 * N - 1) / (8 * N)
def canonical_transform (p a N : ℕ) : ℕ := p * (a * N * (N - 1) + a + 2)

def commutator_polynomial_prime_condition : Prop := ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ) (G b c : K[X][X])
  (Δ : K[X]), MonicPlanePolynomialData p a N G b c Δ →
  (∀ q qs definable_chart_fiber_condition R R' : K[X][X], SubmoduleLimitModel p G b c Δ q qs definable_chart_fiber_condition R R' →
    SubmoduleLimitModel p G b c Δ (adjoin_right_coordinate_eq_one G q - derivative G * sum_vanishes_iff_on_uniqueness_sets p * definable_chart_fiber_condition + det_eq_vandermonde_sum G * X ^ (p - 1) * qs) (adjoin_right_coordinate_eq_one G qs) (adjoin_right_coordinate_eq_one G definable_chart_fiber_condition)
      (adjoin_right_coordinate_eq_one G R - derivative G * sum_vanishes_iff_on_uniqueness_sets p * R') (adjoin_right_coordinate_eq_one G R')) ∧
  (∀ w q qs definable_chart_fiber_condition R R' : K[X][X], SubmoduleLimitModel p G b c Δ q qs definable_chart_fiber_condition R R' → SubmoduleLimitModel p G b c Δ (w * q) (w * qs) (w * definable_chart_fiber_condition) (w * R) (w * R')) ∧
  (∀ q qs definable_chart_fiber_condition R R' q₂ h_arg_11113 h_arg_8232 R₂ R₂' : K[X][X], SubmoduleLimitModel p G b c Δ q qs definable_chart_fiber_condition R R' → SubmoduleLimitModel p G b c Δ q₂ h_arg_11113 h_arg_8232 R₂ R₂' →
    SubmoduleLimitModel p G b c Δ (q + q₂) (qs + h_arg_11113) (definable_chart_fiber_condition + h_arg_8232) (R + R₂) (R' + R₂')) ∧
  SubmoduleLimitModel p G b c Δ 1 0 0 (C (Δ ^ p)) 0

def prime_polynomial_reduction_1 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), MonicPlanePolynomialData p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ R R' : K[X][X], ¬ G ∣ R' → ¬ G ∣ R' * adjoin_right_coordinate_eq_one G R - R * adjoin_right_coordinate_eq_one G R' - derivative G * sum_vanishes_iff_on_uniqueness_sets p * R' ^ 2

def root_translation_condition : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), MonicPlanePolynomialData p a N G b c Δ → 30 * a * N ^ 2 < p →
  p * (N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)}) (AdjoinRoot.mk G (det_eq_vandermonde_sum G ^ p)))))

def section_polynomial_ideal_condition : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), MonicPlanePolynomialData p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∃ q qs definable_chart_fiber_condition R R' : K[X][X], SubmoduleLimitModel p G b c Δ q qs definable_chart_fiber_condition R R' ∧ WeightedIrreducibilityBounds p a N Δ ((shifted_commutator_sandwich_eq_zero p N + 2 * a * N : ℕ) : ℤ) R R' ∧ ¬ G ∣ R'
def polynomial_ideal_condition_13 : Prop := root_translation_condition → section_polynomial_ideal_condition

def polynomial_ideal_condition : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), MonicPlanePolynomialData p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ t0 s0 t1 : K, aeval_section_eq_inv_smul G t0 s0 = 0 → Δ.eval t0 ≠ 0 →
    ∃ q qs definable_chart_fiber_condition R R' : K[X][X], SubmoduleLimitModel p G b c Δ q qs definable_chart_fiber_condition R R' ∧ WeightedIrreducibilityBounds p a N Δ (shifted_commutator_sandwich_eq_zero p N : ℤ) R R' ∧
      aeval_section_eq_inv_smul R t0 s0 + aeval_section_eq_inv_smul R' t0 s0 * t1 ≠ 0
def polynomial_ideal_membership_condition : Prop := section_polynomial_ideal_condition → commutator_polynomial_prime_condition → prime_polynomial_reduction_1 → polynomial_ideal_condition

def polynomial_ideal_condition_3 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), MonicPlanePolynomialData p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ q qs definable_chart_fiber_condition R R' : K[X][X], SubmoduleLimitModel p G b c Δ q qs definable_chart_fiber_condition R R' → WeightedIrreducibilityBounds p a N Δ 0 R R' →
    ∃ q' h_arg_14021 h_arg_8318 : K[X][X], SubmoduleLimitModel p G b c Δ q' h_arg_14021 h_arg_8318 R R' ∧ DifferentialHeightData a (canonical_transform p a N : ℕ) q' ∧
      DifferentialHeightData a ((p * Δ.natDegree + a * (N - 1) : ℕ) : ℤ) h_arg_14021 ∧ DifferentialHeightData a ((canonical_transform p a N : ℤ) - 2 * p) h_arg_8318

end w_arith.IntegralPoints_1
