import P.LieRepresentationOfAdjointGeneration_M55809

noncomputable section
namespace w_arith.D
open Polynomial

section
variable {K : Type} [Field K]
def DifferentialHeightData (a : ℕ) (n : ℤ) (u : K[X][X]) : Prop := ∀ i, u.coeff i ≠ 0 → ((u.coeff i).natDegree + a * i : ℤ) ≤ n
def det_eq_vandermonde_sum (u : K[X][X]) : K[X][X] := u.sum fun i c => monomial i (derivative c)
def adjoin_right_coordinate_eq_one (G u : K[X][X]) : K[X][X] := derivative G * det_eq_vandermonde_sum u - det_eq_vandermonde_sum G * derivative u
abbrev sum_vanishes_iff_on_uniqueness_sets (p : ℕ) : K[X][X] := C (X ^ (p - 1))

structure MonicPlanePolynomialData (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  monic : G.Monic
  deg : G.natDegree = N
  witt_polynomial_component : DifferentialHeightData a (a * N) G
  minimal_relation_of_independent_eval : Irreducible G
  norm : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  nat_degree_discriminant : Δ.natDegree = a * N * (N - 1)
  exists_diagonalizing_matrix : DifferentialHeightData a (a * (N - 1) * (N - 1)) b
  hb : G ∣ C Δ - b * derivative G
  exists_bounded_analytic_order : DifferentialHeightData a (p * a * N) c
  cs : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  matrix_reduction_of_auxiliary_bounds : det_eq_vandermonde_sum c = det_eq_vandermonde_sum G ^ p * sum_vanishes_iff_on_uniqueness_sets p - G ^ (p - 1) * det_eq_vandermonde_sum G
  R : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ → h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * det_eq_vandermonde_sum G)) →
    h.natDegree + 2 * N < a * N * (N - 1)

def SubmoduleLimitModel (p : ℕ) (G b c : K[X][X]) (Δ : K[X]) (q qs definable_chart_fiber_condition R R' : K[X][X]) : Prop :=
  G ∣ C (Δ ^ p) * q - b ^ p * c * qs - R ∧ G ∣ C (Δ ^ p) * definable_chart_fiber_condition - b ^ p * det_eq_vandermonde_sum G ^ p * qs - R'

def WeightedIrreducibilityBounds (p a N : ℕ) (k : ℤ) (R R' : K[X][X]) : Prop :=
  DifferentialHeightData a ((p * (a * N * (N - 1)) : ℕ) - k) R ∧ DifferentialHeightData a ((p * (a * N * (N - 1)) : ℕ) - k - 2 * p) R'
end

def shifted_commutator_sandwich_eq_zero (p N : ℕ) : ℕ := (p + 4 * N - 1) / (4 * N)

def number_field_polynomial_hypothesis_1 : Prop := ∀ (K : Type) [Field K] (a : ℕ),
  (∀ (n m : ℤ) (u v : K[X][X]), DifferentialHeightData a n u → DifferentialHeightData a m v → DifferentialHeightData a (n + m) (u * v)) ∧
  (∀ (n : ℤ) (u v : K[X][X]), DifferentialHeightData a n u → DifferentialHeightData a n v → DifferentialHeightData a n (u + v) ∧ DifferentialHeightData a n (u - v)) ∧
  (∀ (n m : ℤ) (u : K[X][X]), n ≤ m → DifferentialHeightData a n u → DifferentialHeightData a m u) ∧
  (∀ (n : ℤ) (u : K[X][X]), DifferentialHeightData a n u → DifferentialHeightData a (n - 1) (det_eq_vandermonde_sum u)) ∧
  (∀ (n : ℤ) (u : K[X][X]), DifferentialHeightData a n u → DifferentialHeightData a (n - a) (derivative u)) ∧
  (∀ (N : ℕ) (n : ℤ) (G u : K[X][X]), G.Monic → G.natDegree = N → DifferentialHeightData a (a * N) G → DifferentialHeightData a n u →
    DifferentialHeightData a n (u %ₘ G) ∧ DifferentialHeightData a (n - a * N) (u /ₘ G)) ∧
  (∀ (n : ℤ) (h : K[X]) (u : K[X][X]), h ≠ 0 → (DifferentialHeightData a (n + h.natDegree) (C h * u) ↔ DifferentialHeightData a n u)) ∧
  (∀ (j : ℕ) (e : ℕ), DifferentialHeightData a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]))

def commutator_polynomial_prime_condition : Prop := ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ) (G b c : K[X][X]) (Δ : K[X]),
  MonicPlanePolynomialData p a N G b c Δ →
  (∀ q qs definable_chart_fiber_condition R R' : K[X][X], SubmoduleLimitModel p G b c Δ q qs definable_chart_fiber_condition R R' →
    SubmoduleLimitModel p G b c Δ (adjoin_right_coordinate_eq_one G q - derivative G * sum_vanishes_iff_on_uniqueness_sets p * definable_chart_fiber_condition + det_eq_vandermonde_sum G * X ^ (p - 1) * qs) (adjoin_right_coordinate_eq_one G qs) (adjoin_right_coordinate_eq_one G definable_chart_fiber_condition)
      (adjoin_right_coordinate_eq_one G R - derivative G * sum_vanishes_iff_on_uniqueness_sets p * R') (adjoin_right_coordinate_eq_one G R')) ∧
  (∀ w q qs definable_chart_fiber_condition R R' : K[X][X], SubmoduleLimitModel p G b c Δ q qs definable_chart_fiber_condition R R' → SubmoduleLimitModel p G b c Δ (w * q) (w * qs) (w * definable_chart_fiber_condition) (w * R) (w * R')) ∧
  (∀ q qs definable_chart_fiber_condition R R' q₂ h_arg_11113 h_arg_8232 R₂ R₂' : K[X][X], SubmoduleLimitModel p G b c Δ q qs definable_chart_fiber_condition R R' → SubmoduleLimitModel p G b c Δ q₂ h_arg_11113 h_arg_8232 R₂ R₂' →
    SubmoduleLimitModel p G b c Δ (q + q₂) (qs + h_arg_11113) (definable_chart_fiber_condition + h_arg_8232) (R + R₂) (R' + R₂')) ∧
  SubmoduleLimitModel p G b c Δ 1 0 0 (C (Δ ^ p)) 0

def prime_polynomial_reduction_1 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), MonicPlanePolynomialData p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ R R' : K[X][X], ¬ G ∣ R' → ¬ G ∣ R' * adjoin_right_coordinate_eq_one G R - R * adjoin_right_coordinate_eq_one G R' - derivative G * sum_vanishes_iff_on_uniqueness_sets p * R' ^ 2

def prime_polynomial_condition_43 : Prop := ∀ (K : Type) [Field K] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ → G₁.Monic → G₂.Monic →
  G.natDegree = N → DifferentialHeightData a (a * N : ℕ) G → DifferentialHeightData a (a * G₁.natDegree : ℕ) G₁ ∧ DifferentialHeightData a (a * G₂.natDegree : ℕ) G₂

end w_arith.D
