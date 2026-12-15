import P.ShiftedCommutatorSandwichEqZero_M67629

noncomputable section
namespace w_arith.D
open Polynomial

def aeval_section_eq_inv_smul {K : Type} [Field K] (u : K[X][X]) (t0 s0 : K) : K := (u.eval (C s0)).eval t0

def canonical_transform (p a N : ℕ) : ℕ := p * (a * N + 2)

def nat_degree_charpoly_coeff_left_mul_le : Prop := ∀ (K : Type) [Field K] (a N n : ℕ) (G u : K[X][X]) (hG : G.Monic), G.natDegree = N →
  DifferentialHeightData a (a * N : ℕ) G → DifferentialHeightData a (n : ℕ) u → ∀ i ≤ N,
    ((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly.coeff (N - i)).natDegree ≤ i * n

def root_translation_condition : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), MonicPlanePolynomialData p a N G b c Δ → 12 * a * N ^ 2 < p →
  p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)}) (AdjoinRoot.mk G (det_eq_vandermonde_sum G ^ p)))))

def section_polynomial_ideal_condition : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), MonicPlanePolynomialData p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∃ q qs definable_chart_fiber_condition R R' : K[X][X], SubmoduleLimitModel p G b c Δ q qs definable_chart_fiber_condition R R' ∧ WeightedIrreducibilityBounds p a N ((shifted_commutator_sandwich_eq_zero p N + 2 * a * N : ℕ) : ℤ) R R' ∧ ¬ G ∣ R'

def polynomial_ideal_condition : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), MonicPlanePolynomialData p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ t0 s0 t1 : K, aeval_section_eq_inv_smul G t0 s0 = 0 → Δ.eval t0 ≠ 0 →
    ∃ q qs definable_chart_fiber_condition R R' : K[X][X], SubmoduleLimitModel p G b c Δ q qs definable_chart_fiber_condition R R' ∧ WeightedIrreducibilityBounds p a N (shifted_commutator_sandwich_eq_zero p N : ℤ) R R' ∧
      aeval_section_eq_inv_smul R t0 s0 + aeval_section_eq_inv_smul R' t0 s0 * t1 ≠ 0

def polynomial_ideal_condition_3 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), MonicPlanePolynomialData p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ q qs definable_chart_fiber_condition R R' : K[X][X], SubmoduleLimitModel p G b c Δ q qs definable_chart_fiber_condition R R' → WeightedIrreducibilityBounds p a N 0 R R' →
    ∃ q' h_arg_14021 h_arg_8318 : K[X][X], SubmoduleLimitModel p G b c Δ q' h_arg_14021 h_arg_8318 R R' ∧ DifferentialHeightData a (canonical_transform p a N : ℕ) q' ∧
      DifferentialHeightData a ((canonical_transform p a N : ℤ) - (a + 1) * p) h_arg_14021 ∧ DifferentialHeightData a ((canonical_transform p a N : ℤ) - 2 * p) h_arg_8318

end w_arith.D
