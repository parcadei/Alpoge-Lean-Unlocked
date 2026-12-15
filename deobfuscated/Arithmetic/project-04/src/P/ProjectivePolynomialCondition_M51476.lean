module
public import P.JacobianMinor_M91794
public import P.DerivationJacobian_M51620

@[expose] public section

namespace Corollaries_1.IntermediateFieldDerivations

open AbcStatement_1 MvPolynomial Module

def polynomial_list_condition : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ψ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] K),
    polynomial_ideal_specialization_condition ⊥ ψ → ∃ aev_100 : Basis (Fin 2) K (Derivation ℚ K K),
      ∀ a b, aev_100 a (ψ (X b)) = if a = b then 1 else 0

def polynomial_relation_condition_82 : Prop :=
  derivation_extends_to_fraction_field → dedekind_arithmetic_condition_1 → adjoin_specialized_variables_eq_top →
    polynomial_list_condition

def polynomial_degree_condition_103 : Prop :=
  ∀ (Q : Pair) (q : ℕ) (l : Fin q → Fin (Q.M + 1) → ℤ),
    (∀ j, Q.g j = ∏ i, ∑ k, C (l i k) * X k) → (∀ i, ∑ k, (l i k : Q.K) * Q.x k ≠ 0) →
    ∀ u : Fin Q.n → Fin q × Fin q, Q.is_regular_differential 1 0 (Q.der_117 fun a =>
      (∑ k, (l (u a).1 k : Q.K) * Q.x k) / ∑ k, (l (u a).2 k : Q.K) * Q.x k)

def projective_polynomial_condition_1 : Prop :=
  ∀ (Q : Pair) (q : ℕ) (l : Fin q → Fin (Q.M + 1) → ℤ) (y : Fin (Q.M + 1) → ℤ),
    (∀ j, Q.g j = ∏ i, ∑ k, C (l i k) * X k) → Nonempty (Fin Q.r) → y 0 ≠ 0 →
    Finset.univ.gcd y = 1 → (∀ i, ∑ k, l i k * y k ≠ 0) →
    Q.projective_height_1 (fun k => (y k : ℚ) / y 0) ≤ Real.log (naturalRadical_1 (∏ i, ∑ k, l i k * y k).natAbs)

def polynomial_coefficient_condition_65 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s t : K) (aev_100 : Basis (Fin 2) K (Derivation ℚ K K)),
    (∀ a, aev_100 a s = if a = 0 then 1 else 0) → (∀ a, aev_100 a t = if a = 1 then 1 else 0) →
    ∀ a b c : Fin 3 → ℤ, (a 0 + a 1 * s + a 2 * t : K) ≠ 0 → (b 0 + b 1 * s + b 2 * t : K) ≠ 0 →
      (c 0 + c 1 * s + c 2 * t : K) ≠ 0 →
      jacobian_minor aev_100 ![(b 0 + b 1 * s + b 2 * t : K) / (a 0 + a 1 * s + a 2 * t),
          (c 0 + c 1 * s + c 2 * t : K) / (a 0 + a 1 * s + a 2 * t)] id =
        ((Matrix.of ![a, b, c]).det : K) /
          ((a 0 + a 1 * s + a 2 * t) * (b 0 + b 1 * s + b 2 * t) * (c 0 + c 1 * s + c 2 * t))

def polynomial_evaluation_condition : Prop :=
  ∀ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 → ∃ (H : MvPolynomial (Fin 3) ℤ) (e : ℕ), H ≠ 0 ∧
    H.IsHomogeneous e ∧ ∀ x : Fin 3 → ℤ, x 0 ≠ 0 → eval x H ≠ 0 →
      eval ![(x 1 : ℚ) / x 0, (x 2 : ℚ) / x 0] G ≠ 0

def multivariate_polynomial_system_hypothesis : Prop :=
  field_specialization_of_prime_ideal → adjoin_specialized_variables_eq_top → rational_evaluation_lift_on_open → polynomial_list_condition →
    polynomial_degree_condition_103 → projective_polynomial_condition_1 → polynomial_coefficient_condition_65 → polynomial_evaluation_condition →
    dedekind_domain_field_condition_2.number_field_ideal_condition_64 → dedekind_domain_field_condition_2.number_field_ideal_condition_60

end Corollaries_1.IntermediateFieldDerivations
