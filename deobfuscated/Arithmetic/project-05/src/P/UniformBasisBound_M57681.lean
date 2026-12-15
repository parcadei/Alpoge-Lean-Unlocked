module
public import P.IntegralPolynomialSystemCondition_M65273
public import P.PolynomialSizeBound_M98151

@[expose] public section

namespace Corollaries_1.power_nonresonance

open Polynomial Finset Corollaries_1

def UniformBasisBound {σ : Type*} (e H : ℕ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ e ∧ ∀ s, |P.coeff s| ≤ (H : ℤ)

def polynomial_complexity_spec (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      discriminant_error_bound (f.map (Int.castRingHom ℚ)) d (1 / ((n : ℝ) + 1))
        (fun L => L / d + C f.natDegree H d n)

def uniform_basis_polynomial_height_bound (n e H : ℕ) : ℕ := 2 ^ ((e + 1) ^ n) * ((e + 1) ^ n * H)

def exponent_bound (e : ℕ) : ℕ := 2 * e * e + e

def polynomial_height_cutoff_2 (n e H : ℕ) : ℕ :=
  ((2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) * H) ^ (2 * e + 1)

def exponent_degree_bound (e : ℕ) : ℕ := exponent_bound e + e

def coefficient_height_bound_2 (n e H : ℕ) : ℕ := (e + 1) ^ n * H * polynomial_height_cutoff_2 n e H

def elimination_bound_2 (s e : ℕ) : ℕ := s * exponent_bound e

def recursive_height_bound_2 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, H => H
  | s + 1, n, e, H =>
    (exponent_bound e + 1) ^ n * polynomial_height_cutoff_2 n e (uniform_basis_polynomial_height_bound (n + 1) e H) *
        recursive_height_bound_2 s n e (uniform_basis_polynomial_height_bound (n + 1) e H) + H

def multidegree_bound (n e : ℕ) : ℕ := 2 ^ n * (e + 1)

def elimination_bound_1 (n E finite_permutation_bound e a : ℕ) : ℕ :=
  finite_permutation_bound + 2 * e * multidegree_bound n E + multidegree_bound n E + 2 * e * ((a + 1) * (E + 1) + 1)

def permutation_polynomial_bound (n E finite_permutation_bound a z : ℕ) : ℕ := z ^ (a + 1) + (E + 1) ^ n * finite_permutation_bound * 2 ^ E + 1

def exponent_growth_step : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, H, _ => H
  | n + 1, s, e, H, a =>
    exponent_growth_step n (s * (e + 1)) e H a +
      s * elimination_bound_1 n (elimination_bound_2 s e) (recursive_height_bound_2 s n e H) e a

def elimination_step_bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, _ => 0
  | n + 1, s, e, H, a, z =>
    elimination_step_bound n (s * (e + 1)) e H a z +
      permutation_polynomial_bound n (elimination_bound_2 s e) (recursive_height_bound_2 s n e H) a z

def succ_add_basis_allowance (r A : ℕ) : ℕ := r + 1 + A

def twice_rank_sq_mul_augmented_bound (r A : ℕ) : ℕ := 2 * r ^ 2 * (2 + A)

def uniform_iteration_bound (C : ℕ → ℕ → ℕ → ℕ → ℕ) (s J : ℕ) : ℕ := C J (J ^ J) s 0 + J * J

def scaled_auxiliary_rank_bound (r A a : ℕ) : ℕ :=
  r * (2 * r * (a + 1) * (3 * (succ_add_basis_allowance r A + succ_add_basis_allowance 1 2) + twice_rank_sq_mul_augmented_bound r A + 1))

def framed_iteration_bound (C : ℕ → ℕ → ℕ → ℕ → ℕ) (r a J : ℕ) : ℕ :=
  3 ^ (4 + 2 * J * J + ∑ s ∈ range (r + 1), uniform_iteration_bound C s J) + (J + 1) ^ (2 * (a + 1))

def rank_degree_bound (r b : ℕ) : ℕ := 18 * (r + 1) * (b + 1)

def framed_exponent_bound_2 (r A a b : ℕ) : ℕ := 6 * scaled_auxiliary_rank_bound r A a * (b + 1) + 1

def multivariate_growth_bound (C : ℕ → ℕ → ℕ → ℕ → ℕ) (r A a b z : ℕ) : ℕ :=
  framed_iteration_bound C r a (framed_exponent_bound_2 r A a b) + z ^ (2 * (a + 1)) +
    (6 * (b + 1) * (scaled_auxiliary_rank_bound r A a + r * framed_exponent_bound_2 r A a b)) ^ (a + 1) +
    framed_exponent_bound_2 r A a b

def recursive_elimination_bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, H, _, _ => H
  | n + 1, e, H, a, b =>
    recursive_elimination_bound n e (uniform_basis_polynomial_height_bound (n + 1) e H) a (4 * b + 3) +
      4 * (b + 1) * exponent_growth_step (n + 1) 2 e (uniform_basis_polynomial_height_bound (n + 1) e H) a +
      4 * (b + 1) * exponent_growth_step (n + 1) 2 (exponent_degree_bound e)
        (coefficient_height_bound_2 n e (uniform_basis_polynomial_height_bound (n + 1) e H)) a +
      rank_degree_bound e (4 * b + 3)

def iterated_elimination_bound (C : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | n + 1, e, H, a, b =>
    iterated_elimination_bound C n e (uniform_basis_polynomial_height_bound (n + 1) e H) a (4 * b + 3) +
      elimination_step_bound (n + 1) 2 e (uniform_basis_polynomial_height_bound (n + 1) e H) a (recursive_elimination_bound (n + 1) e H a b) +
      elimination_step_bound (n + 1) 2 (exponent_degree_bound e) (coefficient_height_bound_2 n e (uniform_basis_polynomial_height_bound (n + 1) e H)) a
        (recursive_elimination_bound (n + 1) e H a b) +
      multivariate_growth_bound C e (e + 1) a (4 * b + 3) (recursive_elimination_bound (n + 1) e H a b) +
      (e + 1) ^ (n + 1) * uniform_basis_polynomial_height_bound (n + 1) e H + 2

def uniform_basis_bound_parameter (C : ℕ → ℕ → ℕ → ℕ → ℕ) (n e H k a b : ℕ) : ℕ :=
  iterated_elimination_bound C n e H a (3 * b + 2) +
    (6 * n * (b + 1) * 4 ^ (k * recursive_elimination_bound n e H a (3 * b + 2)) + 1) ^ (a + 1)

end Corollaries_1.power_nonresonance
