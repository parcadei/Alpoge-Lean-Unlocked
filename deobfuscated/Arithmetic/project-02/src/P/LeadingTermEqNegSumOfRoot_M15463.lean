import P.FinitePlaceNatCastLeOne_M62437
import P.FinitePolynomialStatement_M53667

noncomputable section

open NumberField Module Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.weighted_order_bound
open DenseRationalPlaceSystem

namespace number_field_integrality_condition_10

def lift (n : ℕ) (t : ℂ) : ℂ[X] := X ^ n * (1 + X) - C t * (1 - X)

def complex_polynomial_value (z : ℂ) : ℂ := (1 + z ^ 2) / (1 - z ^ 2)

theorem exists_lift_linear_factorization {n : ℕ} (hn : 0 < n) (t : ℂ) :
    ∃ z : Fin (n + 1) → ℂ, lift n t = ∏ i, (X - C (z i)) := by
  have h : lift n t = X ^ (n + 1) + (X ^ n - C t * (1 - X)) := by unfold lift; ring
  have hlt : (X ^ n - C t * (1 - X) : ℂ[X]).degree < (n + 1 : ℕ) := by
    have : (X ^ n - C t * (1 - X) : ℂ[X]).natDegree ≤ n := by
      compute_degree
      omega
    exact (degree_le_of_natDegree_le this).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  refine monic_eq_prod_linear_of_splits (h ▸ monic_X_pow_add hlt) (IsAlgClosed.splits _) ?_
  rw [h, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

variable {n : ℕ} {t : ℂ} {z : Fin (n + 1) → ℂ}

theorem prod_sub_eq_lift_eval (hz : lift n t = ∏ i, (X - C (z i))) (x : ℂ) :
    ∏ i, (x - z i) = x ^ n * (1 + x) - t * (1 - x) := by
  simpa [lift, eval_prod] using (congrArg (eval x) hz).symm

theorem leading_term_eq_neg_sum_of_root_1 (hz : lift n t = ∏ i, (X - C (z i))) (i : Fin (n + 1)) :
    z i ^ n * (1 + z i) = t * (1 - z i) := by
  rw [← sub_eq_zero, ← prod_sub_eq_lift_eval hz]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

theorem prod_norm_roots (hn : 0 < n) (hz : lift n t = ∏ i, (X - C (z i))) : ∏ i, ‖z i‖ = ‖t‖ := by
  simpa [hn.ne'] using congrArg norm (prod_sub_eq_lift_eval hz 0)

theorem prod_norm_one_sub_roots (hz : lift n t = ∏ i, (X - C (z i))) : ∏ i, ‖1 - z i‖ = 2 := by
  have h := congrArg norm (prod_sub_eq_lift_eval hz 1)
  rw [norm_prod] at h
  rw [h]
  norm_num

theorem prod_norm_one_add_roots (hz : lift n t = ∏ i, (X - C (z i))) : ∏ i, ‖1 + z i‖ = 2 * ‖t‖ := by
  have h := congrArg norm (prod_sub_eq_lift_eval hz (-1))
  rw [norm_prod] at h
  rw [Finset.prod_congr rfl fun i _ => (norm_neg (1 + z i)).symm]
  simp only [neg_add', h]
  norm_num [mul_comm]

theorem prod_norm_one_sub_root_sq (hz : lift n t = ∏ i, (X - C (z i))) : ∏ i, ‖1 - z i ^ 2‖ = 4 * ‖t‖ := by
  rw [Finset.prod_congr rfl fun i _ => (show ‖1 - z i ^ 2‖ = ‖1 - z i‖ * ‖1 + z i‖ by
    rw [← norm_mul]; congr 1; ring), Finset.prod_mul_distrib, prod_norm_one_sub_roots hz, prod_norm_one_add_roots hz]
  ring

theorem one_sub_root_sq_ne_zero (ht : t ≠ 0) (hz : lift n t = ∏ i, (X - C (z i))) (i : Fin (n + 1)) :
    1 - z i ^ 2 ≠ 0 := by
  intro h
  have h0 := prod_norm_one_sub_root_sq hz
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, norm_zero])] at h0
  exact ht (by simpa using h0.symm)

theorem lift_root_ne_zero (hn : 0 < n) (ht : t ≠ 0) (hz : lift n t = ∏ i, (X - C (z i))) (i : Fin (n + 1)) :
    z i ≠ 0 := by
  intro h
  have h0 := leading_term_eq_neg_sum_of_root_1 hz i
  rw [h, zero_pow hn.ne'] at h0
  exact ht (by simpa using h0.symm)

theorem prod_norm_root_add (hn : 0 < n) (he : Even n) (ht : t ≠ 0) (hz : lift n t = ∏ i, (X - C (z i)))
    (i : Fin (n + 1)) : ‖1 + z i‖ * ∏ j ∈ Finset.univ.erase i, ‖z i + z j‖ = 2 * ‖t‖ := by
  have h := prod_sub_eq_lift_eval hz (-z i)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), he.neg_pow] at h
  have h1 : (1 + z i) * ∏ j ∈ Finset.univ.erase i, (-z i - z j) = 2 * t := by
    apply mul_left_cancel₀ (lift_root_ne_zero hn ht hz i)
    linear_combination (-(1 + z i) / 2) * h - ((1 - z i) / 2) * leading_term_eq_neg_sum_of_root_1 hz i
  have h2 := congrArg norm h1
  rw [norm_mul, norm_prod, norm_mul, Complex.norm_ofNat] at h2
  rw [← h2]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [← norm_neg, neg_add']

theorem prod_norm_root_sub (hz : lift n t = ∏ i, (X - C (z i))) (i : Fin (n + 1)) :
    ‖z i‖ * ‖1 + z i‖ * ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖ = ‖t‖ * ‖n + 2 * z i - n * z i ^ 2‖ := by
  have h := finite_polynomial_statement.eval_derivative_prod_linear_2 z i
  rw [← hz] at h
  have hx : (X : ℂ[X]) * derivative (lift n t) = C (n : ℂ) * X ^ n * (1 + X) + X ^ n * X + C t * X := by
    rcases n with _ | n
    · simp [lift, mul_add]
    · simp only [lift, derivative_sub, derivative_mul, derivative_X_pow, derivative_add, derivative_one,
        derivative_X, derivative_C, Nat.add_sub_cancel]
      ring
  have h1 := congrArg (eval (z i)) hx
  simp only [eval_mul, eval_add, eval_X, eval_C, eval_pow, eval_one, h] at h1
  rw [← norm_prod, ← norm_mul, ← norm_mul, ← norm_mul]
  congr 1
  linear_combination (1 + z i) * h1 + (n * (1 + z i) + z i) * leading_term_eq_neg_sum_of_root_1 hz i

end number_field_integrality_condition_10

end w_arith.PolynomialLinearAlgebra_1.weighted_order_bound
