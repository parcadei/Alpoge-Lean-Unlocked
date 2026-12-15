import P.FinitePlaceNatCastLeOne_M62437
import P.FinitePolynomialStatement_M53667

noncomputable section

open NumberField Module Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.weighted_order_bound
open DenseRationalPlaceSystem

namespace theta_polynomial_distinct_linear_factors

variable {K : Type} [Field K]

theorem degree_linear_pow_lt_succ (n : ℕ) (u : K) : ((C ((n : K) ^ n) + C u * X) ^ n).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
  have h : ((C ((n : K) ^ n) + C u * X) ^ n).natDegree ≤ n := by
    refine natDegree_pow_le.trans ?_
    have : (C ((n : K) ^ n) + C u * X).natDegree ≤ 1 := by
      rw [add_comm]
      exact natDegree_linear_le
    simpa using Nat.mul_le_mul_left n this
  exact (degree_le_of_natDegree_le h).trans_lt (by exact_mod_cast n.lt_succ_self)

theorem theta_coordinate_products_eval (n : ℕ) (u x : K) : (theta_coordinate_products n u).eval x = x ^ (n + 1) + ((n : K) ^ n + u * x) ^ n := by
  simp [theta_coordinate_products]

theorem theta_derivative_identity {n : ℕ} (hn : 0 < n) (u x : K) (hx : (theta_coordinate_products n u).eval x = 0) :
    ((n : K) ^ n + u * x) * (derivative (theta_coordinate_products n u)).eval x = x ^ n * ((n + 1) * (n : K) ^ n + u * x) := by
  rw [theta_coordinate_products_eval] at hx
  have hd : (derivative (theta_coordinate_products n u)).eval x = (n + 1) * x ^ n + n * ((n : K) ^ n + u * x) ^ (n - 1) * u := by
    simp [theta_coordinate_products, derivative_pow]
  have hp : ((n : K) ^ n + u * x) * ((n : K) ^ n + u * x) ^ (n - 1) = ((n : K) ^ n + u * x) ^ n :=
    mul_pow_sub_one hn.ne' _
  rw [hd]
  linear_combination (n : K) * u * hp + (n : K) * u * hx

variable {n : ℕ} {u : K} {α : Fin (n + 1) → K}

theorem prod_affine_roots_eq (h : theta_coordinate_products n u = ∏ i, (X - C (α i))) (c : K) :
    ∏ i, (c + u * α i) = c ^ (n + 1) + (-u) ^ (n + 1) * ((n : K) ^ n - c) ^ n := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have he := theta_coordinate_products_eval n u (-c / u)
  have h₁ : u * (-c / u) = -c := by field_simp
  have h₂ : ∀ i, c + u * α i = -u * (-c / u - α i) := fun i => by linear_combination h₁
  have h₃ : c ^ (n + 1) = (-u) ^ (n + 1) * (-c / u) ^ (n + 1) := by rw [← mul_pow, neg_mul, h₁, neg_neg]
  rw [h, eval_prod, h₁, ← sub_eq_add_neg] at he
  simp only [eval_sub, eval_X, eval_C] at he
  simp only [h₂]
  rw [Finset.prod_mul_distrib, he, h₃]
  simp [mul_add]

theorem sq_prod_theta_roots (h : theta_coordinate_products n u = ∏ i, (X - C (α i))) : (∏ i, α i) ^ 2 = (((n : K) ^ n) ^ n) ^ 2 := by
  have he := theta_coordinate_products_eval n u 0
  rw [h, eval_prod] at he
  simp only [eval_sub, eval_X, eval_C, zero_sub, mul_zero, add_zero, zero_pow n.succ_ne_zero, zero_add] at he
  rw [← he, ← Finset.prod_pow, ← Finset.prod_pow]
  simp

theorem squared_vandermonde_formula [CharZero K] (hn : 0 < n) (h : theta_coordinate_products n u = ∏ i, (X - C (α i))) :
    (∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2) ^ 2 = (n ^ n ^ 3 * (u ^ (n + 1) - (n + 1) ^ (n + 1))) ^ 2 := by
  have ha : ((n : K) ^ n) ^ (n + 1) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.2 hn.ne'))
  have scaled_root_bound : ∀ i, (theta_coordinate_products n u).eval (α i) = 0 := fun i => by
    rw [h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have key : ∏ i, (((n : K) ^ n + u * α i) * ∏ j ∈ Finset.univ.erase i, (α i - α j)) =
      ∏ i, (α i ^ n * ((n + 1) * (n : K) ^ n + u * α i)) := Finset.prod_congr rfl fun i _ => by
    rw [← theta_derivative_identity hn u _ (scaled_root_bound i), h, finite_polynomial_statement.eval_derivative_prod_linear_2]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_affine_roots_eq h, prod_affine_roots_eq h, Finset.prod_pow,
    finite_polynomial_statement.ord_106, sub_self, zero_pow hn.ne', mul_zero, add_zero] at key
  have hs : ((n + 1) * (n : K) ^ n) ^ (n + 1) + (-u) ^ (n + 1) * ((n : K) ^ n - (n + 1) * (n : K) ^ n) ^ n =
      ((n : K) ^ n) ^ (n + 1) * ((n + 1) ^ (n + 1) - u ^ (n + 1)) := by
    have h₁ : (n : K) ^ n - (n + 1) * (n : K) ^ n = -(n * (n : K) ^ n) := by ring
    rw [h₁, pow_succ (-u), mul_right_comm, ← mul_pow, neg_mul_neg, mul_pow, mul_pow, mul_pow]
    ring
  rw [hs, mul_left_comm ((∏ i, α i) ^ n)] at key
  have key₂ := congrArg (· ^ 2) (mul_left_cancel₀ ha key)
  simp only [mul_pow] at key₂
  rw [← pow_mul (-1 : K), mul_comm _ 2, pow_mul (-1 : K), neg_one_sq, one_pow, one_mul, ← pow_mul (∏ i, α i),
    mul_comm n 2, pow_mul (∏ i, α i), sq_prod_theta_roots h] at key₂
  rw [key₂]
  ring

end theta_polynomial_distinct_linear_factors

theorem number_field_integrality_property_1 : integral_height_condition_11 := by
  intro hD n F _ _ u hn
  have hm : (theta_coordinate_products n u).Monic := monic_X_pow_add (theta_polynomial_distinct_linear_factors.degree_linear_pow_lt_succ n u)
  have hd : (theta_coordinate_products n u).natDegree = n + 1 := by
    rw [theta_coordinate_products, natDegree_add_eq_left_of_degree_lt (by simpa using theta_polynomial_distinct_linear_factors.degree_linear_pow_lt_succ n u), natDegree_X_pow]
  let E := (theta_coordinate_products n u).SplittingField
  have : NumberField E := NumberField.of_module_finite F E
  obtain ⟨α, hα⟩ := monic_eq_prod_linear_of_splits (hm.map (algebraMap F E)) (SplittingField.splits (theta_coordinate_products n u))
    (by rw [hm.natDegree_map, hd])
  have hdisc := (hD F E (theta_coordinate_products n u) (n + 1) α hm.ne_zero (root_family_of_factorization hm hα)).2
  rw [hm.leadingCoeff, map_one, one_pow, one_mul] at hdisc
  rw [map_101] at hα
  have hsq : (theta_coordinate_products n u).discr ^ 2 = (n ^ n ^ 3 * (u ^ (n + 1) - (n + 1) ^ (n + 1))) ^ 2 := by
    apply (algebraMap F E).injective
    rw [map_pow, hdisc, theta_polynomial_distinct_linear_factors.squared_vandermonde_formula hn hα]
    simp
  refine ⟨hm, hd, hsq, fun hu => ⟨E, inferInstance, inferInstance, inferInstance, α, ?_, hα⟩⟩
  have eva_108 : algebraMap F E (theta_coordinate_products n u).discr ≠ 0 := by
    rw [_root_.map_ne_zero, ← sq_eq_zero_iff.ne, hsq]
    exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hn.ne')) (sub_ne_zero.2 hu))
  rw [hdisc] at eva_108
  refine Function.Injective.of_lt_imp_ne fun i j hij he => eva_108 ?_
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_Ioi.2 hij) (by simp [he]))

end w_arith.PolynomialLinearAlgebra_1.weighted_order_bound
