import P.LeadingTermEqNegSumOfRoot_M15463

noncomputable section

open NumberField Module Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.weighted_order_bound
open DenseRationalPlaceSystem

namespace number_field_integrality_condition_10

theorem norm_difference_mul_denominators {x y : ℂ} (hx : 1 - x ^ 2 ≠ 0) (hy : 1 - y ^ 2 ≠ 0) :
    ‖complex_polynomial_value x - complex_polynomial_value y‖ * (‖1 - x ^ 2‖ * ‖1 - y ^ 2‖) = 2 * (‖x - y‖ * ‖x + y‖) := by
  have h : (complex_polynomial_value x - complex_polynomial_value y) * ((1 - x ^ 2) * (1 - y ^ 2)) = 2 * ((x - y) * (x + y)) := by
    unfold complex_polynomial_value
    field_simp
    ring
  simpa using congrArg norm h

theorem prod_pairwise_dist_sq_eq_prod_dist {d : ℕ} (w : Fin d → ℂ) :
    ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2 = ∏ i, ∏ j ∈ Finset.univ.erase i, ‖w i - w j‖ := by
  simpa using (congrArg norm (finite_polynomial_statement.ord_106 w)).symm

variable {n : ℕ} {t : ℂ} {z : Fin (n + 1) → ℂ}

theorem norm_product_identity_of_parameter (hn : 0 < n) (he : Even n) (ht : t ≠ 0)
    (hz : lift n t = ∏ i, (X - C (z i))) (i : Fin (n + 1)) :
    (∏ j ∈ Finset.univ.erase i, ‖complex_polynomial_value (z i) - complex_polynomial_value (z j)‖) * ‖1 - z i ^ 2‖ ^ n * (4 * ‖t‖) * ‖z i‖ *
      ‖1 + z i‖ ^ 2 = ‖1 - z i ^ 2‖ * (2 ^ (n + 1) * ‖t‖ ^ 2) * ‖n + 2 * z i - n * z i ^ 2‖ := by
  have h := Finset.prod_congr (s₁ := Finset.univ.erase i) rfl fun j _ =>
    norm_difference_mul_denominators (one_sub_root_sq_ne_zero ht hz i) (one_sub_root_sq_ne_zero ht hz j)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h
  have h1 := prod_norm_one_sub_root_sq hz
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h1
  have h2 := prod_norm_root_add hn he ht hz i
  have h3 := prod_norm_root_sub hz i
  rw [← h1]
  linear_combination (‖1 - z i ^ 2‖ * ‖z i‖ * ‖1 + z i‖ ^ 2) * h +
    (‖1 - z i ^ 2‖ * 2 ^ n * (‖z i‖ * ‖1 + z i‖ * ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖)) * h2 +
    (‖1 - z i ^ 2‖ * 2 ^ n * (2 * ‖t‖)) * h3

theorem vandermonde_norm_sq_product (hn : 0 < n) (he : Even n) (ht : t ≠ 0) (hz : lift n t = ∏ i, (X - C (z i))) :
    ‖t‖ * 4 ^ (2 * n + 1) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖complex_polynomial_value (z i) - complex_polynomial_value (z j)‖ ^ 2 =
      (2 ^ (n + 1)) ^ (n + 1) * ∏ i, ‖n + 2 * z i - n * z i ^ 2‖ := by
  have h := Finset.prod_congr (s₁ := Finset.univ) rfl fun i _ => norm_product_identity_of_parameter hn he ht hz i
  simp only [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    prod_norm_roots hn hz, prod_norm_one_add_roots hz, prod_norm_one_sub_root_sq hz] at h
  have h0 : 4 * ‖t‖ ^ (2 * n + 3) ≠ 0 := by positivity
  rw [prod_pairwise_dist_sq_eq_prod_dist fun i => complex_polynomial_value (z i)]
  apply mul_left_cancel₀ h0
  linear_combination h

end number_field_integrality_condition_10

end w_arith.PolynomialLinearAlgebra_1.weighted_order_bound
