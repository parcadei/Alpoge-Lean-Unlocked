import P.SharpPairingEstimates_M04220

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm

namespace pairing_ideal_condition
variable {A : MaskedCoefficientBounds} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem expand_linear_polynomial_difference (C : A.FixedPairDecomposition k R H N z) (v : Fin k) (a b : A.F) : C.E.polynomial_expression_bound_map_of_monomials v (a, b) = a - (N v : A.F) * b := by
  simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, C.E.cast v, C.exists_factorial_unit_threshold_of_std v, cast_int_matrix, PrimeResidues_4.prime_ideal_extension_step]
  ring

theorem exists_common_exceptional_integer (C : A.FixedPairDecomposition k R H N z) {s : A.Pol_101} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) :
    C.E.uniform_polynomial_criterion ((s : A.F), (Q : A.F)) := by
  refine ⟨fun h => (Nat.cast_ne_zero.2 hQ.ne') (congrArg Prod.snd h), fun v => ?_⟩
  rw [expand_linear_polynomial_difference, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem criterion_neg_pair (C : A.FixedPairDecomposition k R H N z) {a b : A.F} (hp : C.E.uniform_polynomial_criterion (a, b)) : C.E.uniform_polynomial_criterion (-a, -b) := by
  refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
  · simpa [Prod.ext_iff] using h
  · rw [expand_linear_polynomial_difference] at h ⊢
    linear_combination -h

theorem valuation_bound_eq_mul (C : A.FixedPairDecomposition k R H N z) : C.E.arithmetic_compatibility_of_three_comparisons = k * R := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, C.range]

theorem integer_matrix_to_field_binary_monomial_row (s : A.Pol_101) (Q e : ℕ) :
    integer_matrix_to_field (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) e) = weighted_atlas_transform.binary_monomial_row ((s : A.F), (Q : A.F)) e := by
  rw [integer_matrix_to_field, weighted_atlas_transform.map_binary_monomial_row]
  simp

theorem map_linear_form_neg (s : A.Pol_101) (Q e : ℕ) :
    integer_matrix_to_field (weighted_atlas_transform.linear_form_mul_matrix (Q : A.Pol_101) (-s) e) = weighted_atlas_transform.linear_form_mul_matrix (Q : A.F) (-(s : A.F)) e := by
  rw [integer_matrix_to_field, weighted_atlas_transform.linear_form_map]
  simp

theorem fin (C : A.FixedPairDecomposition k R H N z) {p : A.F × A.F} (hp : C.E.uniform_polynomial_criterion p) : A.type_a_weight_parity_condition (C.E.exi_113 p) := by
  rw [← C.E.fiber_value_eq_of_criterion hp]
  refine ⟨(C.E.finite_range_level_models.image (·.exi_113 p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [weighted_atlas_transform.Data_1.binary_monomial_pushforward, C.E.fiber_eq_map_binary_monomial_1 _ hp.1]
  exact int_102.GeneratedSublattice.map _ (C.E.generated_polynomial_filtrations (fun v => (C.E.fin v).2) _ _).1

theorem integral_filtration_double_weight (C : A.FixedPairDecomposition k R H N z) {p : A.F × A.F} (hp : C.E.uniform_polynomial_criterion p) : weighted_atlas_transform.is_bounded_integral_filtration (C.E.exi_113 p) (k * R) := by
  rw [← C.E.fiber_value_eq_of_criterion hp, ← valuation_bound_eq_mul C]
  exact C.E.integral_filtration_at_infty hp.1

theorem mul_volume_ball_le_lintegral_of_circle_average (C : A.FixedPairDecomposition k R H N z) {p : A.F × A.F} (hp : C.E.uniform_polynomial_criterion p) : (C.E.exi_113 p).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (z v).mul_volume_ball_le_lintegral_of_circle_average := by
  rw [← C.E.fiber_value_eq_of_criterion hp, C.E.projection_weight_eq_sum_1 hp.1]
  simp [C.scaled_pair_sum]

theorem inf_binary_row_kernel (C : A.FixedPairDecomposition k R H N z) {s : A.Pol_101} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) (j : ℕ) :
    C.E.map_111 (j + 1) ⊓ int_102.Sub.exi_108 (integer_matrix_to_field (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1))) (⊥ : A.M.Sub Unit) =
      (C.E.map_111 j).map (integer_matrix_to_field (weighted_atlas_transform.linear_form_mul_matrix (Q : A.Pol_101) (-s) j)) := by
  have hp := exists_common_exceptional_integer C hs hQ
  rw [integer_matrix_to_field_binary_monomial_row, map_linear_form_neg, weighted_atlas_transform.binary_monomial_bound_of_ne_zero hp.1, ← C.E.pullback_degree_filtration_eq (criterion_neg_pair C hp) j, int_102.Sub.map_inf_preimage_eq,
    inf_comm]

theorem binary_monomial_row_succ (C : A.FixedPairDecomposition k R H N z) {s : A.Pol_101} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) (j : ℕ) :
    (C.E.map_111 (j + 1)).map (integer_matrix_to_field (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1))) =
      (projective_interpolant C s Q).step ((k * R : ℕ) - (j : ℝ)) := by
  have hp := exists_common_exceptional_integer C hs hQ
  have idx : C.E.exists_common_coordinate_indexing ((k * R : ℕ) - (j : ℝ)) = j + 1 := by
    rw [weighted_atlas_transform.Data_1.exists_common_coordinate_indexing, valuation_bound_eq_mul, show ((k * R : ℕ) - j : ℝ) = ((k * R - j : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  rw [projective_interpolant, C.E.step_eq_map_binary_monomial hp, integer_matrix_to_field_binary_monomial_row]
  exact congrArg (fun e => (C.E.map_111 e).map (weighted_atlas_transform.binary_monomial_row ((s : A.F), (Q : A.F)) e)) idx.symm

private theorem sum_triangular_eq_weighted_sum_1 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem integral_test_step_identity (C : A.FixedPairDecomposition k R H N z) {p : A.F × A.F} (hp : C.E.uniform_polynomial_criterion p) :
    ∑ j ∈ Finset.range (2 * (k * R)), (Fin_101.eta_100 (C.E.map_111 j) - j * Fin_101.eta_100 ((C.E.exi_113 p).step ((k * R : ℕ) - (j : ℝ)))) =
      isi_100 (C.E.exi_113 p) ^ 2 - (k * R : ℝ) ^ 2 := by
  simp only [C.E.finite_fiber_of_ne_zero hp.1, C.E.fiber_value_eq_of_criterion hp, valuation_bound_eq_mul C]
  rw [(integral_filtration_double_weight C hp).norm_sq_eq_step_sum, A.paired_integrals_eq_diagonal, mul_one, Finset.sum_sub_distrib, sum_triangular_eq_weighted_sum_1, ← Finset.sum_sub_distrib]
  push_cast
  rw [add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ => by ring

end pairing_ideal_condition

theorem ideal_arithmetic_criterion : pairing_ideal_condition := fun _ _ _ _ _ _ C _ _ hs hQ =>
  have hp := pairing_ideal_condition.exists_common_exceptional_integer C hs hQ
  ⟨pairing_ideal_condition.fin C hp, pairing_ideal_condition.integral_filtration_double_weight C hp, pairing_ideal_condition.mul_volume_ball_le_lintegral_of_circle_average C hp,
    fun j => ⟨pairing_ideal_condition.inf_binary_row_kernel C hs hQ j, pairing_ideal_condition.binary_monomial_row_succ C hs hQ j⟩, pairing_ideal_condition.integral_test_step_identity C hp⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
