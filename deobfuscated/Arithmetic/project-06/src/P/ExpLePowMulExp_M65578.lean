import P.NormKroneckerEqMul_M89961
import P.FgAdjoinAndIsTranscendenceBasis_M80410
import P.WeightedHomogeneousPow_M68125
import P.MemBinaryPadicWeightFiltrationOfLe_M60646

noncomputable section
namespace w_arith.IntegralPoints_1
open Polynomial Ari_102.Pri_101.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open D (block_matrix_data block_matrix_eval block_derivation not_independent_of_single_generator witt_constant_coeff_1 scalar_tower_polynomial_comparison block_polynomial_hom witt_coordinate_array weighted_homogeneous_pow mem_binary_padic_weight_filtration_of_le)

namespace mv_polynomial_relation_2

theorem combine_iterate_bounds {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * (galois_double_theta_translate a N + 1 + 2 * N * (degree_sum_le_cubic_bound a N + 1)) + 2 * N * (galois_double_theta_translate a N + 1 + degree_sum_le_cubic_bound a N) ≤ polynomial_degree_bound_1 a N ∧ 30 * a * N ^ 2 ≤ polynomial_degree_bound_1 a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  simp only [galois_double_theta_translate, cross_ratios_in_subfield, degree_sum_le_cubic_bound, polynomial_degree_bound_1, show M + 2 - 1 = M + 1 from rfl]
  constructor <;> ring_nf <;> omega

theorem exp_le_pow_mul_exp (p : ℕ) {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    p * (2 * N * (degree_sum_le_cubic_bound a N + 1)) ≤ cross_ratios_in_subfield a N * (2 * N * canonical_transform p a N + 2 * N * shifted_commutator_sandwich_eq_zero p N) := by
  have hk : p ≤ 8 * N * shifted_commutator_sandwich_eq_zero p N := by
    have h1 := Nat.div_add_mod (p + 8 * N - 1) (8 * N)
    have h2 := Nat.mod_lt (p + 8 * N - 1) (show 0 < 8 * N by omega)
    unfold shifted_commutator_sandwich_eq_zero
    omega
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  generalize shifted_commutator_sandwich_eq_zero p (M + 1) = k at hk ⊢
  have h2 : p * (2 * a * M + 1) ≤ cross_ratios_in_subfield a (M + 1) * k :=
    calc p * (2 * a * M + 1) ≤ p * (2 * a * (M + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ (8 * (M + 1) * k) * (2 * a * (M + 1)) := Nat.mul_le_mul_right _ hk
      _ = _ := by unfold cross_ratios_in_subfield; ring
  have h3 := Nat.mul_le_mul_left (2 * (M + 1)) h2
  simp only [degree_sum_le_cubic_bound, canonical_transform, Nat.add_sub_cancel]
  nlinarith [h3]

end mv_polynomial_relation_2

open mv_polynomial_relation_2 in
theorem mv_polynomial_relation_holds : mv_polynomial_relation_2 := by
  intro h5 abv_100 h7 h_loc_9582 hL h_loc_102 h_loc_17076 hP hF hW a N l p _ hp G m0 ζ hG
  have ha : 1 ≤ a := hG.data.a1
  have hN : 2 ≤ N := hG.data.N2
  have h_le_6153 : 30 * a * N ^ 2 < p := (combine_iterate_bounds ha hN).2.trans_lt hp
  obtain ⟨h_loc_6245, h_prime, exi_115, house_zero_2, exists_weighted_homogeneous_monic_relation, h_loc_16210⟩ := hW p (padic_matrix_set_transform p) a N G m0 ζ
  replace exists_weighted_homogeneous_monic_relation := exists_weighted_homogeneous_monic_relation ha (by omega)
  obtain ⟨C0, analytic_geometry, hc0, hc1⟩ := h7 p (padic_matrix_set_transform p) a N G hG.shape
  obtain ⟨b, h_loc_19655⟩ := h_loc_9582 p (padic_matrix_set_transform p) a N l _ C0 hG.data hG.minimal_relation_of_independent_eval analytic_geometry
  have hdl := hG.data.R 1 (one_dvd _) (one_dvd _)
  have hdisc : (isi_100 (G.map (mapRingHom witt_constant_coeff_1)) (derivative (G.map (mapRingHom witt_constant_coeff_1)))).eval
    (witt_coordinate_array ζ (0, 0) / witt_coordinate_array ζ (2, 0) ^ (2 * N)) ≠ 0 := hG.scaled_ball_mean_le_integral
  generalize isi_100 (G.map (mapRingHom witt_constant_coeff_1)) (derivative (G.map (mapRingHom witt_constant_coeff_1))) = Δ at h_loc_19655 hdl hdisc
  generalize G.map (mapRingHom witt_constant_coeff_1) = minpoly_estimate at h_loc_19655 analytic_geometry hc0 hc1
  have h_ne_zero_699 := hc0 ▸ house_zero_2 (hG.rel 0) 0 (by norm_num)
  have polynomial_condition_6 := hc1 ▸ house_zero_2 (hG.rel 0) 1 (by norm_num)
  have hx : witt_coordinate_array ζ (0, 0) ≠ 0 := hG.x0
  have hw : witt_coordinate_array ζ (2, 0) ≠ 0 := hG.wei_121
  obtain ⟨h_arg_12129, h_loc_18451, h_arg_7061, h_arg_9909, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := hL p (padic_matrix_set_transform p) a N minpoly_estimate b Δ C0 h_loc_19655 analytic_geometry
  obtain ⟨hat, hg⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings _ h_ne_zero_699 hw hdisc
  obtain ⟨q, qs, definable_chart_fiber_condition, R, R', h_loc_4793, h_loc_22687, eva_108⟩ := h5 (padic_matrix_set_transform p) p a N _ b _ _ h_loc_19655 h_le_6153 _ _
    (MvPolynomial.eval (witt_coordinate_array ζ) (lead p (2 * N) 0) / witt_coordinate_array ζ (2, 0) ^ (p * (2 * N + 1))) hat hdisc
  have h_le_4991 : WeightedIrreducibilityBounds p a N Δ 0 R R' :=
    ⟨(D.number_field_polynomial_hypothesis_holds_3 (padic_matrix_set_transform p) a).2.2.1 _ _ _ (by omega) h_loc_22687.1, (D.number_field_polynomial_hypothesis_holds_3 (padic_matrix_set_transform p) a).2.2.1 _ _ _ (by omega) h_loc_22687.2⟩
  obtain ⟨q', h_arg_14021, h_arg_8318, ρ, -, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient, d1, d2, d3⟩ := abv_100 (padic_matrix_set_transform p) p a N _ b _ _ h_loc_19655 h_le_6153 q qs definable_chart_fiber_condition R R' h_loc_4793 h_le_4991
  obtain ⟨h_loc_6632, h_loc_25165, h_arg_7861⟩ := h_loc_102 p (padic_matrix_set_transform p) a N minpoly_estimate b Δ C0 h_loc_19655 analytic_geometry h_le_6153 q' h_arg_14021 h_arg_8318 ρ R R' h_loc_22687 tez_100 twm_100 analytic_tensor_entry invariant_period_coefficient d1 d2 d3
  have h_ne_zero_983 := h_arg_7861 _ h_ne_zero_699 polynomial_condition_6 hw eva_108
  have hg0 : block_derivation p (padic_matrix_set_transform p) (block_matrix_eval (padic_matrix_set_transform p) (ternary_polynomial_lift a N minpoly_estimate)) ≠ 0 := fun h => hg (by rw [h, map_zero])
  obtain ⟨h_loc_15054, α, β, height_ratio_le, hα, hβ⟩ := h_loc_17076 p (padic_matrix_set_transform p) a N (cross_ratios_in_subfield a N) (a * N * (N - 1)) (degree_sum_le_cubic_bound a N + 1) Δ h_loc_19655.ne h_loc_19655.nat_degree_discriminant
  have e1 : 2 * N * (a * (N - 1)) + exponent_triple a N 1 = 2 * N * (a * N) := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    simp only [exponent_triple, Nat.add_sub_cancel, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  obtain ⟨V, A, inverse_matrix_relations, decode_assignment, hV, h_arg_11499, h_loc_21031, hA, h_loc_1940, number_field_polynomial_4⟩ := hP p (padic_matrix_set_transform p) (exponent_triple a N) _ _ _ _ (cross_ratios_in_subfield a N) _ _ _ _ _ rfl hg0 h_arg_12129
    h_loc_18451 (e1 ▸ h_arg_7061) (e1 ▸ h_arg_9909) h_loc_6632 h_loc_15054 h_loc_25165 (exp_le_pow_mul_exp p ha hN)
  have e2 : cross_ratios_in_subfield a N * (2 * N * canonical_transform p a N) + 2 * p * (2 * N * (a * (N - 1))) = p * (2 * N * degree_sum_le_cubic_bound a N) := by
    unfold degree_sum_le_cubic_bound canonical_transform; ring
  rw [e2] at hV hA h_loc_1940 number_field_polynomial_4
  obtain ⟨u, hu⟩ : ∃ u, cross_ratios_in_subfield a N * Δ.natDegree = u + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.mul_ne_zero (by unfold cross_ratios_in_subfield; positivity) (by omega))
  obtain ⟨v, wed_100⟩ : ∃ v, cross_ratios_in_subfield a N * (a * N * (N - 1)) = u + 1 + v :=
    Nat.exists_eq_add_of_le (hu ▸ Nat.mul_le_mul_left _ h_loc_19655.nat_degree_discriminant)
  have h_le_2234 : galois_double_theta_translate a N = u + 1 + v + degree_sum_le_cubic_bound a N := by unfold galois_double_theta_translate; rw [wed_100]
  have spe_100 : p * cross_ratios_in_subfield a N * (2 * N * Δ.natDegree) = p * (2 * N * (u + 1)) := by rw [← hu]; ring
  rw [spe_100] at hA h_loc_1940 number_field_polynomial_4
  rw [wed_100, hu, show u + 1 + v + (degree_sum_le_cubic_bound a N + 1) - (u + 1) = v + degree_sum_le_cubic_bound a N + 1 by omega] at hα
  rw [wed_100] at hβ height_ratio_le
  rw [show p * (2 * N * (u + 1)) + p * (2 * N * degree_sum_le_cubic_bound a N) - p * (2 * N * (degree_sum_le_cubic_bound a N + 1)) = p * (2 * N * u) from
    Nat.sub_eq_of_eq_add (by ring)] at hA
  have h_analytic_3 := weighted_homogeneous_pow hα p
  have h_loc_15897 : (α ^ p * A + β ^ p * V).IsWeightedHomogeneous (norm_kronecker_eq_mul (exponent_triple a N) p) (p * (2 * N * galois_double_theta_translate a N)) := by
    refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
    · convert h_analytic_3.mul hA using 1
      rw [h_le_2234]; ring
    · convert (weighted_homogeneous_pow hβ p).mul hV using 1
      rw [h_le_2234]; ring
  have h_loc_19951 : MvPolynomial.X (2, 0) ^ (p * (2 * N * (degree_sum_le_cubic_bound a N + 1))) * (α ^ p * A + β ^ p * V) =
      V * (MvPolynomial.X (0, 0) ^ p) ^ (galois_double_theta_translate a N + 1) + -(α ^ p * inverse_matrix_relations) * block_matrix_eval (padic_matrix_set_transform p) (ternary_polynomial_lift a N minpoly_estimate) ^ p +
        -(α ^ p * decode_assignment) * singleton_height_bound_iff p a N minpoly_estimate C0 := by
    have h := congrArg (· ^ p) height_ratio_le
    simp only [add_pow_char, mul_pow, ← pow_mul] at h
    rw [mul_comm (cross_ratios_in_subfield a N) p, mul_comm (2 * N * (degree_sum_le_cubic_bound a N + 1)) p, mul_comm _ p] at h
    rw [← pow_mul, h_le_2234, add_assoc (u + 1 + v), h]
    linear_combination (-α ^ p) * h_loc_21031
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_loc_11972 : ∀ (e : ℕ) (E : block_matrix_data (padic_matrix_set_transform p)), E.IsWeightedHomogeneous (norm_kronecker_eq_mul (exponent_triple a N) p) e →
      e ≤ p * (2 * N * (galois_double_theta_translate a N + 1 + degree_sum_le_cubic_bound a N)) →
      block_polynomial_hom (padic_matrix_set_transform p) E ∈ weight_filtration_1 p not_independent_of_single_generator (padic_matrix_set_transform p) 1 ((2 * N * (galois_double_theta_translate a N + 1 + degree_sum_le_cubic_bound a N) : ℕ) : ℝ) := by
    intro e E hE he
    refine mem_binary_padic_weight_filtration_of_le (exists_weighted_homogeneous_monic_relation e E hE).2 ?_
    rw [div_le_iff₀ hp0, mul_comm]
    exact_mod_cast he
  have hE : ∀ {E : block_matrix_data (padic_matrix_set_transform p)} {j : ℕ}, E.IsWeightedHomogeneous (norm_kronecker_eq_mul (exponent_triple a N) p)
      (p * (2 * N * (u + 1)) + p * (2 * N * degree_sum_le_cubic_bound a N) - j) →
      block_polynomial_hom (padic_matrix_set_transform p) (-(α ^ p * E)) ∈ weight_filtration_1 p not_independent_of_single_generator (padic_matrix_set_transform p) 1 ((2 * N * (galois_double_theta_translate a N + 1 + degree_sum_le_cubic_bound a N) : ℕ) : ℝ) := by
    intro E j hE
    rw [map_neg]
    refine neg_mem (h_loc_11972 _ _ (h_analytic_3.mul hE) ((Nat.add_le_add_left (Nat.sub_le _ _) _).trans (le_of_eq ?_)))
    rw [h_le_2234]; ring
  have h_loc_13041 := h_loc_11972 _ _ h_loc_15897 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  have heq := congrArg (block_polynomial_hom (padic_matrix_set_transform p)) h_loc_19951
  rw [← hc0, ← hc1] at heq
  simp only [map_add (block_polynomial_hom (padic_matrix_set_transform p)) (_ + _), map_add (block_polynomial_hom (padic_matrix_set_transform p)) (V * _), map_mul (block_polynomial_hom (padic_matrix_set_transform p)) (-_),
    map_mul (block_polynomial_hom (padic_matrix_set_transform p)) V, map_mul (block_polynomial_hom (padic_matrix_set_transform p)) (MvPolynomial.X _ ^ _), map_pow] at heq
  rw [h_loc_6245 0 (by norm_num), h_loc_6245 1 (by norm_num), ← h_loc_16210,
    show block_polynomial_hom (padic_matrix_set_transform p) (MvPolynomial.X (2, 0)) = MvPolynomial.X (scalar_tower_polynomial_comparison 2 0) by simp [block_polynomial_hom, D.three_to_five_index]] at heq
  have hk := (combine_iterate_bounds ha hN).1
  refine ⟨block_polynomial_hom _ (α ^ p * A + β ^ p * V), mem_binary_padic_weight_filtration_of_le h_loc_13041 (Nat.cast_le.2 (by omega)), ?_,
    hF p (padic_matrix_set_transform p) (witt_coordinate_pair_2 p (padic_matrix_set_transform p) a N G m0) (witt_constant_coeff_1 m0) _ _ _ _ _ _ _ _ hG.m0' h_prime h_loc_13041
      (h_loc_11972 _ _ hV (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))) (hE h_loc_1940) (hE number_field_polynomial_4) heq (by omega) hk, ?_⟩
  · refine mem_binary_padic_weight_filtration_of_le (exists_weighted_homogeneous_monic_relation _ _ h_loc_15897).1 (le_of_eq ?_)
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    field_simp
  · rw [exi_115]
    intro h
    have h' := congrArg (MvPolynomial.eval (witt_coordinate_array ζ)) h_loc_19951
    rw [map_mul, h, mul_zero] at h'
    simp only [map_add, map_mul, map_pow, h_ne_zero_699, polynomial_condition_6, MvPolynomial.eval_X, zero_pow (Fact.out : p.Prime).ne_zero,
      mul_zero, add_zero, h_arg_11499 _ h_ne_zero_699] at h'
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ h_ne_zero_983)) (pow_ne_zero _ (pow_ne_zero _ hx)) h'.symm

end w_arith.IntegralPoints_1
