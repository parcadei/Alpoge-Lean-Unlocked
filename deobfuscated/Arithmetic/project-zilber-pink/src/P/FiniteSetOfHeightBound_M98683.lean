import P.FgAdjoinAndIsTranscendenceBasis_M38403
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M03807
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.T.H
open Matrix Complex SiegelGeometry
open SiegelGeometry.number_field_prime_condition_16 hiding com_124 bifiltration_and_deriv_compatibility_of_over prime_dvd_of_deriv_eq_zero_of_residue_eq_zero
open smooth_action_condition_1 smooth_action_condition_1.P
variable {g : ℕ}
theorem finite_set_of_height_bound (base : PolynomialMethods.FiniteVariableFamily.absolute_value_hypothesis) (g1 : PolynomialMethods.FiniteVariableFamily.unlikely_intersection_height_bound_2) : backward_orbit_ratio_membership := fun g => by
  classical
  obtain ⟨M₀, m0, H⟩ := base g 1 one_pos
  obtain ⟨M₁, m1, g1⟩ := g1 g
  refine ⟨_, Nat.mul_pos m0 m1, fun M hM hd τ hτ N hN => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := H M hM (dvd_of_mul_right_dvd hd)
  have entry_condition := Nat.mul_pos hM hN
  obtain ⟨-, h_arg_14064, b'⟩ := H _ entry_condition ((dvd_of_mul_right_dvd hd).mul_right N)
  replace g1 := g1 _ entry_condition ((dvd_of_mul_left_dvd hd).mul_right N)
  obtain ⟨j, hj⟩ := fg_adjoin_and_is_transcendence_basis (g := g) M hN
  generalize M * N = Q at *
  have q0 : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 entry_condition.ne'
  have bracket_quadratic_form_le : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 entry_condition.ne'
  refine ⟨((Polynomial.nthRoots (8 * Q ^ 2) (1 : ℂ)).toFinset ×ˢ (.univ : Finset (FiniteRelationWitnesses g Q × FiniteRelationWitnesses g Q))).image fun p =>
    p.1 * (number_field_evaluation_estimate Q τ p.2.1 / number_field_evaluation_estimate Q τ p.2.2), Finset.card_image_le.trans ?_, fun σ f ⟨c, c0, e⟩ i i' => ?_⟩
  · rw [Finset.card_product, show 8 * Q ^ (4 * g + 2) = 8 * Q ^ 2 * (Q ^ (g + g) * Q ^ (g + g)) by ring]
    exact Nat.mul_le_mul ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)) (by simp)
  obtain ⟨τ', u, mk, k, hu, hk⟩ := g1 σ τ hτ
  obtain ⟨t, ht⟩ := exp_ad_and_neg_eq (hk.symm.trans (f _ (K.ex_pow_eq_one_of_integral_mul 1 (by push_cast; field_simp))))
  replace ht : k = 1 + 2 * Q ^ 2 * t := by
    field_simp at ht
    exact_mod_cast ht
  obtain ⟨a, a0, v⟩ := mk.val
  replace v : ∀ i, σ (number_field_evaluation_estimate Q τ i) = a * number_field_evaluation_estimate Q τ' i := fun i => (v Q _ (by positivity) dvd_rfl fun l => (i l : ℕ)).trans (by
    rw [hu, show (fun l => (((fromBlocks (k • 1) 0 0 1 *ᵥ fun l => ((i l : ℕ) : ℤ)) l : ℤ) : ℚ) / Q) = fun l => ((i l : ℕ) : ℚ) / Q +
      (Sum.elim (fun j => 2 * Q * t * (i (.inl j) : ℕ)) 0 l : ℤ) from funext (exists_bounded_eval_multiple q0 ht _), rational_shift_phase, ex_eq_of_sub_even (b := 0) (∑ j, -(t * (i (.inr j) : ℕ) * (i (.inl j) : ℕ))) (by
          simp only [Finset.sum_div, Int.cast_sum, zero_add]
          exact Finset.sum_congr rfl fun j _ => by simp; field_simp), ex_zero_2, one_mul, number_field_evaluation_estimate])
  obtain ⟨γ, -, rfl⟩ := b.sep τ hτ τ' mk.tgt ⟨c / a, div_ne_zero c0 a0, funext fun i => by
    have := congrFun e i
    rw [Function.comp_apply, ← hj, v, hj] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff a0, mul_comm]; exact this⟩
  obtain ⟨π, ζ, map_zeta_ratio_inv_action, -, determinant_product_equations_of_fintype⟩ := b'.mono γ
  obtain ⟨s, -, determinant_product_equations_of_fintype⟩ := determinant_product_equations_of_fintype τ hτ
  obtain ⟨l, hl⟩ := exists_evaluation_ne_zero_1 b' mk.tgt
  have s0 : s ≠ 0 := fun z => hl (by rw [← π.apply_symm_apply l, determinant_product_equations_of_fintype, z, zero_mul, zero_mul])
  refine Finset.mem_image.2 ⟨(ζ (π.symm i) / ζ (π.symm i'), π.symm i, π.symm i'), Finset.mem_product.2 ⟨Multiset.mem_toFinset.2
    ((Polynomial.mem_nthRoots (by positivity)).2 (by rw [div_pow, map_zeta_ratio_inv_action, map_zeta_ratio_inv_action, div_one])), Finset.mem_univ _⟩, ?_⟩
  rw [map_div₀, v, v, mul_div_mul_left _ _ a0, div_mul_div_comm, ← mul_div_mul_left _ _ s0, ← mul_assoc, ← mul_assoc, ← determinant_product_equations_of_fintype, ← determinant_product_equations_of_fintype,
    π.apply_symm_apply, π.apply_symm_apply]
theorem finite_group_action_of_height (base : PolynomialMethods.FiniteVariableFamily.absolute_value_hypothesis) (exists_uniform_fixed_space_bounds : backward_orbit_ratio_membership) : smooth_action_condition_1.siegel_evaluation_bounds_under_symplectic_action := fun g => by
  obtain ⟨M₀, m0, H⟩ := base g 1 one_pos
  obtain ⟨M₁, m1, exists_uniform_fixed_space_bounds⟩ := exists_uniform_fixed_space_bounds g
  refine ⟨_, Nat.mul_pos m0 m1, fun M hM hd => ⟨15 * g + 8 * g * M ^ 2 + 2 + 4 + ((14 * g + 13) * (8 * M ^ 4) + 1 + 8),
    fun τ hτ B N hB hN ⟨_, s, s0, hs⟩ => ?_⟩⟩
  obtain ⟨T, c, o⟩ := exists_uniform_fixed_space_bounds M hM (dvd_of_mul_left_dvd hd) τ hτ (2 * N ^ 4 * M) (by positivity)
  replace hd := dvd_of_mul_right_dvd hd
  obtain ⟨⟨m, hm⟩, 𝒯, b⟩ := H M hM hd
  obtain ⟨m', h_arg_14064, b'⟩ := H (M * N) (by positivity) (hd.mul_right N)
  have a : box_parametrization_principle (2 ^ g * s) (6 * g + B) τ := by
    obtain rfl : M = 2 * (2 * m) := by omega
    exact all (finite_place_chordal_distance_properties.finite_bound_of_coefficient_norm coefficient_norm_estimate base (finite_place_chordal_distance_properties.is_term_conditional_prod coefficient_norm_estimate)) hτ (by omega) s0 fun i => (hs i).padic_complex_valuation_partial_deriv
  have s1 : 2 ^ g * s ≠ 0 := by simp [s0]
  have deformed_anticommutator : 2 ≤ B + N + 2 := by have : (0 : ℝ) ≤ N := N.cast_nonneg; linarith
  have norm_sq_mul_pow_le_sum_of_squares : 3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + 2 * (6 * g + B) ≤ (B + N + 2) ^ (15 * g + 8 * g * M ^ 2 + 2 + 4) := by
    refine le_trans ?_ (map_pow_and_aeval_of_map_mul_right _ 4 deformed_anticommutator)
    have h1 := le_self_pow₀ (one_le_two.trans deformed_anticommutator) four_ne_zero
    have h2 := pow_le_pow_left₀ N.cast_nonneg (show (N : ℝ) ≤ B + N + 2 by linarith) 4
    have h3 : (0 : ℝ) ≤ N := N.cast_nonneg
    generalize (B + N + 2) ^ 4 = y at h1 h2
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ g * M ^ 2 by positivity),
      mul_le_mul_of_nonneg_left (show (N : ℝ) ≤ y by linarith) (show (0 : ℝ) ≤ g by positivity),
      mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ y by linarith) (show (0 : ℝ) ≤ g by positivity)]
  obtain ⟨i₀, n0⟩ := exists_evaluation_ne_zero_1 b hτ
  obtain ⟨j, hj⟩ := fg_adjoin_and_is_transcendence_basis (g := g) M (N := 2 * N ^ 4 * M) (by positivity)
  obtain ⟨κ, hQ, fd, a⟩ := exists_bounded_conjugate_fields (Nat.le_mul_of_pos_right M (by positivity)) (by positivity) hB s0 hs a (hj τ i₀) n0 c o
  replace hQ : κ.Q = 2 * N ^ 4 * M ^ 2 := hQ.trans (by ring)
  have mono : ∀ {x β}, K.BoundedAlgebraicInteger β x → β ≤ (B + N + 2) ^ (15 * g + 8 * g * M ^ 2 + 2 + 4) → BoundedAlgebraicInteger ((B + N + 2) ^ (15 * g + 8 * g * M ^ 2 + 2 + 4 +
      ((14 * g + 13) * (8 * M ^ 4) + 1 + 8))) x := fun h l => .reindex_bounded_family (W.IntegralLinearIndependence.mono h.1 (l.trans (pow_le_pow_right₀ (one_le_two.trans deformed_anticommutator)
    le_self_add))) fd h.2 (sub_le_sub_right (Real.exp_le_exp.2 (le_trans (by
      have h1 := le_self_pow₀ (one_le_two.trans deformed_anticommutator) (n := 8) (by omega)
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ N.cast_nonneg (show (N : ℝ) ≤ B + N + 2 by linarith) 8)
        (show (0 : ℝ) ≤ (14 * g + 13) * (8 * M ^ 4) by positivity)
      have h3 : (0 : ℝ) ≤ N := N.cast_nonneg
      generalize (B + N + 2) ^ 8 = y at h1 h2
      push_cast
      linarith) ((map_pow_and_aeval_of_map_mul_right _ 8 deformed_anticommutator).trans (pow_le_pow_right₀ (one_le_two.trans deformed_anticommutator) le_add_self)))) 1)
  refine ⟨⟨Function.ne_iff.2 (exists_evaluation_ne_zero_1 b' hτ), _, s1, fun i => mono (a _ (fun l => (i l : ℕ) * (2 * N ^ 3 * M)) fun l => by
    rw [hQ]; push_cast; field_simp) (le_trans ?_ norm_sq_mul_pow_le_sum_of_squares)⟩, fun α hα hn => ?_⟩
  · have : (0 : ℝ) ≤ 3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + (6 * g + B) := by positivity
    linarith
  · obtain ⟨s', h0, h1⟩ := K.exists_intermediate_field_with_indep_generators b hM hN hτ s1 a hQ hα hn
    obtain ⟨i, hi⟩ := exists_evaluation_ne_zero_1 b (symplectic_action_mem_and_intertwine nondegenerate_matrix_conditions_hold hα hτ).1
    exact ⟨Function.ne_iff.2 ⟨.inl i, pow_ne_zero 2 hi⟩, s', h0, fun i => mono (h1 i) norm_sq_mul_pow_le_sum_of_squares⟩
end finite_scale_index.polynomial_differentiation_condition_1.T.H
