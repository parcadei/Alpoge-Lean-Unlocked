import P.AbsoluteSizeEqSumOfSupportSubset_M42928

open scoped BigOperators
namespace w_arith.Flat.LieFactorIsomorphism
open MvPolynomial exists_bounded_singular_etale_chart

theorem number_field_integrality_16 : exists_bounded_singular_etale_chart := by
  intro r T k f hT hk
  obtain ⟨M, h_le_2281⟩ : ∃ M, (r + 1) ^ 3 = M := ⟨_, rfl⟩
  have hM : 1 ≤ M := h_le_2281 ▸ Nat.one_le_pow _ _ (Nat.succ_pos r)
  have module_condition_of_valuation_and_aut : iterated_square_bound r = 8 * M := by rw [← h_le_2281]; rfl
  have hN : 50 * (T * iterated_square_bound r) ≤ k := by rw [← mul_assoc]; exact hk
  rw [module_condition_of_valuation_and_aut] at hk
  have h_le_6730 : 400 * (T * M) ≤ k := by linarith
  have h_le_1485 : M ≤ T * M := Nat.le_mul_of_pos_left M hT
  have h_le_3868 : 400 * M ≤ k := by linarith
  have wall : ∀ (g : AdmissiblePolynomialFamily r) (i : Fin 5), 0 < g.weighted_norm_mul_le i ∧ g.weighted_norm_mul_le i ≤ 41 * M := fun g i => by
    rw [← h_le_2281]; exact weighted_norm_bounds g i
  have canonical_height_induction : ∀ s, f.coordinate_growth_bound s ≤ 41 * M := fun s => by rw [← h_le_2281]; exact coordinate_growth_le_cubic f s
  have leibniz_defect_le_1 : f.e ≤ M := by rw [← h_le_2281]; exact (exponent_pos_and_le_cube f).2
  have h_le_1158 : f.k ≤ M := by rw [← h_le_2281]; exact index_le_cube f
  have twm_100 := wall f 2
  obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := exists_unit_bounded_logs f
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := second_coordinate_bounds_1 f
  obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := top_coordinate_bounds f
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := constraint_weighted_homogeneous f 0
  obtain ⟨decode_assignment, E2, indexed_polynomial_row⟩ := constraint_weighted_homogeneous f 1
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := constraint_weighted_homogeneous f 2
  have h_le_7575 : (if f.shift then 8 else 1) ≤ 8 := by split_ifs <;> norm_num
  have h_le_515 : 400 * (T * M) * (400 * (T * M)) ≤ k * k := Nat.mul_le_mul h_le_6730 h_le_6730
  have h_le_6988 : T * M * M ≤ T * M * (T * M) := Nat.mul_le_mul_left (T * M) h_le_1485
  refine ⟨?_, ?_, ?_, fun s => ⟨(weighted_homogeneous_norm_form f s).1, (weighted_homogeneous_norm_form f s).2.2⟩, ?_⟩
  · rintro (l | ⟨g, i⟩)
    · exact ⟨Nat.one_pos, show 1 ≤ k by omega⟩
    · exact ⟨(wall g i).1, (wall g i).2.trans (by omega)⟩
  · refine ⟨f.e * (f.weighted_norm_mul_le 2 + if f.shift then 8 else 1), ?_, ?_, ?_, ?_⟩
    · unfold AdmissiblePolynomialFamily.rational_shadow_estimate
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (total_degree_pow_le_1 (total_degree_mul_le n1 t1) f.e).trans (by omega)
      · exact (total_degree_mul_le (total_degree_pow_le_1 mixed_anticommutator_eq_scaled_delta f.k)
          (total_degree_pow_le_1 (total_degree_mul_le decode_assignment (total_degree_mul_le u1 s1)) f.e)).trans (by omega)
    · intro a
      refine (minpoly_coeff_le_exp _ a).trans ?_
      unfold AdmissiblePolynomialFamily.rational_shadow_estimate
      refine (coe_114 _ _).trans ?_
      have h1 := polynomial_absolute_size_pow_le (polynomial_absolute_size_mul_le_1 power_growth_estimate_of_le_pow t2) f.e
      have h2 := polynomial_absolute_size_mul_le_1 (polynomial_absolute_size_pow_le y2 f.k)
        (polynomial_absolute_size_pow_le (polynomial_absolute_size_mul_le_1 E2 (polynomial_absolute_size_mul_le_1 mem_subfield_of_algebraic_sequence s2)) f.e)
      simp only [one_mul, one_pow, mul_one] at h1 h2
      have h3 := three_pow_add_one_le_two_pow (n := f.e) (k := k) (by omega)
      linarith
    · unfold AdmissiblePolynomialFamily.rational_shadow_estimate
      have hL := (polynomial_bound_by_sixth_power.mul matrix_submodule_bound_combined).pow f.e
      have hR := (h_le_4472.pow f.k).mul ((indexed_polynomial_row.mul (triple_sub_one_mul_eq_zero.mul mul_vec_eq_zero_of_det_ne_zero)).pow f.e)
      simp only [smul_eq_mul] at hL hR
      rw [shifted_weight_identity] at hR
      exact hL.sub hR
    · have h1 : f.e * (f.weighted_norm_mul_le 2 + if f.shift then 8 else 1) ≤ M * (49 * M) :=
        Nat.mul_le_mul leibniz_defect_le_1 (by omega)
      have h2 : 400 * M * (400 * M) ≤ k * k := Nat.mul_le_mul h_le_3868 h_le_3868
      have h0 : 0 ≤ M * M := Nat.zero_le _
      rw [sq]
      linarith
  · have hlead : f.lead = f.exists_adjoin_coeffs_of_valuation_cover ^ 2 * f.thr_101 2 ^ f.e * f.top ^ (f.e - 1) := rfl
    have hw := (lead_is_weighted_homogeneous f).pow T
    rw [hlead] at hw ⊢
    have hd := total_degree_mul_le (total_degree_mul_le (total_degree_pow_le_1 u1 2)
      (total_degree_pow_le_1 n1 f.e)) (total_degree_pow_le_1 t1 (f.e - 1))
    have hc := polynomial_absolute_size_mul_le_1 (polynomial_absolute_size_mul_le_1 (polynomial_absolute_size_pow_le mem_subfield_of_algebraic_sequence 2) (polynomial_absolute_size_pow_le power_growth_estimate_of_le_pow f.e))
      (polynomial_absolute_size_pow_le t2 (f.e - 1))
    simp only [one_pow, one_mul] at hc
    have hc' := hc.trans (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) (Nat.sub_le f.e 1))
    have hfw : f.coordinate_growth_bound 2 ≤ 8 := h_le_7575
    have h_loc_20566 : f.weighted_norm_degree_bound ≤ 63 * (M * M) := by
      have h1 : f.e * f.weighted_norm_mul_le 2 ≤ M * (41 * M) := Nat.mul_le_mul leibniz_defect_le_1 twm_100.2
      have h2 : (f.e - 1) * f.coordinate_growth_bound 2 ≤ M * 8 := Nat.mul_le_mul (by omega) hfw
      have h3 : 14 ≤ 14 * (M * M) := Nat.le_mul_of_pos_right 14 (Nat.mul_pos hM hM)
      have h4 : M * 8 ≤ 8 * (M * M) := by rw [mul_comm M 8]; exact Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left M hM)
      have h5 : (if f.shift then 14 else 0) ≤ 14 := by split_ifs <;> norm_num
      have h_loc_20176 : f.weighted_norm_degree_bound = (if f.shift then 14 else 0) + f.e * f.weighted_norm_mul_le 2 + (f.e - 1) * f.coordinate_growth_bound 2 := rfl
      rw [h_loc_20176]
      linarith
    refine ⟨(total_degree_pow_le_1 hd T).trans ?_, fun a => (minpoly_coeff_le_exp _ a).trans ?_, ?_, ?_⟩
    · have h1 : 2 * 1 + f.e * 1 + (f.e - 1) * 2 ≤ 5 * M := by omega
      have h2 := Nat.mul_le_mul_left T h1
      linarith
    · refine (polynomial_absolute_size_pow_le hc' T).trans ?_
      rw [← pow_mul]
      have h1 := Nat.mul_le_mul_right T leibniz_defect_le_1
      exact pow_mul_succ_le_exp_cube (n := f.e * T) (k := k) (by linarith)
    · simpa only [smul_eq_mul] using hw
    · have h1 := Nat.mul_le_mul_left T h_loc_20566
      have h0 : 0 ≤ T * M * (T * M) := Nat.zero_le _
      rw [sq]
      linarith
  · intro ψ
    have hψ : ∀ s, (ψ s : ℕ) ≤ T * iterated_square_bound r := fun s => Nat.lt_succ_iff.mp (ψ s).isLt
    have hS : ∑ s, (ψ s : ℕ) ≤ 6 * (T * iterated_square_bound r) := by
      calc ∑ s, (ψ s : ℕ) ≤ ∑ _s : Fin 6, T * iterated_square_bound r := Finset.sum_le_sum fun s _ => hψ s
        _ = 6 * (T * iterated_square_bound r) := by simp
    refine ⟨(totalDegree_finsetProd _ _).trans ?_, fun a => (minpoly_coeff_le_exp _ a).trans ?_, ?_, ?_⟩
    · calc ∑ s, (f.gram_form_eq_quadratic_of_sum s ^ (ψ s : ℕ)).totalDegree ≤ ∑ s, (ψ s : ℕ) * 2 :=
            Finset.sum_le_sum fun s _ => total_degree_pow_le_1 (weighted_homogeneous_norm_form f s).1 _
        _ = 2 * ∑ s, (ψ s : ℕ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => mul_comm _ _
        _ ≤ k := by linarith
    · refine (polynomial_absolute_size_prod_le _ _).trans ?_
      calc ∏ s, mvp_100 (f.gram_form_eq_quadratic_of_sum s ^ (ψ s : ℕ)) ≤ ∏ s, (3 : ℤ) ^ (ψ s : ℕ) :=
            Finset.prod_le_prod₀ (fun s _ => polynomial_absolute_size_nonneg_1 _) fun s _ => polynomial_absolute_size_pow_le (weighted_homogeneous_norm_form f s).2.1 _
        _ = 3 ^ ∑ s, (ψ s : ℕ) := by rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ 2 ^ k := pow_mul_succ_le_exp_cube (by linarith)
    · have h := IsWeightedHomogeneous.prod Finset.univ (fun s => f.gram_form_eq_quadratic_of_sum s ^ (ψ s : ℕ))
        (fun s => (ψ s : ℕ) • f.coordinate_growth_bound s) fun s _ => (weighted_homogeneous_norm_form f s).2.2.pow _
      simpa only [smul_eq_mul] using h
    · calc ∑ s, (ψ s : ℕ) * f.coordinate_growth_bound s ≤ ∑ s, (ψ s : ℕ) * (41 * M) :=
            Finset.sum_le_sum fun s _ => Nat.mul_le_mul_left _ (canonical_height_induction s)
        _ = (∑ s, (ψ s : ℕ)) * (41 * M) := (Finset.sum_mul _ _ _).symm
        _ ≤ k ^ 2 := by
            have h1 := Nat.mul_le_mul_right (41 * M) hS
            have h2 := Nat.mul_le_mul hN h_le_3868
            have h0 : 0 ≤ T * iterated_square_bound r * M := Nat.zero_le _
            rw [sq]
            linarith

end w_arith.Flat.LieFactorIsomorphism
