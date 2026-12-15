import P.LocalComponentLifting_M78262

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis
open w_arith.Pri_100 (Ari_100 hom_200 weight_pairing_of_twisted_conjugacy eval_append_rename_right)

private theorem linear_coeff_sub_le {η η' : ℝ} (h0 : 0 ≤ η) (hle : η ≤ η') (h1 : η' ≤ 1) :
    det_scaled_evaluations_eq_smul η' - det_scaled_evaluations_eq_smul η ≤ η' - η := by
  have hA : 0 < 1 + η / 2 := by linarith
  have hB : 0 < 1 - η / 4 := by linarith
  have hA' : 0 < 1 + η' / 2 := by linarith
  have hB' : 0 < 1 - η' / 4 := by linarith
  unfold det_scaled_evaluations_eq_smul
  rw [← Real.log_div (div_pos hA' hB').ne' (div_pos hA hB).ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (div_pos hA' hB') (div_pos hA hB))).trans ?_
  rw [div_div_div_eq, sub_le_iff_le_add, div_le_iff₀ (mul_pos hB' hA)]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hle) h0) (by linarith : (0 : ℝ) ≤ 4 - η'),
    mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 h1)]

private theorem abs_entry_list_prod_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : det_scaled_evaluations_eq_smul η ≤ η := by
  have h := linear_coeff_sub_le le_rfl h0 h1
  simpa [det_scaled_evaluations_eq_smul] using h

section Bounds
variable [K : Ari_100] {n a : ℕ} {s : Sc}

private theorem lattice_cubic_lower_bound [hn : Pri_100.has_normalized_inverse_data (n : ℝ)] (h : BoundedAdjointLattice n a s) : 10 ^ 6 * ((n : ℝ) + 1) ^ 3 ≤ hom_200 s := by
  refine le_trans ?_ h.ok.1
  have := hn.le
  unfold Ari_100.T
  gcongr

private theorem lattice_linear_lower_bound [Pri_100.has_normalized_inverse_data (n : ℝ)] (h : BoundedAdjointLattice n a s) : 10 ^ 6 * ((n : ℝ) + 1) ≤ hom_200 s := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith [lattice_cubic_lower_bound h]

private theorem lattice_parameter_le_height [Pri_100.has_normalized_inverse_data (n : ℝ)] (h : BoundedAdjointLattice n a s) : hom_200 s ≤ s.J := by
  have ht : 1 ≤ hom_200 s := by linarith [lattice_linear_lower_bound h, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have dependent_of_height_axioms : K.al ≠ 0 := by have := h.exponent; omega
  have hl : hom_200 s ≤ s.lam := (le_self_pow₀ ht dependent_of_height_axioms).trans h.ok.2.1
  have hbe : K.be ≠ 0 := by have := K.exponent_lower_bound; omega
  exact hl.trans ((le_self_pow₀ (ht.trans hl) hbe).trans h.ok.2.2.1)

private theorem cast_fiber_bound (h : 0 ≤ hom_200 s) : (eventual_branched_fiber_bound n a s : ℝ) = 8 * n * hom_200 s ^ (2 * a) :=
  Real.coe_toNNReal _ (by positivity)

omit K in
private theorem vanishing_bound_growth (blo_104 : 6 ≤ s.J) (k : ℕ) : 2 * (s.hom_100 n 10 k : ℝ) * s.J ^ 45 ≤ s.hom_100 n 10 (k + 1) := by
  simp only [Sc.hom_100]
  push_cast
  have hJ1 : 1 ≤ s.J := by linarith
  have hB : s.J ^ 60 ≤ (s.exists_valuation_adapted_coordinates n 10 : ℝ) := by
    refine (pow_le_pow_right₀ hJ1 (show 60 ≤ (n + 4) * 10 + 20 by omega)).trans ?_
    simp only [Sc.exists_valuation_adapted_coordinates]
    exact Nat.le_ceil _
  have hX : 1 ≤ (s.exists_valuation_adapted_coordinates n 10 : ℝ) ^ k := one_le_pow₀ ((one_le_pow₀ hJ1).trans hB)
  have hY : 0 ≤ s.J ^ 45 := by positivity
  have h_loc_10886 : 6 ≤ s.J ^ 15 := blo_104.trans (le_self_pow₀ hJ1 (by norm_num))
  have h1 : 6 * ((s.exists_valuation_adapted_coordinates n 10 : ℝ) ^ k * s.J ^ 45) ≤ (s.exists_valuation_adapted_coordinates n 10 : ℝ) ^ k * s.exists_valuation_adapted_coordinates n 10 := by
    have : s.J ^ 60 = s.J ^ 45 * s.J ^ 15 := by rw [← pow_add]
    nlinarith [mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ (s.exists_valuation_adapted_coordinates n 10 : ℝ) ^ k),
      mul_le_mul_of_nonneg_left h_loc_10886 (mul_nonneg (by linarith : (0 : ℝ) ≤ (s.exists_valuation_adapted_coordinates n 10 : ℝ) ^ k) hY)]
  have h2 : s.J ^ 45 ≤ (s.exists_valuation_adapted_coordinates n 10 : ℝ) ^ k * s.J ^ 45 := by nlinarith
  calc 2 * ((s.exists_valuation_adapted_coordinates n 10 : ℝ) ^ k + 2) * s.J ^ 45 = 2 * ((s.exists_valuation_adapted_coordinates n 10 : ℝ) ^ k * s.J ^ 45) + 4 * s.J ^ 45 := by ring
    _ ≤ (s.exists_valuation_adapted_coordinates n 10 : ℝ) ^ k * s.exists_valuation_adapted_coordinates n 10 := by linarith
    _ ≤ (s.exists_valuation_adapted_coordinates n 10 : ℝ) ^ (k + 1) + 2 := by rw [pow_succ]; linarith

omit K in
private theorem auxiliary_index_card_le (blo_104 : 3 ≤ s.J) :
    (size n s 0 : ℝ) ≤ s.J ^ ((10 * n + 61) * (3 * n + 51) + 1) := by
  have hJ1 : 1 ≤ s.J := by linarith
  simp only [size, Sc.hom_100, Nat.sub_zero]
  push_cast
  have hb : (s.exists_valuation_adapted_coordinates n 10 : ℝ) ≤ s.J ^ (10 * n + 61) := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20))
    have h2 : (1 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20) := one_le_pow₀ hJ1
    have h3 : s.J ^ (10 * n + 61) = s.J ^ ((n + 4) * 10 + 20) * s.J := by
      rw [← pow_succ]; ring_nf
    simp only [Sc.exists_valuation_adapted_coordinates] at *
    nlinarith
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ s.exists_valuation_adapted_coordinates n 10 := Nat.cast_nonneg _
  have hp : (s.exists_valuation_adapted_coordinates n 10 : ℝ) ^ (3 * n + 51) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := pow_le_pow_left₀ analytic_polynomial_condition_of_special_linear hb _
  have hq : (1 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := one_le_pow₀ (one_le_pow₀ hJ1)
  rw [pow_succ s.J, pow_mul]
  nlinarith [mul_le_mul_of_nonneg_left blo_104 (by linarith : (0 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51))]

end Bounds

theorem finite_residue_condition_holds : finite_residue_condition := by
  intro K n a s hn _ h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have core_of_structural_hypotheses := lattice_linear_lower_bound h
  have mem_base_of_mem_dvr_localizations : 1 ≤ hom_200 s := by linarith
  have exc_101 : 0 < hom_200 s := by linarith
  have blo_104 := lattice_parameter_le_height h
  have h_loc_12586 := cast_fiber_bound (n := n) (a := a) (s := s) exc_101.le
  have hpa : 1 ≤ hom_200 s ^ (2 * a) := one_le_pow₀ mem_base_of_mem_dvr_localizations
  have height_pair_one : hom_200 s ≤ hom_200 s ^ 2 := le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)
  have h_le_6318 : 0 ≤ weight_pairing_of_twisted_conjugacy s := by unfold w_arith.Pri_100.weight_pairing_of_twisted_conjugacy; positivity
  have hinv : (hom_200 s)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ exc_101 (by norm_num)]; linarith
  have h_le_8739 : weight_pairing_of_twisted_conjugacy s ≤ 1 / 4 := by
    unfold w_arith.Pri_100.weight_pairing_of_twisted_conjugacy
    calc (hom_200 s)⁻¹ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 exc_101.le) hinv 2
      _ = 1 / 4 := by norm_num
  have height_linear_forms_le : n * (scale_value n a s - weight_pairing_of_twisted_conjugacy s) = eval_append_rename_right s a ^ 2 / 4 := by
    rw [scale_value, h_loc_12586]; unfold w_arith.Pri_100.eval_append_rename_right; simp only [inv_pow]; field_simp; ring
  have hga : 0 ≤ scale_value n a s - weight_pairing_of_twisted_conjugacy s := by
    rw [scale_value, h_loc_12586]; simp only [add_sub_cancel_left]; positivity
  have torsion_points_modular_matrix_property : eval_append_rename_right s a ^ 2 ≤ 1 := by
    unfold w_arith.Pri_100.eval_append_rename_right
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (by linarith))
  have h_loc_12675 : scale_value n a s - weight_pairing_of_twisted_conjugacy s ≤ 1 / 4 := by
    have : n * (scale_value n a s - weight_pairing_of_twisted_conjugacy s) ≤ 1 / 4 := by rw [height_linear_forms_le]; linarith
    nlinarith
  have form_nonneg_of_mem : (n : ℝ) * weight_pairing_of_twisted_conjugacy s ≤ 1 / 2 := by
    unfold w_arith.Pri_100.weight_pairing_of_twisted_conjugacy
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hP : (4 * a + 4) * (n + 1) + 1 = 2 * ((2 * a + 2) * (n + 1)) + 1 := by ring
  have h_loc_17384 : hom_200 s * exi_112 n a s = ((hom_200 s)⁻¹ ^ ((2 * a + 2) * (n + 1))) ^ 2 := by
    rw [exi_112]; unfold w_arith.Pri_100.eval_append_rename_right; rw [hP]; simp only [inv_pow]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k => vanishing_bound_growth (by linarith) k, ?_⟩
  · rw [← NNReal.coe_le_coe, NNReal.coe_one, h_loc_12586]; nlinarith
  · rw [h_loc_12586, local_exponent_sum_sub_correction, pow_add]
    nlinarith [mul_le_mul_of_nonneg_right (show 1616 * (n : ℝ) ≤ hom_200 s ^ 2 by linarith)
      (show (0 : ℝ) ≤ hom_200 s ^ (2 * a) by positivity)]
  · have hl : hom_200 s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam :=
      (pow_le_pow_right₀ mem_base_of_mem_dvr_localizations h.exponent).trans h.ok.2.1
    have he : hom_200 s ^ 6 = exi_112 n a s ^ 3 * hom_200 s ^ ((12 * a + 12) * (n + 1) + 9) := by
      rw [exi_112]; unfold w_arith.Pri_100.eval_append_rename_right; simp only [inv_pow]; field_simp; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hl (by rw [exi_112]; unfold w_arith.Pri_100.eval_append_rename_right; positivity)
  · rw [h_loc_17384, Real.sqrt_sq (by positivity), local_exponent_sum_sub_correction, ← pow_mul, ← mul_pow, mul_inv_cancel₀ exc_101.ne', one_pow]
  · rw [← height_linear_forms_le]
    exact mul_le_mul_of_nonneg_left (linear_coeff_sub_le h_le_6318 (by linarith) (by linarith)) (by linarith)
  · have h1 := abs_entry_list_prod_le (η := scale_value n a s) (by linarith) (by linarith)
    nlinarith
  · have hs := auxiliary_index_card_le (n := n) (s := s) (by linarith)
    have hpos : (0 : ℝ) < size n s 0 := by
      have := Sc.two_le_homogeneous_vanishing_bound s n 10 (3 * n + 51 - 0); simp only [size]; positivity
    have exh_100 := (Real.log_le_log hpos hs).trans_eq (Real.log_pow _ _)
    have hM : (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * Real.log s.J ≤
        (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * hom_200 s :=
      mul_le_mul_of_nonneg_left h.ok.2.2.2 (Nat.cast_nonneg _)
    push_cast at hM exh_100
    have exists_mvpolynomial_of_bivariate : 400 * (n : ℝ) * ((10 * n + 61) * (3 * n + 51) + 1) ≤ hom_200 s := by
      have := lattice_cubic_lower_bound h
      nlinarith [mul_nonneg (mul_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n) n.cast_nonneg) n.cast_nonneg,
        mul_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n) n.cast_nonneg]
    calc 400 * (n : ℝ) * Real.log (size n s 0 : ℝ)
        ≤ 400 * n * (((10 * n + 61) * (3 * n + 51) + 1) * hom_200 s) := by
          gcongr; linarith
      _ = 400 * n * ((10 * n + 61) * (3 * n + 51) + 1) * hom_200 s := by ring
      _ ≤ hom_200 s * hom_200 s := by gcongr
      _ = hom_200 s ^ 2 := by ring

end w_arith.E.PrimePowerResidues
