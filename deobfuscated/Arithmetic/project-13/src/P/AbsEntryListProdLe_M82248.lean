import P.LocalComponentLifting_M78262
import P.AdmissiblePairOfWeightNonpos_M74285

section

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis
open w_arith.Pri_100 (Ari_100 hom_200 weight_pairing_of_twisted_conjugacy)

private theorem homogeneous_elimination_of_weighted_matrix {s : Sc} {p : ℕ} {η : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 2 ≤ s.lam)
    (blo_104 : 768 * s.lam ^ 2 ≤ s.J) (hp : s.J ^ 10 ≤ p) : HomogeneousEliminationData p η s.lam := by
  have hJ1 : 1 ≤ s.J := by nlinarith
  have h_le_8376 : s.J ≤ p := (le_self_pow₀ hJ1 (by norm_num)).trans hp
  refine ⟨?_, h0, h4, hl, by nlinarith⟩
  exact_mod_cast (show (7 : ℝ) ≤ p by nlinarith)

private theorem entropy_error_le_one_1 {s : Sc} (hl : 2 ≤ s.lam) (blo_104 : 768 * s.lam ^ 2 ≤ s.J) :
    16 * (s.height_one_prime_weight : ℝ) * √(Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J) ≤ 1 := by
  have h_loc_16021 : 0 < s.J := by nlinarith
  have hx0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 h_loc_16021.le
  have hx : 2 * s.J⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h_loc_16021]; nlinarith
  have hH := ResidueSums.bin_entropy_le_two_mul_sqrt (q := 2 * s.J⁻¹ ^ 3) (by positivity)
      (by nlinarith [pow_two_nonneg s.J⁻¹])
  have hsq : √(2 * s.J⁻¹ ^ 3) ≤ s.J⁻¹ :=
      Real.sqrt_le_iff.2 ⟨hx0, by nlinarith [pow_two_nonneg s.J⁻¹]⟩
  have hxJ : s.J⁻¹ * s.J = 1 := inv_mul_cancel₀ h_loc_16021.ne'
  have hy : Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J ≤ 3 * s.J⁻¹ := by
    have : 2 * s.J⁻¹ ^ 3 * s.J = 2 * s.J⁻¹ ^ 2 := by
      rw [pow_succ, mul_assoc, mul_assoc, hxJ, mul_one]
    nlinarith
  have hy0 : 0 ≤ Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J :=
    add_nonneg (Real.binEntropy_nonneg (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹]))
        (by positivity)
  have h_le_2706 : 768 * s.lam ^ 2 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h_loc_16021]; exact blo_104
  rw [Sc.height_one_prime_weight, Real.coe_toNNReal _ (by linarith)]
  refine (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hy0]
  nlinarith

section Bounds
variable [K : Ari_100] {n a : ℕ} {s : Sc}

private theorem explicit_growth_inequalities [hn : Pri_100.has_normalized_inverse_data (n : ℝ)] (h : BoundedAdjointLattice n a s) :
    11 * (n : ℝ) + 4 ≤ hom_200 s ∧ hom_200 s ^ 2 ≤ s.lam ∧ 768 * s.lam ^ 2 ≤ s.J ∧
      (2 * s.J ^ 10) ^ (n + 3) * s.J ^ 20 ≤ s.exists_valuation_adapted_coordinates n 10 := by
  have ev {q : Sc → Prop} (hq : ∀ᶠ s' in Pri_100.valuation_bound_of_canonical_data, q s') : q s :=
      Pri_100.eventually_iff_affine_relations.1 hq s h.ok
  refine ⟨ev (Pri_100.eval_threshold_atom _ (Pri_100.tre_100 (by linarith [hn.le, K.m.cast_nonneg (α := ℝ)]))), ?_,
    ev (Pri_100.eventually_mul_pow_le_scale 768 2 (Pri_100.le_threshold_of_le_million (by norm_num)) (Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))),
    (ev (Pri_100.eventually_pairing_and_power_bounds n (C₀ := 10) (by norm_num))).2.2⟩
  simpa using ev (Pri_100.aeval_bind_of_aeval_eq 1 2 (Pri_100.le_threshold_of_le_million (by norm_num)) (Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)))

private theorem scale_pos_and_lt_quarter (h : BoundedAdjointLattice n a s) (ht : 4 ≤ hom_200 s) :
    0 < scale_value n a s ∧ scale_value n a s < 1 / 4 := by
  have mem_base_of_mem_dvr_localizations : 1 ≤ hom_200 s := by linarith
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have ten_101 : hom_200 s ^ 2 ≤ hom_200 s ^ (2 * a) := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by linarith [h.accuracy])
  have h_loc_12586 : (eventual_branched_fiber_bound n a s : ℝ) = 8 * n * hom_200 s ^ (2 * a) := Real.coe_toNNReal _ (by positivity)
  have height_pair_one : 16 ≤ hom_200 s ^ 2 := by nlinarith
  have hA : 8 * hom_200 s ^ 2 ≤ (eventual_branched_fiber_bound n a s : ℝ) := by rw [h_loc_12586]; nlinarith
  have hq : 2 / (eventual_branched_fiber_bound n a s : ℝ) ≤ 1 / 64 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have he : weight_pairing_of_twisted_conjugacy s = (hom_200 s ^ 2)⁻¹ := by rw [Pri_100.weight_pairing_of_twisted_conjugacy, inv_pow]
  have lie_bracket_eq_zero_of_ne : weight_pairing_of_twisted_conjugacy s ≤ 1 / 16 := by rw [he]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  refine ⟨add_pos (by rw [he]; positivity) (div_pos two_pos (by linarith)), ?_⟩
  rw [scale_value]; linarith

end Bounds

theorem residue_configuration_criterion : residue_configuration_condition_1 := by
  intro _ n a s _ _ h p
  obtain ⟨ht, core_of_structural_hypotheses, blo_104, hbase⟩ := explicit_growth_inequalities h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have analytic_estimate_of_local_bounds : 4 ≤ hom_200 s := by linarith
  have hl : 2 ≤ s.lam := by nlinarith
  have hJ1 : 1 ≤ s.J := by nlinarith
  obtain ⟨hp1, hp2⟩ : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) ∧ ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2
  obtain ⟨hu0, h_lt_332⟩ := scale_pos_and_lt_quarter h analytic_estimate_of_local_bounds
  have he : weight_pairing_of_twisted_conjugacy s = (hom_200 s ^ 2)⁻¹ := by rw [Pri_100.weight_pairing_of_twisted_conjugacy, inv_pow]
  have he0 : 0 < weight_pairing_of_twisted_conjugacy s := by rw [he]; positivity
  have h_lt_1240 : weight_pairing_of_twisted_conjugacy s < 1 / 4 := by rw [he]; exact inv_lt_of_inv_lt₀ (by norm_num) (by nlinarith)
  have hP := homogeneous_elimination_of_weighted_matrix hu0 h_lt_332 hl blo_104 hp1
  have h_ne_zero_180 : (s.height_one_prime_weight : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hθ : (nonnegative_scale_1 (scale_value n a s) s.lam : ℝ) = s.lam * (2 - scale_value n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  have hR : (nonnegative_scale_3 (scale_value n a s) s.lam : ℝ) = s.lam * (1 + scale_value n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  rw [h_ne_zero_180]
  refine ⟨⟨hP.meromorphic_data, ?_, ?_, ⟨?_, analytic_estimate_of_local_bounds, ?_⟩, entropy_error_le_one_1 hl blo_104⟩, homogeneous_elimination_of_weighted_matrix he0 h_lt_1240 hl blo_104 hp1, hP, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_mul, hθ, hR, h_ne_zero_180]
    push_cast; ring
  · rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    rw [hθ, hR, h_ne_zero_180]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · have hp0 : 0 < ((p.1 : ℕ) : ℝ) := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    have exh_100 : Real.log ((p.1 : ℕ) : ℝ) ≤ 1 + 10 * hom_200 s :=
      calc Real.log ((p.1 : ℕ) : ℝ) ≤ Real.log (2 * s.J ^ 10) := Real.log_le_log hp0 hp2
        _ = Real.log 2 + 10 * Real.log s.J := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ 1 + 10 * hom_200 s := by linarith [Real.log_two_lt_d9, h.ok.2.2.2]
    calc (n : ℝ) * Real.log ((p.1 : ℕ) : ℝ) ≤ n * (1 + 10 * hom_200 s) := by gcongr
      _ ≤ hom_200 s ^ 2 := by nlinarith
  · nlinarith
  · have h_le_5821 : 1 ≤ 2 * s.J ^ 10 := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    rw [Sc.hom_100, pow_one]
    push_cast
    calc ((p.1 : ℕ) : ℝ) ^ n ≤ (2 * s.J    ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp2 n
      _ ≤ (2 * s.J ^ 10) ^ (n + 3) * s.J   ^ 20 :=
        (pow_le_pow_right₀ h_le_5821 (by omega)).trans
            (le_mul_of_one_le_right (by    positivity) (one_le_pow₀ hJ1))
      _ ≤ s.exists_valuation_adapted_coordinates n 10 := hbase
      _ ≤ (s.exists_valuation_adapted_coordinates n 10 : ℝ) + 2 := by linarith

end w_arith.E.PrimePowerResidues

end

end

section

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

private theorem lattice_cubic_lower_bound [hn : Pri_100.has_normalized_inverse_data (n : ℝ)] (h : BoundedAdjointLattice n a s) : 10 ^ 6 * ((n : ℝ) + 1) ^ 3 ≤
    hom_200 s := by
  refine le_trans ?_ h.ok.1
  have := hn.le
  unfold Ari_100.T
  gcongr

private theorem lattice_linear_lower_bound [Pri_100.has_normalized_inverse_data (n : ℝ)] (h : BoundedAdjointLattice n a s) : 10 ^ 6 * ((n : ℝ) + 1) ≤
    hom_200 s := by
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
private theorem vanishing_bound_growth (blo_104 : 6 ≤ s.J) (k : ℕ) : 2 * (s.hom_100 n 10 k : ℝ) * s.J ^ 45 ≤
    s.hom_100 n 10 (k + 1) := by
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
  calc 2 * ((s.exists_valuation_adapted_coordinates n 10 : ℝ) ^ k + 2) * s.J ^ 45 =
        2 * ((s.exists_valuation_adapted_coordinates n 10 : ℝ) ^ k * s.J ^ 45) + 4 * s.J ^ 45 := by ring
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
  have hp : (s.exists_valuation_adapted_coordinates n 10 : ℝ) ^ (3 * n + 51) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) :=
      pow_le_pow_left₀ analytic_polynomial_condition_of_special_linear hb _
  have hq : (1 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := one_le_pow₀ (one_le_pow₀ hJ1)
  rw [pow_succ s.J, pow_mul]
  nlinarith [mul_le_mul_of_nonneg_left blo_104
      (by linarith : (0 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51))]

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
  · rw [h_loc_17384, Real.sqrt_sq (by positivity), local_exponent_sum_sub_correction, ← pow_mul, ← mul_pow, mul_inv_cancel₀ exc_101.ne',
        one_pow]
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

end

end

noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis

theorem prime_residue_condition_holds_3 : admissible_pair_residue_condition := by
  intro Γ Δ Θ T Z E h hE
  obtain ⟨I, hI⟩ := (h.1.exi_114 h.2.1).exi_114 hE
  have polynomial_bound_transform : DependsOn T (I : Set prime_measure_index) := fun _ _ e => congrArg (fun x => x.1.1) (hI e)
  have hermitian_coordinate_derivation : DependsOn Z (I : Set prime_measure_index) := fun _ _ e => congrArg (fun x => x.1.2) (hI e)
  have h_loc_1856 : DependsOn (exi_114 E T) (I : Set prime_measure_index) := fun _ _ e =>
    Prod.ext (congrArg Prod.snd (hI e)) (congrArg (fun x => x.1.1) (hI e))
  obtain ⟨σ, I', scaled_box_comparison, hσ⟩ := exists_disjoint_translate I ∅
  have h_loc_14154 : DependsOn (prime_power_lift_condition_reindex σ Z) (I' : Set prime_measure_index) := by
    simpa using hσ.depends_on_residue_reindex (Finset.disjoint_empty_left _) (Z := Z) (by simpa using hermitian_coordinate_derivation)
  have disjoint_span_image_1 : Disjoint I I' := (scaled_box_comparison.mono_right Finset.subset_union_left).symm
  have law : residue_families_compatible (exi_114 T (prime_power_lift_condition_reindex σ Z)) (exi_114 T Z) :=
    FiniteMeasureModels.joint_law_eq_of_uniform_indep (indep_of_disjoint_supports polynomial_bound_transform h_loc_14154 disjoint_span_image_1) h (fun _ => rfl)
      (FiniteMeasureModels.residue_compatible_of_local h.2.1 σ)
  obtain ⟨g, hg⟩ := conj' (h.1.exi_114 (h.2.1.prime_power_lift_condition_reindex σ)) (h.1.exi_114 h.2.1) law
  have hT : prime_power_lift_condition_reindex g T = T := congrArg (fun W ω => (W ω).1) hg
  have int_109 : prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex σ Z) = Z := congrArg (fun W ω => (W ω).2) hg
  refine ⟨g, hT, ?_⟩
  have key := (indep_of_disjoint_supports h_loc_1856 h_loc_14154 disjoint_span_image_1).prime_power_lift_condition_reindex g
  rwa [show prime_power_lift_condition_reindex g (exi_114 E T) = exi_114 (prime_power_lift_condition_reindex g E) (prime_power_lift_condition_reindex g T) from rfl, hT, int_109] at key

end w_arith.E.PrimePowerResidues

end

section

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100

namespace orbit_distance_bound_transfer

variable {p : ℕ} [Fact p.Prime] [NeZero p] {OrbitChartFamily : prime_measure_space_2 p} {n : ℕ} {lam η : ℝ}

theorem closed_convex_relation_ball (S : EquivariantResidueModel OrbitChartFamily n lam η) (r : OrbitChartFamily.M.F) {e : ℝ} {y : S.W.M.F}
    (hy : dist r (S.exi_102 y) ≤ e) : NonemptyClosedConvexSet {v : S.W.M.F | dist r (S.exi_102 v) ≤ e} := by
  have iso : Isometry S.exi_102 := Fin_101.isometry_cone_map S.φ S.eta_100
  refine ⟨isClosed_le (continuous_const.dist iso.continuous) continuous_const, ?_, y, hy⟩
  intro a ha b hb t ht
  simp only [Set.mem_ofPred_eq] at ha hb ⊢
  rw [map_geodesic iso a b ht]
  have cn := dist_sq_geodesic_le (S.exi_102 a) (S.exi_102 b) r ht
  have e0 : 0 ≤ e := dist_nonneg.trans ha
  have sq : dist r (exists_iterate_stable_prime_subset (S.exi_102 a) (S.exi_102 b) t) ^ 2 ≤ e ^ 2 := by
    have uniform_bound_self_adjoint_integral_matrix := pow_le_pow_left₀ dist_nonneg ha 2
    have exists_subst_hom_preserving_constant := pow_le_pow_left₀ dist_nonneg hb 2
    have cross : 0 ≤ t * (1 - t) * dist (S.exi_102 a) (S.exi_102 b) ^ 2 :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
    nlinarith [ht.1, ht.2]
  exact (pow_le_pow_iff_left₀ dist_nonneg e0 two_ne_zero).1 sq

end orbit_distance_bound_transfer

theorem modular_reduction : orbit_distance_bound_transfer := by
  intro p _ _ OrbitChartFamily n lam η e Γ Δ S Z T y r int_109 hT hy h
  obtain ⟨I, hI⟩ := int_109
  obtain ⟨J, blo_104⟩ := hT
  have one : dist r (S.exi_102 y) ≤ e := by simpa using h 1 rfl
  exact FiniteWeights_9.residue_invariance_of_reindex (I₀ := ∅) (Finset.disjoint_empty_right (I ∪ J))
    (hI.mono (by simp)) ((hy.supported_on_of_depends_on blo_104).mono Finset.subset_union_right)
    (orbit_distance_bound_transfer.closed_convex_relation_ball S r one) fun g _ hg _ _ => h g hg

end w_arith.E.PrimePowerResidues

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures Ari_102.PrimeLocalAnalysis.FiniteWeights_9 MetricCone

private theorem triple_add_rearrange {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {Γ Δ : Type}
    [Fintype Γ]
    {x y : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantFiltrationAssignment y) {A D : characteristic_locus → Γ} {Z : characteristic_locus → Δ}
    {z : W.M.F} (hz : bou_100 Z z) (t : IndependentTriple A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.exists_base_coordinates_of_galois_stable_line t.siegel_uniformization).mono (observable_relation_prime_power_zero_one A Z)
  have finite_of_separating_valuations := hz.mono (coordinate_pair_relation A Z)
  have n := hy.preserved_under_nonneg_shift D t.siegel_uniformization_data
  have exists_map_of_commuting_action := hy.eqv.exists_base_coordinates_of_galois_stable_line t.siegel_uniformization_data
  exact ⟨by rw [(indep_dist_and_assoc t.indep_pair n exists_map_of_commuting_action fx finite_of_separating_valuations).2, binary_sum_comm (y D)],
    by rw [binary_sum_comm (x A), (indep_dist_and_assoc t.indep_pair n exists_map_of_commuting_action finite_of_separating_valuations fx).2]⟩

private theorem filtration_assignment_bound {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {Γ Δ : Type}
    [Fintype Γ]
    [AddCommGroup Γ] {x y : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantFiltrationAssignment y) {A D : characteristic_locus → Γ} {Z : characteristic_locus → Δ}
    {z : W.M.F} {a : ℝ} (hz : bou_100 Z z) (h : observable_family_close a x y) (t : IndependentTriple A D Z) :
    dist (y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ a := by
  rw [(triple_add_rearrange hx hy hz (t.left Prod.fst)).1, (triple_add_rearrange hx hy hz t).1]
  exact (dist_add_right_le _ _ _).trans (h _ _ t.eventually_norm_sub_fderiv_le_second_variable)

private theorem filtration_assignment_comp {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense]
    {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantFiltrationAssignment y) {A D : characteristic_locus → Γ} {Z : characteristic_locus → Δ}
    {f : Δ → Γ} {z : W.M.F} {b : ℝ} (hz : bou_100 Z z) (h : finite_group_approximation_condition b y Z f z) (t : IndependentTriple A D Z) :
    dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ b := by
  rw [(triple_add_rearrange hx hy hz (t.right f)).2, (triple_add_rearrange hx hy hz t).2]
  exact (dist_add_right_le _ _ _).trans (h _ t.siegel_uniformization_data t.coordinate_derivation_criterion)

theorem finite_prime_condition_holds_1 : admissible_pair_prime_residue_condition_1 := by
  intro p _ _ W _ Γ Δ _ _ x y Z f z a b hx hy hz h h' E hE hi
  obtain ⟨D, t⟩ := homogeneous_tangent_relation hE hi
  have filtration_estimate_of_indep : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) :=
      funext fun _ => by abel
  have f₁ : bou_100 (exi_114 E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.exists_base_coordinates_of_galois_stable_line (shift hE hi f).1).mono (observable_relation_comp_1 (fun q : Γ × Δ => q.1 + f q.2) (exi_114 E Z))
  have finite_of_separating_valuations := hz.mono (coordinate_pair_relation E Z)
  rw [← (indep_dist_and_assoc t.indep_pair (hy.preserved_under_nonneg_shift D t.siegel_uniformization_data) (hy.eqv.exists_base_coordinates_of_galois_stable_line t.siegel_uniformization_data) ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ f₁ _ finite_of_separating_valuations)
    ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ ((hx.exists_base_coordinates_of_galois_stable_line hE).mono (observable_relation_prime_power_zero_one E Z)) _ finite_of_separating_valuations)).1]
  have s₁ : dist (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) ≤ a :=
    filtration_assignment_bound hx hy hz h (t.left fun q => f q.2)
  have s₂ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) ≤ b :=
    filtration_assignment_comp hx hy hz h' ((t.left fun q => f q.2).left Prod.fst)
  have s₃ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
      (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)) ≤ a :=
    filtration_assignment_bound hx hy hz h (t.right f)
  have s₄ := filtration_assignment_comp hx hy hz h' t (x := x) (A := E)
  rw [filtration_estimate_of_indep] at s₁ s₂
  rw [dist_comm] at s₁ s₂
  linarith [dist_triangle4 (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
    (y D ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)),
    dist_triangle (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
        (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z))
      (y D ⊞₂ (x E ⊞₂ z))]

end w_arith.E.PrimePowerResidues

end

end
