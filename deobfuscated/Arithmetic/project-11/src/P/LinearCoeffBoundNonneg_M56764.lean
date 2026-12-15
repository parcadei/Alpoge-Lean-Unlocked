import P.LocalComponentLifting_M78262
import P.LiftedFiltrationMono_M80197
import P.AlgebraicIndependentOfAdjoinEqTop_M78089

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open w_arith.Pri_100 (Ari_100 hom_200 weight_pairing_of_twisted_conjugacy eval_append_rename_right)

private theorem compare_local_measure_profiles_zero {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {η l : ℝ}
    (L : FiltrationBreakpoints D η l) (j : ℕ) : compare_local_measure_profiles L 0 j = L.G j := by
  cases j <;> rfl

private theorem linear_coeff_bound_nonneg {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 3) : 0 ≤ det_scaled_evaluations_eq_smul η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem residue_set_condition_of_weighted_filtration (h_arg_5223 : residue_configuration_condition_1) (h_arg_8180 : finite_residue_condition) (h_arg_11232 : WeightedLatticeFiltration) :
    exists_rational_compatible_reduction_lift := by
  intro K A d C n a s _ _ _ 𝒮 T hA adm j hj round V lie_representation_subquotient hV
  have hs : w_arith.Pri_100.CountingScaleBounds s := w_arith.Pri_100.eventually_iff_affine_relations.1 w_arith.Pri_100.eventually_counting_scale_bounds s adm.ok
  obtain ⟨h_arg_14559, h_arg_8602, -, unit, h_arg_9470, h_arg_13873, -, -⟩ := h_arg_8180 adm
  obtain ⟨y, eqv, mab_100, lifts⟩ := round
  have ht := hs.t
  have hl := hs.lam
  have blo_104 := hs.J
  have h_ne_zero_180 := hs.height_one_prime_weight
  have hbase : 1 ≤ s.exists_valuation_adapted_coordinates n 10 := Nat.ceil_pos.2 (pow_pos (by nlinarith) _)
  obtain ⟨u, hu, lift⟩ := lifts V lie_representation_subquotient fun ω => (hV ω).trans (by
    exact_mod_cast ProjectiveKobayashiChain.homogeneous_bound_prod_pow hbase (by unfold ex; omega))
  have h_loc_23150 : (1 : ℝ) ≤ eventual_branched_fiber_bound n a s := by exact_mod_cast h_arg_14559
  have hΘ : 1 ≤ local_exponent_sum_sub_correction a s := by linarith
  have hε0 : 0 < exi_112 n a s := hs.scale_function_pos _
  have hinv : (hom_200 s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have congruent_one_pow : exi_112 n a s ≤ 1 := pow_le_one₀ (by positivity) hinv
  have hsq : exi_112 n a s ≤ √(hom_200 s * exi_112 n a s) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h_le_1970 : local_exponent_sum_sub_correction a s ^ j ≤ local_exponent_sum_sub_correction a s ^ n := pow_le_pow_right₀ hΘ hj
  have h_loc_24386 : 0 ≤ local_exponent_sum_sub_correction a s ^ j * √(hom_200 s * exi_112 n a s) := by positivity
  have h_le_3862 : local_exponent_sum_sub_correction a s ^ j * √(hom_200 s * exi_112 n a s) * local_exponent_sum_sub_correction a s ≤ 1 := by
    rw [← unit, pow_succ]
    have := mul_le_mul_of_nonneg_right h_le_1970 (Real.sqrt_nonneg (hom_200 s * exi_112 n a s))
    nlinarith
  have h_loc_1940 : 0 < eval_append_rename_right s a := hs.scale_function_pos a
  have number_field_polynomial_4 : eval_append_rename_right s a ≤ 1 := pow_le_one₀ (by positivity) hinv
  have h_mem_1411 : hom_200 s ^ a * eval_append_rename_right s a = 1 := by
    rw [w_arith.Pri_100.eval_append_rename_right, ← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
  have hId : local_exponent_sum_sub_correction a s * eval_append_rename_right s a ^ 2 = hom_200 s ^ 2 := by
    calc local_exponent_sum_sub_correction a s * eval_append_rename_right s a ^ 2 = hom_200 s ^ 2 * (hom_200 s ^ a * eval_append_rename_right s a) ^ 2 := by rw [local_exponent_sum_sub_correction]; ring
      _ = hom_200 s ^ 2 := by rw [h_mem_1411]; ring
  have hXE : local_exponent_sum_sub_correction a s ^ j * √(hom_200 s * exi_112 n a s) * 10000 ≤ eval_append_rename_right s a ^ 2 := by
    have : local_exponent_sum_sub_correction a s ^ j * √(hom_200 s * exi_112 n a s) * hom_200 s ^ 2 ≤ eval_append_rename_right s a ^ 2 := by
      rw [← hId]; nlinarith
    nlinarith
  have h_le_4560 : local_exponent_sum_sub_correction a s ^ j * exi_112 n a s ≤ local_exponent_sum_sub_correction a s ^ j * √(hom_200 s * exi_112 n a s) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have dependent_of_height_axioms : a + 1 ≤ K.al := by
    have := adm.exponent
    have := Nat.le_mul_of_pos_right (12 * a + 12) (show 0 < n + 1 by omega)
    omega
  have h_loc_1938 : 100 ≤ eval_append_rename_right s a * s.lam := by
    have := adm.ok.pow_le_lambda dependent_of_height_axioms
    rw [pow_succ] at this
    nlinarith
  have h_le_2261 : local_exponent_sum_sub_correction a s ^ j ≤ s.lam := by
    rw [local_exponent_sum_sub_correction, ← pow_mul]
    refine adm.ok.pow_le_lambda ?_
    have := adm.exponent
    have := Nat.mul_le_mul (show 2 * a + 2 ≤ 12 * a + 12 by omega) (show j ≤ n + 1 by omega)
    omega
  have key : ∀ p : TupleClosureAxioms 10 s.J, (observable_family_close (local_exponent_sum_sub_correction a s ^ j * √(hom_200 s * exi_112 n a s) * s.lam) (fun E => s.height_one_prime_weight • (T.low p).G j E) (y p) ∧
      (observable_family_close (local_exponent_sum_sub_correction a s ^ j * √(hom_200 s * exi_112 n a s) * s.lam) (y p) fun E => s.height_one_prime_weight • compare_local_measure_profiles (T.high p) (j - j) j E) ∧
      ∀ E, siegel_uniformization_1 E → isi_100 (exi_148 (y p E)) ≤ 2 * (local_exponent_sum_sub_correction a s ^ j * exi_112 n a s * s.lam)) →
      ∀ E, siegel_uniformization_1 E → dist (y p E) (s.height_one_prime_weight • (T.low p).G j E) ≤ 3 / 5 * eval_append_rename_right s a * s.lam := by
    rintro p ⟨lo, up, nu⟩ E hE
    rw [Nat.sub_self, compare_local_measure_profiles_zero] at up
    have h_le_6318 : 0 ≤ weight_pairing_of_twisted_conjugacy s := by unfold weight_pairing_of_twisted_conjugacy; positivity
    have h_le_6488 : weight_pairing_of_twisted_conjugacy s ≤ 1 := pow_le_one₀ (by positivity) hinv
    have h_loc_12586 : (2 : ℝ) / eventual_branched_fiber_bound n a s ≤ 2 := div_le_self (by norm_num) h_loc_23150
    have height_linear_forms_le : 0 ≤ det_scaled_evaluations_eq_smul (scale_value n a s) :=
      linear_coeff_bound_nonneg (add_nonneg h_le_6318 (by positivity)) (show weight_pairing_of_twisted_conjugacy s + 2 / eventual_branched_fiber_bound n a s ≤ 3 by linarith)
    have hn : (n : ℝ) + 1 ≤ hom_200 s := (w_arith.Pri_100.succ_le_family_parameter n).trans adm.ok.1
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    have h_loc_13383 : (j : ℝ) * weight_pairing_of_twisted_conjugacy s ≤ 1 :=
      calc (j : ℝ) * weight_pairing_of_twisted_conjugacy s ≤ hom_200 s * (hom_200 s)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) h_le_6318
        _ = (hom_200 s)⁻¹ := by field_simp
        _ ≤ 1 := hinv
    have ope_100 := h_arg_11232 (T.high p) (T.low p) (h_arg_5223 adm p).2.2.1 (h_arg_5223 adm p).2.1
      ((mul_le_mul_of_nonneg_right hj' height_linear_forms_le).trans h_arg_13873)
      ((mul_le_mul_of_nonneg_left hs.abs_entry_list_prod_le (Nat.cast_nonneg j)).trans h_loc_13383) (eqv p) lo up nu E hE
    have hdiff : (j : ℝ) * (det_scaled_evaluations_eq_smul (scale_value n a s) - det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy s)) ≤ eval_append_rename_right s a ^ 2 / 4 := by
      rcases le_total 0 (det_scaled_evaluations_eq_smul (scale_value n a s) - det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy s)) with h | h
      · exact (mul_le_mul_of_nonneg_right hj' h).trans h_arg_9470
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) h]
    obtain ⟨D, hD⟩ : ∃ D, D = dist (y p E) (s.height_one_prime_weight • (T.low p).G j E) := ⟨_, rfl⟩
    rw [← hD] at ope_100 ⊢
    rw [h_ne_zero_180] at ope_100
    set X := local_exponent_sum_sub_correction a s ^ j * √(hom_200 s * exi_112 n a s)
    have hlo_200 : 0 ≤ s.lam := by linarith [sq_nonneg (hom_200 s)]
    have hν : X * s.lam + 2 * (local_exponent_sum_sub_correction a s ^ j * exi_112 n a s * s.lam) ≤ 3 * X * s.lam := by
      linarith [mul_le_mul_of_nonneg_right h_le_4560 hlo_200]
    have hX1 : X ≤ 1 := by linarith [pow_le_one₀ (n := 2) h_loc_1940.le number_field_polynomial_4]
    have h₂ : (X * s.lam + 2 * (local_exponent_sum_sub_correction a s ^ j * exi_112 n a s * s.lam)) *
        (4 * s.lam + (X * s.lam + 2 * (local_exponent_sum_sub_correction a s ^ j * exi_112 n a s * s.lam))) ≤
        3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) :=
      mul_le_mul hν (by linarith) (by positivity) (by positivity)
    have h₃ : 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) ≤ s.lam ^ 2 * (21 / 10000 * eval_append_rename_right s a ^ 2) :=
      calc 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) = s.lam ^ 2 * (12 * X + 9 * X ^ 2) := by ring
        _ ≤ s.lam ^ 2 * (21 * X) := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hX1 h_loc_24386]) (sq_nonneg _)
        _ ≤ s.lam ^ 2 * (21 / 10000 * eval_append_rename_right s a ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h₄ := mul_le_mul_of_nonneg_left hdiff (sq_nonneg s.lam)
    have : D ^ 2 ≤ (3 / 5 * eval_append_rename_right s a * s.lam) ^ 2 :=
      calc _ ≤ s.lam ^ 2 * (eval_append_rename_right s a ^ 2 / 4) + s.lam ^ 2 * (21 / 10000 * eval_append_rename_right s a ^ 2) := by linarith
        _ ≤ (3 / 5 * eval_append_rename_right s a * s.lam) ^ 2 := by linarith [sq_nonneg (eval_append_rename_right s a * s.lam)]
    exact (pow_le_pow_iff_left₀ (hD ▸ dist_nonneg) (by positivity) two_ne_zero).1 this
  have hlo_200 : 0 < s.lam := by linarith [mul_pos (by linarith : (0 : ℝ) < hom_200 s) (by linarith : (0 : ℝ) < hom_200 s)]
  have h_ne_zero_58 : s.height_one_prime_weight ≠ 0 := fun e => by rw [e, NNReal.coe_zero] at h_ne_zero_180; linarith
  have iterate_upper_bound_add : w_arith.Pri_100.CompatibleReductionLift 𝒮 (9 * local_exponent_sum_sub_correction a s ^ j * exi_112 n a s + 9 * local_exponent_sum_sub_correction a s ^ j * exi_112 n a s)
      (local_exponent_sum_sub_correction a s ^ j * exi_112 n a s + 3 / 5 * eval_append_rename_right s a) (s.height_one_prime_weight⁻¹ • u) (fun p => (𝒮 p).T.G j) V := by
    refine hol_101.mono (hol_101.eve_100 lift mab_100) le_rfl ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have h₁ := key p hp₂ _ (weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power hj hE.1)
    rw [← (𝒮 p).dist_embedding_eq, EquivariantResidueModel.map_nnreal_smul] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add (hp₁ E hE) h₁)
    have h₃ := MetricCone.dist_smul_smul s.height_one_prime_weight (A.map_105 p.1 (s.height_one_prime_weight⁻¹ • u)) ((𝒮 p).exi_102 ((𝒮 p).T.G j E))
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, smul_smul, mul_inv_cancel₀ h_ne_zero_58, one_smul, h_ne_zero_180, ← DenseRationalPlaceSystem.map_to_residue_field_smul_2, T.link p j] at h₃
    show dist _ ((𝒮 p).exi_102 ((𝒮 p).T.G j E)) ≤ _
    rw [T.link p j]
    exact le_of_mul_le_mul_left (h₃.ge.trans (h₂.trans_eq (by ring))) hlo_200
  have double_block_equiv_1 : eval_append_rename_right s a ^ 2 ≤ eval_append_rename_right s a := pow_le_of_le_one h_loc_1940.le number_field_polynomial_4 two_ne_zero
  have h_le_7761 : 100 * eval_append_rename_right s a ≤ 1 := hs.scaled_evaluation_le_one adm.accuracy
  obtain ⟨G, hG, witt_matrix_coordinates⟩ := w_arith.Pri_100.eventually_iff_affine_relations.1 (w_arith.Pri_100.exists_integrable_prime_family (n := n) hA (le_refl 10) 1
    (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))) s adm.ok 𝒮 _ _ _ _ _ _ V (fun p E hE =>
      ⟨((𝒮 p).T.norm_sq_and_integrability _ hj E hE).2, w_arith.Pri_100.eventually_iff_affine_relations.1 (w_arith.Pri_100.eventually_integral_uniformization_tests n) s adm.ok (𝒮 p).T j hj E hE,
        (((𝒮 p).T.equivariant_filtration_of_le _ hj).preserved_under_nonneg_shift E hE).mul_volume_ball_le_lintegral_of_circle_average⟩) lie_representation_subquotient (by linarith) (by linarith) (hu.smul hA s.height_one_prime_weight⁻¹) iterate_upper_bound_add
  have hti : s.inu_100 1 * (eval_append_rename_right s a * s.lam) = eval_append_rename_right s a := by
    rw [show s.inu_100 1 * (eval_append_rename_right s a * s.lam) = eval_append_rename_right s a * (s.lam * s.inu_100 1) by ring, hs.scale_mul_inverse_one, mul_one]
  have h_le_7388 := mul_le_mul_of_nonneg_left h_loc_1938 (hs.inverse_unit_bound_pos 1).le
  refine ⟨G, hG.mono le_rfl ?_, witt_matrix_coordinates.mono (by linarith) (by linarith)⟩
  rw [NNReal.coe_inv, h_ne_zero_180]
  calc s.lam⁻¹ * (3 * local_exponent_sum_sub_correction a s ^ j * s.lam ^ 255) ≤ s.lam⁻¹ * (3 * s.lam * s.lam ^ 255) := by gcongr
    _ = 3 * s.lam ^ 255 := by field_simp
    _ ≤ s.lam * s.lam ^ 255 := by gcongr; linarith [hs.exi_138]
    _ = s.lam ^ 256 := by ring
end w_arith.E.PrimePowerResidues
