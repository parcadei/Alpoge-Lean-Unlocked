module

public import P.MarkedResidueTransform_M22682
public import P.ExistsIterateCloseToConstant_M47972
public import P.LocalComponentLifting_M51577
public import P.IndexedPresentationEstimate_M11065
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.FiniteWeightedFiberBound_M01786
public import P.WeightedFiberEstimateOfEntropy_M61922
public import P.FrameMatrixMulApplyMono_M48652
public import P.EntropyLeLogCardOfLoc_M03106
public import P.SubgradientEstimateOfAntitone_M85872
public import P.FamilyBoundSmulOfLe_M95202

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Pair

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition ExtendedRiemannHypothesis_1.complex_period_condition.PrimeMeasure_17

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem residue_translate_minimization (v : marked_geometric_fiber) (X : characteristic_locus → ∀ α, ZMod (Q' α)) (A : characteristic_locus → ∀ α, ZMod (Q α))
    (h_loc_12507 : siegel_uniformization_1 (exi_114 X A)) (α : Φ × Fin (r + 1)) :
    siegel_uniformization_1 (fun o => residue_translate (A o) (fiber_weight_transform v (lift (X o))) α) := by
  obtain ⟨-, hA, h_arg_4935⟩ := uniform_pair_iff.1 h_loc_12507
  have h_le_2083 : siegel_uniformization_1 fun o => A o α := ((joint_iff_marginals_and_independence (E := fun α o => A o α)).1 hA).1 α
  have hi : Indep (fun o => A o α) X :=
    ResidueSums.indep_of_observable_left (Y := fun o => A o α) h_arg_4935.symm (fun ω ω' h => congrFun h α)
  exact (Indep.finite_polynomial_system_estimate h_le_2083 hi fun x => Equiv.addRight (((fiber_weight_transform v (lift x) α : ℤ)) : ZMod (Q α))).1

private theorem scale_error_le_half_inv {T : ℝ} (hT : 100 ≤ T) : int_to_lex_product (2 * (3 * (T ^ 4)⁻¹)) T ≤ T⁻¹ / 2 := by
  have adj_101 : 0 < T := by linarith
  unfold int_to_lex_product
  have r : (2 * (3 * (T ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (T ^ 3)⁻¹ := by
    rw [show 2 * (3 * (T ^ 4)⁻¹) = 6 * (T ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast T 4, ← Real.rpow_mul adj_101.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have spe_100 : 2 * (3 * (T ^ 4)⁻¹) * T = 6 * (T ^ 3)⁻¹ := by field_simp; ring
  have finite_prime_condition_of_max_valuation_diff : (T⁻¹ / 2) ^ 2 = (T ^ 3)⁻¹ * (T / 4) := by field_simp; ring
  rw [spe_100, finite_prime_condition_of_max_valuation_diff]
  have h3 : 0 < (T ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ T / 4 by linarith) h3.le
  linarith

private theorem mul_error_le_inv_sqrt {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {N : ℝ} (hN : N ≤ sc.T ^ (1 / 1000 : ℝ)) :
    N * sc.e ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have he := aev_102.2.2
  have he0 := sc.ramification_index_pos
  rcases le_or_gt N 0 with lie_103 | lie_103
  · have : N * sc.e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg lie_103 he0.le
    exact this.trans (Real.rpow_nonneg adj_101.le _)
  calc N * sc.e ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-20 : ℝ) := mul_le_mul hN he he0.le (by positivity)
    _ = sc.T ^ ((1 / 1000 : ℝ) + (-20)) := (Real.rpow_add adj_101 _ _).symm
    _ ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem pair_approx_log_bound {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (v : marked_geometric_fiber) (ρ₀ : ℝ≥0)
    (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.InvariantPairApproximation sc (Q α) (g α)) (exh_100 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : characteristic_locus → ∀ α, ZMod (Q' α)) (A : characteristic_locus → ∀ α, ZMod (Q α)) (h_loc_12507 : siegel_uniformization_1 (exi_114 X A)) :
    sc.ω.hol_101 (sc.T ^ (-(1 / 2 : ℝ))) fun P =>
      dist (w.A.map_105 P (siegel_family_statistic v ρ₀ (product_siegel_family ρ₀ J) (exi_114 X A)))
        (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => wt ρ₀ α •
            w.A.map_105 P ((J α).Y fun o => residue_translate (A o) (fiber_weight_transform v (lift (X o))) α)) ⊞₂
          exists_iterate_close_to_constant (w.A.res P) (fun α o => A o α) (wt ρ₀)) ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
  classical
  have hT := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have he0 := sc.ramification_index_pos
  have hu1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow pol_110 (by norm_num)
  have h_loc_1774 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨-, hA, -⟩ := uniform_pair_iff.1 h_loc_12507
  obtain ⟨h_le_2083, hAI⟩ := (joint_iff_marginals_and_independence (E := fun α o => A o α)).1 hA
  have hB := residue_translate_minimization v X A h_loc_12507
  have hwt : ∀ α : Φ × Fin (r + 1), (wt ρ₀ α : ℝ) ≤ sc.T := by
    intro α
    have h1 : ((r - (α.2 : ℕ) : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r _
    simp only [wt, NNReal.coe_add, NNReal.coe_natCast]
    linarith
  have h_ne_zero_1243 : (10 : ℝ) ^ 10 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) aev_102.1
  have h_loc_6344 : sc.e * sc.T ^ 20 ≤ 1 := by
    have h := aev_102.2.2
    have h_le_6587 : sc.T ^ (20 : ℝ) = sc.T ^ (20 : ℕ) := by exact_mod_cast Real.rpow_natCast sc.T 20
    rw [Real.rpow_neg adj_101.le, h_le_6587] at h
    calc sc.e * sc.T ^ 20 ≤ (sc.T ^ 20)⁻¹ * sc.T ^ 20 := mul_le_mul_of_nonneg_right h (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have h_loc_17865 : sc.T * sc.e ≤ 1 := by
    have h := le_inv_of_mul_pow_le_one pol_110 he0 h_loc_6344
    calc sc.T * sc.e ≤ sc.T * sc.T⁻¹ := mul_le_mul_of_nonneg_left h adj_101.le
      _ = 1 := mul_inv_cancel₀ adj_101.ne'
  obtain ⟨h_mem_1944, h_loc_23519, hme_113, h_loc_24536, he1⟩ := scale_div_error_bounds pol_110 hle_120 he0 h_loc_6344
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := pol_110.trans hle_120
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.bound_trans_eq
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) + 1 with h_loc_22791
  have hN1 : (1 : ℝ) ≤ N := by simp [h_loc_22791]; positivity
  have hN2 : (N : ℝ) ≤ 2 * sc.T := by
    have : (N : ℝ) = Fintype.card (Φ × Fin (r + 1)) + 1 := by simp [h_loc_22791]
    linarith
  set B := fun α : Φ × Fin (r + 1) => fun o => residue_translate (A o) (fiber_weight_transform v (lift (X o))) α with h_arg_4920
  have hentry : siegel_family_statistic v ρ₀ (product_siegel_family ρ₀ J) (exi_114 X A) =
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α => wt ρ₀ α • (J α).Y (B α)) ⊞₂ exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α o => A o α) (wt ρ₀) := by
    rw [← valuation_prefix_add w.A.toNormalizedMeasureAction ⟨2, by norm_num, by norm_num⟩ ρ₀ A hA]
    rfl
  have h_mem_1488 : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))),
      w.WeightedFiberEstimate (wt ρ₀ α • (J α).Y (B α)) (sc.T * sc.G) (sc.T * sc.G) (sc.T * sc.e) := by
    intro α _
    refine FlatUltrafilterModel.WeightedFiberEstimate.mono (w := w) (FlatUltrafilterModel.WeightedFiberEstimate.smul w ((J α).approx _ (hB α)) (wt ρ₀ α)) ?_ ?_ ?_
    · exact mul_le_mul_of_nonneg_right (hwt α) (by linarith)
    · exact mul_le_mul_of_nonneg_right (hwt α) (by linarith)
    · exact mul_le_mul_of_nonneg_right (hwt α) he0.le
  have h_mem_1685 : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), (wt ρ₀ α • (J α).Y (B α)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    intro α _
    rw [Mri_100.residue_weight_eq_succ, (J α).mean _ (hB α), mul_zero]
  obtain ⟨h_loc_2793, h_mem_2078⟩ := w.finite_weighted_fiber_bound Finset.univ (N := N) (by simp [h_loc_22791]) (by simp [h_loc_22791])
    (fun α => wt ρ₀ α • (J α).Y (B α)) (fun _ => 1) sc.ω (e₁ := sc.e) h_mem_1685 h_mem_1488 (fun _ _ => le_rfl)
    (by nlinarith) (mul_nonneg adj_101.le (by linarith)) (mul_pos adj_101 he0) h_loc_17865 he0 rfl
    (large_parameter_power_estimate pol_110 h_loc_17865 h_mem_1944 h_loc_23519 hme_113 he0 (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) (h_ne_zero_1243.trans h_mem_1944)) hN1
      (by linarith) continuous_matrix_eq hΛ)
  have h_mem_377 : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))),
      w.WeightedFiberEstimate (wt ρ₀ α • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => A o α)) (10 * sc.T ^ 6) (4000 * sc.T ^ 2)
        (sc.T * (sc.T ^ 3)⁻¹) := by
    intro α _
    have hH : H (fun o => A o α) ≤ sc.T ^ 2 := by
      refine (com_125.entropy_le_log_card_of_loc (h_le_2083 α).1).trans ?_
      rw [ZMod.card]
      nlinarith [exh_100 α]
    have combined_bound_eq : (sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
    refine FlatUltrafilterModel.WeightedFiberEstimate.mono (w := w) (FlatUltrafilterModel.WeightedFiberEstimate.smul w (weighted_fiber_estimate_of_entropy w (h_le_2083 α).1 pol_110 (by positivity) combined_bound_eq hH)
      (wt ρ₀ α)) ?_ ?_ ?_
    · rw [div_inv_eq_mul]
      calc (wt ρ₀ α : ℝ) * (10 * sc.T ^ 2 * sc.T ^ 3) ≤ sc.T * (10 * sc.T ^ 2 * sc.T ^ 3) :=
            mul_le_mul_of_nonneg_right (hwt α) (by positivity)
        _ = 10 * sc.T ^ 6 := by ring
    · calc (wt ρ₀ α : ℝ) * (2000 * (sc.T + 1)) ≤ sc.T * (2000 * (sc.T + 1)) :=
            mul_le_mul_of_nonneg_right (hwt α) (by positivity)
        _ ≤ 4000 * sc.T ^ 2 := by nlinarith
    · exact mul_le_mul_of_nonneg_right (hwt α) (by positivity)
  have h_loc_24690 : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))),
      (wt ρ₀ α • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => A o α)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    intro α _
    have h0 : (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => A o α).mul_volume_ball_le_lintegral_of_circle_average = 0 := (w.A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local (h_le_2083 α).1)).1
    rw [Mri_100.residue_weight_eq_succ, h0, mul_zero]
  obtain ⟨hPa, -⟩ := w.finite_weighted_fiber_bound Finset.univ (N := N) (by simp [h_loc_22791]) (by simp [h_loc_22791])
    (fun α => wt ρ₀ α • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => A o α)) (fun _ => 1) sc.ω (e₁ := 1) h_loc_24690 h_mem_377
    (fun _ _ => le_rfl) (by nlinarith [pow_le_pow_left₀ (by norm_num) pol_110 6]) (by positivity) (by positivity)
    (by rw [mul_inv_le_iff₀ (by positivity)]; nlinarith [one_le_pow₀ pol_110 (n := 2)]) one_pos rfl
    (polynomial_log_error_estimate h_ne_zero_1243 hN1 hN2 h_loc_24536 hΛ)
  simp only [one_smul] at h_loc_2793 h_mem_2078 hPa
  have h_analytic_34 : w.WeightedFiberEstimate (exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α o => A o α) (wt ρ₀)) _ _ _ := hPa
  set S₁ : ℝ := N * (sc.T * sc.G + 2) with hS₁
  set S₂ : ℝ := N * (10 * sc.T ^ 6 + 2) with hS₂
  set RootCorootAxioms : ℝ := 2 * S₁ + 2 * S₂ + 2 with h_le_6888
  set L : ℝ := sc.G / sc.e with hL
  have h_loc_20382 : 0 ≤ S₁ := mul_nonneg (Nat.cast_nonneg _) (by nlinarith)
  have h_le_4210 : 0 ≤ S₂ := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have hK : 0 < (L ^ 10)⁻¹ := inv_pos.2 (pow_pos (div_pos (by linarith) he0) 10)
  have h3 := w.polynomial_exception_bound h_loc_2793 h_analytic_34 he0 (S := RootCorootAxioms) (by linarith) (by linarith) hK sc.ω
  have szp_100 := indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω h_mem_2078 h3
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω szp_100 ?_ ?_
  · exact subgradient_estimate_of_antitone h_ne_zero_1243 h_loc_17865 h_loc_6344 h_mem_1944 h_loc_24536 h_loc_23519 hme_113 he0 hN1 hN2 continuous_matrix_eq hΛ
  · intro P _ ⟨hPJ, h_loc_4302⟩
    have eval2_smul_of_is_homogeneous : (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.A.map_105 P (wt ρ₀ α • (J α).Y (B α))) =
        prime_power_fiber_scaling_finset_sum Finset.univ fun α => wt ρ₀ α • w.A.map_105 P ((J α).Y (B α)) := by
      congr 1
      funext α
      exact DenseRationalPlaceSystem.map_to_residue_field_smul_2 P _ _
    rw [eval2_smul_of_is_homogeneous] at hPJ
    have h_le_8669 : w.A.map_105 P (exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α o => A o α) (wt ρ₀)) =
        exists_iterate_close_to_constant (w.A.res P) (fun α o => A o α) (wt ρ₀) := restriction_commutes_with_iteration w P hAI (fun α => (h_le_2083 α).1) (wt ρ₀)
    rw [h_le_8669] at h_loc_4302
    rw [hentry]
    refine (dist_triangle _ (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => wt ρ₀ α • (J α).Y (B α)) ⊞₂
      exists_iterate_close_to_constant (w.A.res P) (fun α o => A o α) (wt ρ₀)) _).trans ?_
    refine (add_le_add h_loc_4302 ((dist_translate_scaled_sum _ _ _ _).trans (add_le_add hPJ (le_of_eq (dist_self _))))).trans ?_
    exact valuation_derivation_change_le h_ne_zero_1243 h_loc_17865 h_loc_6344 he0 h_mem_1944 h_loc_24536 h_loc_23519 hme_113 hN1 hN2 continuous_matrix_eq

theorem pair_approx_card_bound {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (v : marked_geometric_fiber) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.InvariantPairApproximation sc (Q α) (g α)) (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : characteristic_locus → ∀ α, ZMod (Q' α)) (A : characteristic_locus → ∀ α, ZMod (Q α)) (h_loc_12507 : siegel_uniformization_1 (exi_114 X A)) :
    sc.ω.hol_101 (sc.T ^ (-(1 / 2 : ℝ))) fun P => ∀ α, ∀ E' : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 E' →
      thi_100 (fun o => E' o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound fun o' => residue_translate (A o') (fiber_weight_transform v (lift (X o'))) α) o) ≤ 3 * (sc.T ^ 4)⁻¹ →
      dist (w.A.map_105 P ((J α).Y fun o => residue_translate (A o) (fiber_weight_transform v (lift (X o))) α)) (w.con_100 P sc.n (g α) E') ≤
        3 / sc.T := by
  classical
  have hT := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have h_lt_227 : 0 < sc.T⁻¹ := by positivity
  have hτ' : sc.τ ≤ 3 * (sc.T ^ 4)⁻¹ := by
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.ramification_index_pos.le adj_101.le
    have h1 : sc.e / sc.T ≤ sc.T⁻¹ := by
      rw [div_le_iff₀ adj_101]
      have : sc.T⁻¹ * sc.T = 1 := inv_mul_cancel₀ adj_101.ne'
      have := sc.linear_count_le_log_cube
      rw [one_div] at this
      nlinarith
    have h2 := pow_le_pow_left₀ h0 h1 4
    have h3 : (0 : ℝ) ≤ (sc.T ^ 4)⁻¹ := by positivity
    rw [← inv_pow] at h3 ⊢
    linarith [sc.tau_eq_1]
  have hτ2 : 2 * (3 * (sc.T ^ 4)⁻¹) ≤ 1 := by
    have : (sc.T ^ 4)⁻¹ ≤ sc.T⁻¹ := by
      rw [← inv_pow]; exact pow_le_of_le_one h_lt_227.le (by rw [inv_le_one₀ adj_101]; linarith) (by norm_num)
    have : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
    linarith
  have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
  have h_loc_19448 : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
    pow_le_pow_left₀ (hP0 P hP).le (sc.exists_computable_growth_exponent P hP).2 _
  have hq : ∀ (q : ℕ) [NeZero q], 10 * sc.Y ^ sc.n ≤ sc.τ * q →
      ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q ≤ sc.τ := by
    intro q _ hq P hP
    have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [div_le_iff₀ tan_101]
    have := h_loc_19448 P hP
    have : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by have := hP0 P hP; positivity
    linarith
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.exists_computable_growth_exponent P hP).2
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ sc.T := sc.log_bound_eq
  have hN : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), sc.ω.hol_101 sc.e fun P =>
      ∀ E' : characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
        modular_event_bound (3 * (sc.T ^ 4)⁻¹) E' (exists_uniform_adjoint_residual_bound fun o => residue_translate (A o) (fiber_weight_transform v (lift (X o))) α) →
        dist (w.A.map_105 P ((J α).Y fun o => residue_translate (A o) (fiber_weight_transform v (lift (X o))) α)) (w.con_100 P sc.n (g α) E') ≤
          sc.e + 4 * int_to_lex_product (2 * (3 * (sc.T ^ 4)⁻¹)) sc.T := by
    intro α _
    obtain ⟨J', hJ'⟩ := FlatUltrafilterModel.EquivariantApproximation.indexed_presentation_estimate w (J α).toEquivariantApproximation (J α).concatenate_intervals (J α).le_one hτ' hτ2
      (hq (Q α) (J α).hat) hh
    have h := J'.names _ (residue_translate_minimization v X A h_loc_12507 α)
    rw [hJ'] at h
    exact h
  have szp_100 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset sc.ω Finset.univ (fun _ => sc.e) _ hN
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω szp_100 ?_ ?_
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact mul_error_le_inv_sqrt aev_102 hnm
  · intro P _ hP α E' hle_121 hpr
    have h := hP α (Finset.mem_univ _) E' ⟨hle_121, hpr⟩
    have hk := scale_error_le_half_inv hT
    have he1 : sc.e ≤ sc.T⁻¹ := by have := sc.linear_count_le_log_cube; rwa [one_div] at this
    rw [div_eq_mul_inv]
    linarith


end ExtendedRiemannHypothesis_1.Pair
