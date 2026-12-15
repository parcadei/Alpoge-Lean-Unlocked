module
public import P.ResidueCellEstimate_M85243
public import P.SumCharacterEqJointCondition_M70864
public import P.SquareCornerBounds_M08298
public import P.CombineResidueCoordinatesSpec_M58629
public import P.CombineResidueFamilies_M10520
public import P.FinsetSumCharacterCongr_M50030
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.MatrixBoundsOfEntrywiseApprox_M59184
public import P.FiltrationSumProjection_M65838
public import P.BinarySumComm_M19347

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem invariant_pair_approximation_estimate {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : ℕ} [NeZero Q]
    [NeZero q] {a : ℕ → ℝ → ℝ≥0} (hq : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ : Real.log Q ≤ sc.T / 2)
    (J : σ → w.InvariantPairApproximation sc Q a) (ζ : ResidueCellEstimate w sc q a) {B : characteristic_locus → σ → ZMod Q} {Z : characteristic_locus → σ → ZMod q}
    (h_mem_481 : siegel_uniformization_1 fun o => (B o, Z o)) :
    matrix_family_bilinear_form (w.invariant_approximation_element (q := fun _ => Q) (a := fun _ => a) J (fun α o => B o α + ((Z o α).val : ZMod Q)))
             (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤
      Real.sqrt (Fintype.card σ) / sc.T * isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) := by
  classical
  set F := witt_lift_matrix_condition w.A.toNormalizedMeasureAction B with hF
  have hpi : siegel_uniformization_1 (fun o α => (B o α, Z o α)) := by
    exact FiniteIndexData.uniformization_comp_1
      (FiniteIndexData.uniform_fibers_of_equiv (Equiv.arrowProdEquivProdArrow σ (fun _ => ZMod Q) (fun _ => ZMod q)).symm) _ h_mem_481
  obtain ⟨h_loc_23147, hind⟩ := (joint_iff_marginals_and_independence (E := fun α o => (B o α, Z o α))).1 hpi
  obtain ⟨hB, int_109, h_arg_4132⟩ := uniform_pair_iff.1 h_mem_481
  obtain ⟨h_arg_7019, h_arg_9102⟩ := (joint_iff_marginals_and_independence (E := fun α o => B o α)).1 hB
  have hX : siegel_uniformization_1 fun o => combine_residue_families_1 (B o) (Z o) :=
    FiniteIndexData.uniformization_comp_1 BlockNormalForm.combine_residue_coordinates_spec _ h_mem_481
  obtain ⟨h_arg_6567, -⟩ := (joint_iff_marginals_and_independence (E := fun α o => combine_residue_families_1 (B o) (Z o) α)).1 hX
  set a : σ → w.A.M.F := fun α => (J α).Y (fun o => B o α + ((Z o α).val : ZMod Q)) with ha
  set b : σ → w.A.M.F := fun α => ζ.Y (fun o => Z o α) with hb
  set f : σ → w.A.M.F := fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => B o α) with hf
  have period_pairing_add_left_1 : ∀ α, bou_100 (fun o => (B o α, Z o α)) (a α) ∧ (a α).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun α =>
    ⟨((J α).fix _ (h_arg_6567 α)).mono (FiniteMeasureModels.observable_relation_comp_1 (fun o => (B o α, Z o α)) fun p => p.1 + (p.2.val : ZMod Q)),
      (J α).mean _ (h_arg_6567 α)⟩
  have hfb : ∀ α, bou_100 (fun o => (B o α, Z o α)) (b α) ∧ (b α).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun α =>
    ⟨(ζ.fix _ (FiniteMeasureModels.uniformization_right (h_loc_23147 α))).mono (FiniteMeasureModels.observable_relation_comp_1 (fun o => (B o α, Z o α)) Prod.snd),
      ζ.mean _ (FiniteMeasureModels.uniformization_right (h_loc_23147 α))⟩
  have hff : ∀ α, bou_100 (fun o => (B o α, Z o α)) (f α) ∧ (f α).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun α =>
    ⟨(bounded_parameter_set_of_loc (h_arg_7019 α).1).mono (FiniteMeasureModels.observable_relation_comp_1 (fun o => (B o α, Z o α)) Prod.fst),
      FiniteIndexData.projection_coloring_eq_zero_2 _ (h_arg_7019 α).1⟩
  have hFf : prime_power_fiber_scaling_finset_sum Finset.univ f = F := com_125.sum_character_eq_joint_condition w.A h_arg_9102 fun α => (h_arg_7019 α).1
  have h1 : (2 * (1 / 2 : ℝ≥0)) = 1 := by norm_num
  have hL := com_125.orthogonal_sum_box_add w.A hind a f period_pairing_add_left_1 hff (1 / 2)
  have hR := com_125.orthogonal_sum_box_add w.A hind b f hfb hff (1 / 2)
  rw [h1, one_smul, hFf] at hL hR
  simp only [one_smul] at hL hR
  have hcell : ∀ α, dist (a α ⊞₂ f α) (b α ⊞₂ f α) ≤ 1 / sc.T := by
    intro α
    have h := ζ.cell Q hq hQ (J α) (fun o => B o α) (fun o => Z o α) (h_loc_23147 α)
    have he : valuation_of_directional_difference (fun o => B o α) (exists_uniform_adjoint_residual_bound fun o => Z o α) = fun o => B o α + ((Z o α).val : ZMod Q) := by
      funext o
      simp [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound]
    rw [he] at h
    exact h
  have hfix : ∀ k, bou_100 (fun o => (B o k, Z o k)) (a k ⊞₂ f k) ∧ (a k ⊞₂ f k).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun k =>
    ⟨ModularMeasure_3.exists_uniform_witt_bound_1 (period_pairing_add_left_1 k).1 (hff k).1, by rw [Mri_100.filtration_sum_projection, (period_pairing_add_left_1 k).2, (hff k).2, add_zero]⟩
  have h_loc_19603 : ∀ k, bou_100 (fun o => (B o k, Z o k)) (b k ⊞₂ f k) ∧ (b k ⊞₂ f k).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun k =>
    ⟨ModularMeasure_3.exists_uniform_witt_bound_1 (hfb k).1 (hff k).1, by rw [Mri_100.filtration_sum_projection, (hfb k).2, (hff k).2, add_zero]⟩
  have has_deriv_at_linear_mul_difference := com_125.dist_sum_sq_eq_sum w.A hind _ _ hfix h_loc_19603
  have hT : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_le_6417 : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun k => a k ⊞₂ f k) (prime_power_fiber_scaling_finset_sum Finset.univ fun k => b k ⊞₂ f k) ≤
      Real.sqrt (Fintype.card σ) / sc.T := by
    have hs : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun k => a k ⊞₂ f k) (prime_power_fiber_scaling_finset_sum Finset.univ fun k => b k ⊞₂ f k) ^ 2 ≤
        (Real.sqrt (Fintype.card σ) / sc.T) ^ 2 := by
      rw [has_deriv_at_linear_mul_difference, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ k, dist (a k ⊞₂ f k) (b k ⊞₂ f k) ^ 2 ≤ ∑ _k : σ, (1 / sc.T) ^ 2 :=
            Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hcell k) 2
        _ = (Fintype.card σ : ℝ) / sc.T ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow, one_pow]; ring
    exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 hs
  have hpz : bou_100 Z (prime_power_fiber_scaling_finset_sum Finset.univ b) ∧ (prime_power_fiber_scaling_finset_sum Finset.univ b).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
    ⟨(Inv_100.wei_100 fun _ : σ => ζ.toInv_100).fix Z int_109, (Inv_100.wei_100 fun _ : σ => ζ.toInv_100).mean Z int_109⟩
  have h_ne_zero_827 : matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ b) F = 0 := by
    have h := PrimeIndexedMeasures.bilinear_add_eq_right_of_indep h_arg_4132.symm (mem_polar_cone_of_action_eq_zero hpz.2) hpz.1 ((box_cone_and_is_closed_of_bounded_parameters B).1.zero) (bounded_parameter_set_of_loc hB.1)
    rwa [box_zero_eq_top, bilinear_form_zero_left] at h
  have e1 := ContinuousWeights.bilinear_form_add_smul_right F (prime_power_fiber_scaling_finset_sum Finset.univ a) 1
  have e2 := ContinuousWeights.bilinear_form_add_smul_right F (prime_power_fiber_scaling_finset_sum Finset.univ b) 1
  rw [one_smul, hL] at e1
  rw [one_smul, hR] at e2
  have hq4 := pairing_mixed_sub_le (prime_power_fiber_scaling_finset_sum Finset.univ fun k => a k ⊞₂ f k) (prime_power_fiber_scaling_finset_sum Finset.univ fun k => b k ⊞₂ f k) F 0
  rw [bilinear_form_zero_right, bilinear_form_zero_right] at hq4
  have hn : dist F 0 = isi_100 F := rfl
  rw [hn] at hq4
  have h_loc_12245 : 0 ≤ isi_100 F := dist_nonneg
  change matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ a) F ≤ _
  rw [matrix_family_pairing_comm] at h_ne_zero_827
  rw [matrix_family_pairing_comm (prime_power_fiber_scaling_finset_sum Finset.univ fun k => a k ⊞₂ f k) F,
    matrix_family_pairing_comm (prime_power_fiber_scaling_finset_sum Finset.univ fun k => b k ⊞₂ f k) F] at hq4
  have hm := mul_le_mul_of_nonneg_right h_le_6417 h_loc_12245
  rw [matrix_family_pairing_comm]
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4
