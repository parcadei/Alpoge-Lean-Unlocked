module

public import P.SquareCornerBoundsMap_M16091
import P.IndependentFactorEstimate_M13521
import P.IndepCoordRestrict_M21759
import P.ResidueCellEstimateComparison_M73642
import P.HeightLeOfSumBounds_M10499
import P.LocalSizeAddLe_M30703
import P.InvariantSiegelFamilyExt_M89178
import P.SumCharacterEqJointCondition_M70864
import P.DistMidSqLe_M89966

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteMetricWeights

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem siegel_uniformization_unit_shear {V : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : siegel_uniformization_1 V) :
    siegel_uniformization_1 fun o => (combine_residue_families_1 (V o).1 (V o).2, (V o).2) := by
  let e : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ≃ ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :=
    { toFun := fun a => (combine_residue_families_1 a.1 a.2, a.2)
      invFun := fun a => (fun α => a.1 α - ((a.2 α).val : ZMod (q α)), a.2)
      left_inv := fun a => by
        refine Prod.ext ?_ rfl
        funext α
        simp [combine_residue_families_1]
      right_inv := fun a => by
        refine Prod.ext ?_ rfl
        funext α
        simp [combine_residue_families_1] }
  exact uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv e) V hV

omit [Fintype σ] [DecidableEq σ] [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] in
theorem valuation_matrix_projection (V : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :
    witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (combine_residue_families_1 (V o).1 (V o).2, (V o).2)) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction V := by
  refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · rw [h]
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine Prod.ext ?_ h2
    funext α
    have := congrFun h1 α
    simp only [combine_residue_families_1] at this
    rw [h2] at this
    exact add_right_cancel this

theorem residue_moment_family_bound {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} (hT : modular_divisibility_data_condition_1 sc)
    (ζ : ∀ α, ResidueCellEstimate w sc (q α) (a α)) (ζ' : ∀ α, ResidueCellEstimate w sc (q' α) (a α)) (hζ : ∀ α, ResidueMomentBounds (ζ α))
    (hζ' : ∀ α, ResidueMomentBounds (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J : ∀ α, w.InvariantPairApproximation sc (Q α) (a α))
    {V : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : siegel_uniformization_1 V) :
    dist ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y (fun o => combine_residue_families_1 (V o).1 (V o).2) ⊞₂
        witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1))
      ((Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y (fun o => (V o).2) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1)) ≤
      √(Fintype.card σ) * neg_mul_error_bound sc 2 := by
  classical
  have h_loc_8499 : siegel_uniformization_1 fun o => (V o).1 := (PrimeIndexedMeasures.uniform_marginals_and_independence hV).1
  have h_loc_14607 : siegel_uniformization_1 fun o => combine_residue_families_1 (V o).1 (V o).2 := (PrimeIndexedMeasures.uniform_marginals_and_independence (siegel_uniformization_unit_shear hV)).1
  have hW : siegel_uniformization_1 fun o α => ((V o).1 α, (V o).2 α) := by
    have h := uniformization_comp_1
      (FiniteIndexData.uniform_fibers_of_equiv (FiniteIndexData.prod_fun_equiv (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α)))) V hV
    exact h
  obtain ⟨h_arg_6384, h_arg_10840⟩ := joint_iff_marginals_and_independence.mp hW
  obtain ⟨h_arg_2852, h_arg_9953⟩ := joint_iff_marginals_and_independence.mp h_loc_8499
  obtain ⟨h_arg_4579, -⟩ := joint_iff_marginals_and_independence.mp h_loc_14607
  have h_loc_17884 := com_125.sum_character_eq_joint_condition w.A h_arg_9953 fun k => (h_arg_2852 k).1
  have hA : ∀ k, bou_100 (fun o => ((V o).1 k, (V o).2 k)) ((ζ k).Y fun o => combine_residue_families_1 (V o).1 (V o).2 k) ∧
      ((ζ k).Y fun o => combine_residue_families_1 (V o).1 (V o).2 k).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun k =>
    ⟨bou_100.mono ((ζ k).fix _ (h_arg_4579 k)) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [combine_residue_families_1, h.1, h.2],
      (ζ k).mean _ (h_arg_4579 k)⟩
  have hB : ∀ k, bou_100 (fun o => ((V o).1 k, (V o).2 k)) ((ζ' k).Y fun o => (V o).2 k) ∧
      ((ζ' k).Y fun o => (V o).2 k).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun k =>
    ⟨bou_100.mono ((ζ' k).fix _ (PrimeIndexedMeasures.uniform_marginals_and_independence (h_arg_6384 k)).2.1) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [h.2],
      (ζ' k).mean _ (PrimeIndexedMeasures.uniform_marginals_and_independence (h_arg_6384 k)).2.1⟩
  have hF : ∀ k, bou_100 (fun o => ((V o).1 k, (V o).2 k)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).1 k) ∧
      (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).1 k).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun k =>
    ⟨bou_100.mono (bounded_parameter_set_of_loc (h_arg_2852 k).1) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [h.1],
      by simpa [Inv_100.differential_height_data_of_coordinates_2] using (Inv_100.differential_height_data_of_coordinates_2 (w := w) (1 : ℝ≥0)).mean _ (h_arg_2852 k)⟩
  have e1 : (2 * (1 / 2 : ℝ≥0)) = 1 := by norm_num
  have valuation_algebra_map := com_125.orthogonal_sum_box_add w.A h_arg_10840 _ _ hA hF (1 / 2)
  have degree_weight_3 := com_125.orthogonal_sum_box_add w.A h_arg_10840 _ _ hB hF (1 / 2)
  rw [e1, one_smul] at valuation_algebra_map degree_weight_3
  simp only [one_smul] at valuation_algebra_map degree_weight_3
  have hsq := com_125.dist_sum_sq_eq_sum w.A h_arg_10840 _ _
    (fun k => ⟨ModularMeasures.exists_uniform_witt_bound_1 (hA k).1 (hF k).1, by rw [Mri_100.filtration_sum_projection, (hA k).2, (hF k).2, add_zero]⟩)
    (fun k => ⟨ModularMeasures.exists_uniform_witt_bound_1 (hB k).1 (hF k).1, by rw [Mri_100.filtration_sum_projection, (hB k).2, (hF k).2, add_zero]⟩)
  have hk : ∀ k, dist ((ζ k).Y (fun o => combine_residue_families_1 (V o).1 (V o).2 k) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).1 k)
      ((ζ' k).Y (fun o => (V o).2 k) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).1 k) ≤ neg_mul_error_bound sc 2 := fun k =>
    ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.residue_cell_estimate_comparison (hq k) (hQ k) (h_loc_21966 k) hT (J k) (hζ k) (hζ' k) (h_arg_6384 k)
  have hP : (Inv_100.wei_100 fun α => (ζ α).toInv_100).Y (fun o => combine_residue_families_1 (V o).1 (V o).2) ⊞₂
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1) = prime_power_fiber_scaling_finset_sum Finset.univ fun k =>
        (ζ k).Y (fun o => combine_residue_families_1 (V o).1 (V o).2 k) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).1 k := by
    rw [← valuation_algebra_map, h_loc_17884]
    rfl
  have hP' : (Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y (fun o => (V o).2) ⊞₂
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).1) = prime_power_fiber_scaling_finset_sum Finset.univ fun k =>
        (ζ' k).Y (fun o => (V o).2 k) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).1 k := by
    rw [← degree_weight_3, h_loc_17884]
    rfl
  rw [hP, hP']
  have e2 : 0 ≤ neg_mul_error_bound sc 2 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hs : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun k =>
        (ζ k).Y (fun o => combine_residue_families_1 (V o).1 (V o).2 k) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).1 k)
      (prime_power_fiber_scaling_finset_sum Finset.univ fun k => (ζ' k).Y (fun o => (V o).2 k) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).1 k) ^ 2 ≤
      (√(Fintype.card σ) * neg_mul_error_bound sc 2) ^ 2 := by
    rw [hsq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc _ ≤ ∑ _k : σ, neg_mul_error_bound sc 2 ^ 2 := Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hk k) 2
      _ = _ := by simp [Finset.card_univ]
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) e2) two_ne_zero).mp hs

theorem joint_uniformization_coordinates_2 {V : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : siegel_uniformization_1 V) :
    (∀ α, siegel_uniformization_1 fun o => ((V o).1 α, (V o).2 α)) ∧ joint_observable_condition fun α o => ((V o).1 α, (V o).2 α) := by
  have hW : siegel_uniformization_1 fun o => (FiniteIndexData.prod_fun_equiv (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α))) (V o) :=
    uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv FiniteIndexData.prod_fun_equiv) V hV
  exact (joint_iff_marginals_and_independence (E := fun α o => ((V o).1 α, (V o).2 α))).mp hW

theorem residue_cell_moment_bound {q₀ h_arg_7277 : ℕ} [NeZero q₀] [NeZero h_arg_7277] {a₀ : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (hθ : θ ≤ 1)
    {h_loc_4676 : ResidueCellEstimate w sc q₀ a₀} {h_arg_5944 : ResidueCellEstimate w sc h_arg_7277 a₀} (h_loc_21639 : ResidueMomentBounds h_loc_4676) (h_loc_24990 : ResidueMomentBounds h_arg_5944)
    {Z : characteristic_locus → ZMod q₀} {X : characteristic_locus → ZMod h_arg_7277} (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X o))
    (hDX : siegel_uniformization_1 fun o => (Z o + ((X o).val : ZMod q₀), X o)) :
    dist (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (Z o, X o))) (h_loc_4676.Y fun o => Z o + ((X o).val : ZMod q₀)) ^ 2 ≤
      dist (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (Z o, X o))) (h_arg_5944.Y X) ^ 2 + 6 / sc.T := by
  obtain ⟨h_loc_14607, h_loc_20584, h_arg_1662⟩ := PrimeIndexedMeasures.uniform_marginals_and_independence hDX
  obtain ⟨-, -, h_arg_5685⟩ := PrimeIndexedMeasures.uniform_marginals_and_independence h_loc_11117
  have h_loc_23688 : siegel_uniformization_1 fun o => Z o + ((X o).val : ZMod q₀) := h_loc_14607
  have h_loc_6498 : siegel_uniformization_1 X := h_loc_20584
  have h_loc_5336 : Indep (fun o => Z o + ((X o).val : ZMod q₀)) X := h_arg_1662
  have h_loc_16556 : Indep X Z := Indep.symm h_arg_5685
  have transformed_component : bou_100 (fun o => Z o + ((X o).val : ZMod q₀)) (h_loc_4676.Y fun o => Z o + ((X o).val : ZMod q₀)) :=
    h_loc_4676.fix _ h_loc_23688
  have spec_sup_to_inverse : bou_100 X (h_arg_5944.Y X) := h_arg_5944.fix _ h_loc_6498
  have e1 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (Z o, X o)) =
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (fun o => Z o + ((X o).val : ZMod q₀)) X) := by
    refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [exi_114, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [h2] at h1
      simp only [Prod.mk.injEq]
      exact ⟨add_right_cancel h1, h2⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      simp only [exi_114, h1, h2]
  have e2 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (Z o, X o)) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 X Z) := by
    refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [exi_114, Prod.mk.injEq] at h
      simp only [h.1, h.2]
    · simp only [Prod.mk.injEq] at h
      simp only [exi_114, h.1, h.2]
  have iA := (bilinear_pair_of_indep (W := w.A.toNormalizedMeasureAction) h_loc_5336 transformed_component).1
  have mem_period_index_set := (bilinear_pair_of_indep (W := w.A.toNormalizedMeasureAction) h_loc_16556 spec_sup_to_inverse).1
  rw [← e1] at iA
  rw [← e2] at mem_period_index_set
  have n746359 := h_loc_21639.norm_sq_eq_step_sum _ h_loc_23688
  have is_term_of_coordinate_selection := h_loc_21639.of_siegel_uniformization _ h_loc_23688
  have power_bounds_of_rank_le := h_loc_24990.norm_sq_eq_step_sum _ h_loc_6498
  have pB := h_loc_24990.of_siegel_uniformization _ h_loc_6498
  rw [dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, bilinear_form_smul_left, bilinear_form_smul_left, matrix_family_pairing_comm (witt_lift_matrix_condition _ _) (h_loc_4676.Y _),
    matrix_family_pairing_comm (witt_lift_matrix_condition _ _) (h_arg_5944.Y X), iA, mem_period_index_set]
  have hT : 0 < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_ne_zero_1249 : (0 : ℝ) ≤ θ := θ.2
  have h_le_5931 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  rw [abs_le] at n746359 is_term_of_coordinate_selection power_bounds_of_rank_le pB
  have h_loc_24037 : 0 < 1 / sc.T := by positivity
  have abv_100 : 6 / sc.T = 6 * (1 / sc.T) := by ring
  rw [abv_100]
  nlinarith [mul_le_mul_of_nonneg_left (show matrix_family_bilinear_form (h_arg_5944.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) -
    matrix_family_bilinear_form (h_loc_4676.Y fun o => Z o + ((X o).val : ZMod q₀)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => Z o + ((X o).val : ZMod q₀)) ≤
      2 * (1 / sc.T) by linarith) h_ne_zero_1249]

theorem residue_moment_of_modulus_gap {q₀ h_arg_7277 Q₀ : ℕ} [NeZero q₀] [NeZero h_arg_7277] [NeZero Q₀] {a₀ : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ : θ ≤ 1) (hT : modular_divisibility_data_condition_1 sc) {h_arg_5944 : ResidueCellEstimate w sc h_arg_7277 a₀} (h_loc_24990 : ResidueMomentBounds h_arg_5944)
    (hq : (h_arg_7277 : ℝ) * sc.T ^ 4 ≤ q₀) (hQ : (q₀ : ℝ) * sc.T ^ 10 ≤ Q₀)
    (h_loc_21966 : Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ)) (J : w.InvariantPairApproximation sc Q₀ a₀)
    {Z : characteristic_locus → ZMod q₀} {X : characteristic_locus → ZMod h_arg_7277} (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X o)) :
    dist (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (Z o, X o))) (h_arg_5944.Y X) ^ 2 ≤ 6 * (sc.T ^ (1 / 1000 : ℝ) + 1) := by
  have h_loc_20584 : siegel_uniformization_1 X := (PrimeIndexedMeasures.uniform_marginals_and_independence h_loc_11117).2.1
  have power_bounds_of_rank_le := h_loc_24990.norm_sq_eq_step_sum X h_loc_20584
  obtain ⟨E, hE, -⟩ := exists_independent_subset_rank_bound (ZMod Q₀) h_loc_11117.1
  have hG := IntegrableFunctions_9.profile_comparison_self_le_1 J hE
  have h_loc_22471 := hT.2.1
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have h_loc_20774 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (Z o, X o))) ^ 2 = Real.log ((q₀ : ℝ) * h_arg_7277) := by
    rw [local_value_sq_eq h_loc_11117.1, siegel_uniformization_1.H h_loc_11117, Fintype.card_prod, ZMod.card, ZMod.card]
    push_cast
    rfl
  have tan_101 : (0 : ℝ) < q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₀)
  have h_ne_zero_449 : (0 : ℝ) < h_arg_7277 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h_arg_7277)
  have integral_base_eq : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ (by linarith)
  have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith)
  have hlo_172 : (h_arg_7277 : ℝ) ≤ q₀ := le_trans (le_mul_of_one_le_right h_ne_zero_449.le integral_base_eq) hq
  have h_loc_1783 : (q₀ : ℝ) ≤ Q₀ := le_trans (le_mul_of_one_le_right tan_101.le h_ne_zero_1243) hQ
  have l1 : Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := (Real.log_le_log tan_101 h_loc_1783).trans h_loc_21966
  have exists_square_decomposition_of_quartic : Real.log h_arg_7277 ≤ Real.log q₀ := Real.log_le_log h_ne_zero_449 hlo_172
  rw [Real.log_mul tan_101.ne' h_ne_zero_449.ne'] at h_loc_20774
  have hd : dist (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (Z o, X o))) (h_arg_5944.Y X) ≤
      isi_100 (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (Z o, X o))) + isi_100 (h_arg_5944.Y X) := by
    have := dist_triangle (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (Z o, X o))) 0 (h_arg_5944.Y X)
    rwa [dist_comm _ (0 : w.A.M.F), ModularMeasure_8.dist_zero_eq_norm, ModularMeasure_8.dist_zero_eq_norm] at this
  rw [gauss_valuation_smul] at hd
  have h_ne_zero_1249 : (0 : ℝ) ≤ θ := θ.2
  have h_le_5931 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  rw [abs_le] at power_bounds_of_rank_le
  have h_loc_24037 : 1 / sc.T ≤ 1 := by rw [div_le_one adj_101]; linarith
  have n0 : 0 ≤ isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (Z o, X o))) := by
    rw [← ModularMeasure_8.dist_zero_eq_norm]; exact dist_nonneg
  have n1 : 0 ≤ isi_100 (h_arg_5944.Y X) := by
    rw [← ModularMeasure_8.dist_zero_eq_norm]; exact dist_nonneg
  have d0 := dist_nonneg (x := θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (Z o, X o))) (y := h_arg_5944.Y X)
  have h_loc_20848 : ((θ : ℝ) * isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (Z o, X o)))) ^ 2 ≤
      2 * sc.T ^ (1 / 1000 : ℝ) := by
    rw [mul_pow]
    have : (θ : ℝ) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (Z o, X o))))]
  nlinarith [sq_nonneg ((θ : ℝ) * isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (Z o, X o))) - isi_100 (h_arg_5944.Y X))]

theorem paired_residue_coordinates {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (hθ : θ ≤ 1)
    (ζ : ∀ α, ResidueCellEstimate w sc (q α) (a α)) (ζ' : ∀ α, ResidueCellEstimate w sc (q' α) (a α)) (hζ : ∀ α, ResidueMomentBounds (ζ α))
    (hζ' : ∀ α, ResidueMomentBounds (ζ' α)) {V : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : siegel_uniformization_1 V) :
    dist (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y (fun o => combine_residue_families_1 (V o).1 (V o).2)) ≤
      dist (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) ((Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y (fun o => (V o).2)) +
        √(6 * Fintype.card σ / sc.T) := by
  classical
  obtain ⟨h_loc_3096, h_loc_10636⟩ := joint_uniformization_coordinates_2 hV
  obtain ⟨h_mem_2526, -⟩ := joint_uniformization_coordinates_2 (siegel_uniformization_unit_shear hV)
  have h_le_6571 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction V =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [com_125.sum_character_eq_joint_condition w.A h_loc_10636 (fun α => (h_loc_3096 α).1)]
    refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · have h1 : (V ω).1 = (V ω').1 := funext fun α => (Prod.mk.inj (congrFun h α)).1
      have h2 : (V ω).2 = (V ω').2 := funext fun α => (Prod.mk.inj (congrFun h α)).2
      exact Prod.ext h1 h2
    · funext α
      simp only [h]
  have h_loc_24253 : θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction V =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [h_le_6571, com_125.smul_finset_sum_character]
  have hx : ∀ α, bou_100 (fun o => ((V o).1 α, (V o).2 α))
      (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => ((V o).1 α, (V o).2 α))) ∧
      (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => ((V o).1 α, (V o).2 α))).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
    fun α => ⟨(Inv_100.differential_height_data_of_coordinates_2 (w := w) θ).fix _ (h_loc_3096 α), (Inv_100.differential_height_data_of_coordinates_2 (w := w) θ).mean _ (h_loc_3096 α)⟩
  have hB : ∀ α, bou_100 (fun o => ((V o).1 α, (V o).2 α)) ((ζ' α).Y fun o => (V o).2 α) ∧
      ((ζ' α).Y fun o => (V o).2 α).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    intro α
    have hX' : siegel_uniformization_1 fun o => (V o).2 α := (PrimeIndexedMeasures.uniform_marginals_and_independence (h_loc_3096 α)).2.1
    refine ⟨bou_100.mono ((ζ' α).fix _ hX') (fun ω ω' h => ?_), (ζ' α).mean _ hX'⟩
    simp only [Prod.mk.injEq] at h
    simp only [h.2]
  have h_le_1636 := com_125.dist_sum_sq_eq_sum w.A h_loc_10636 _ _ hx hB
  have h_loc_24806 : (Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y (fun o => (V o).2) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => (ζ' α).Y fun o => (V o).2 α := rfl
  have hA : ∀ α, bou_100 (fun o => ((V o).1 α, (V o).2 α)) ((ζ α).Y fun o => combine_residue_families_1 (V o).1 (V o).2 α) ∧
      ((ζ α).Y fun o => combine_residue_families_1 (V o).1 (V o).2 α).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    intro α
    have hD' : siegel_uniformization_1 fun o => combine_residue_families_1 (V o).1 (V o).2 α := (PrimeIndexedMeasures.uniform_marginals_and_independence (h_mem_2526 α)).1
    refine ⟨bou_100.mono ((ζ α).fix _ hD') (fun ω ω' h => ?_), (ζ α).mean _ hD'⟩
    simp only [Prod.mk.injEq] at h
    simp only [combine_residue_families_1, h.1, h.2]
  have dA := com_125.dist_sum_sq_eq_sum w.A h_loc_10636 _ _ hx hA
  have h_loc_6093 : (Inv_100.wei_100 fun α => (ζ α).toInv_100).Y (fun o => combine_residue_families_1 (V o).1 (V o).2) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => (ζ α).Y fun o => combine_residue_families_1 (V o).1 (V o).2 α := rfl
  rw [h_loc_6093, h_loc_24806, h_loc_24253]
  have hsum : (∑ α, dist (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => ((V o).1 α, (V o).2 α)))
      ((ζ α).Y fun o => combine_residue_families_1 (V o).1 (V o).2 α) ^ 2) ≤
      (∑ α, dist (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => ((V o).1 α, (V o).2 α))) ((ζ' α).Y fun o => (V o).2 α) ^ 2) +
        Fintype.card σ * (6 / sc.T) := by
    calc _ ≤ ∑ α, (dist (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => ((V o).1 α, (V o).2 α)))
          ((ζ' α).Y fun o => (V o).2 α) ^ 2 + 6 / sc.T) :=
          Finset.sum_le_sum fun α _ => residue_cell_moment_bound hθ (hζ α) (hζ' α) (h_loc_3096 α) (h_mem_2526 α)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← dA, ← h_le_1636] at hsum
  have adj_101 : 0 < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hs0 : 0 ≤ 6 * (Fintype.card σ : ℝ) / sc.T := by positivity
  have hs := Real.sq_sqrt hs0
  have hsn := Real.sqrt_nonneg (6 * (Fintype.card σ : ℝ) / sc.T)
  have e : (Fintype.card σ : ℝ) * (6 / sc.T) = 6 * (Fintype.card σ : ℝ) / sc.T := by ring
  rw [e] at hsum
  nlinarith [dist_nonneg (x := prime_power_fiber_scaling_finset_sum Finset.univ fun α => θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => ((V o).1 α, (V o).2 α)))
      (y := prime_power_fiber_scaling_finset_sum Finset.univ fun α => (ζ α).Y fun o => combine_residue_families_1 (V o).1 (V o).2 α),
    dist_nonneg (x := prime_power_fiber_scaling_finset_sum Finset.univ fun α => θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => ((V o).1 α, (V o).2 α)))
      (y := prime_power_fiber_scaling_finset_sum Finset.univ fun α => (ζ' α).Y fun o => (V o).2 α)]

theorem residue_bound_of_separated_moduli {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ : θ ≤ 1) (hT : modular_divisibility_data_condition_1 sc) (ζ' : ∀ α, ResidueCellEstimate w sc (q' α) (a α)) (hζ' : ∀ α, ResidueMomentBounds (ζ' α))
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J : ∀ α, w.InvariantPairApproximation sc (Q α) (a α))
    {V : characteristic_locus → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : siegel_uniformization_1 V) :
    dist (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) ((Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y (fun o => (V o).2)) ≤
      √(6 * Fintype.card σ * (sc.T ^ (1 / 1000 : ℝ) + 1)) := by
  classical
  obtain ⟨h_loc_3096, h_loc_10636⟩ := joint_uniformization_coordinates_2 hV
  obtain ⟨h_mem_2526, -⟩ := joint_uniformization_coordinates_2 (siegel_uniformization_unit_shear hV)
  have h_le_6571 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction V =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [com_125.sum_character_eq_joint_condition w.A h_loc_10636 (fun α => (h_loc_3096 α).1)]
    refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · have h1 : (V ω).1 = (V ω').1 := funext fun α => (Prod.mk.inj (congrFun h α)).1
      have h2 : (V ω).2 = (V ω').2 := funext fun α => (Prod.mk.inj (congrFun h α)).2
      exact Prod.ext h1 h2
    · funext α
      simp only [h]
  have h_loc_24253 : θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction V =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [h_le_6571, com_125.smul_finset_sum_character]
  have hx : ∀ α, bou_100 (fun o => ((V o).1 α, (V o).2 α))
      (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => ((V o).1 α, (V o).2 α))) ∧
      (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => ((V o).1 α, (V o).2 α))).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
    fun α => ⟨(Inv_100.differential_height_data_of_coordinates_2 (w := w) θ).fix _ (h_loc_3096 α), (Inv_100.differential_height_data_of_coordinates_2 (w := w) θ).mean _ (h_loc_3096 α)⟩
  have hB : ∀ α, bou_100 (fun o => ((V o).1 α, (V o).2 α)) ((ζ' α).Y fun o => (V o).2 α) ∧
      ((ζ' α).Y fun o => (V o).2 α).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    intro α
    have hX' : siegel_uniformization_1 fun o => (V o).2 α := (PrimeIndexedMeasures.uniform_marginals_and_independence (h_loc_3096 α)).2.1
    refine ⟨bou_100.mono ((ζ' α).fix _ hX') (fun ω ω' h => ?_), (ζ' α).mean _ hX'⟩
    simp only [Prod.mk.injEq] at h
    simp only [h.2]
  have h_le_1636 := com_125.dist_sum_sq_eq_sum w.A h_loc_10636 _ _ hx hB
  have h_loc_24806 : (Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y (fun o => (V o).2) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => (ζ' α).Y fun o => (V o).2 α := rfl
  rw [h_loc_24806, h_loc_24253, ← Real.sqrt_sq dist_nonneg, h_le_1636]
  apply Real.sqrt_le_sqrt
  calc _ ≤ ∑ _α : σ, 6 * (sc.T ^ (1 / 1000 : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => residue_moment_of_modulus_gap hθ hT (hζ' α) (hq α) (hQ α) (h_loc_21966 α) (J α) (h_loc_3096 α)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end ExtendedRiemannHypothesis_1.FiniteMetricWeights
