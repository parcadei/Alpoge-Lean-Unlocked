module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.BoundedAndZeroSmul_M66979
public import P.RealParameterBound_M10060
public import P.HeightLeRadiusAddError_M43701
public import P.HeightSmul_M73955
public import P.AbsoluteValueExtensionEstimate_M51900
public import P.ExistsChartForParameterFiber_M97304
public import P.AnalyticMatrixBoundsMono_M00916

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

theorem finite_weight_family_estimate (hH : galois_field_measure_condition) : ∃ (h_arg_3977 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (admissible_parameter_pair : ℕ) (D R o ε U δ : ℝ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → UltrascaleParameterBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → residue_family_bound η m g → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ admissible_parameter_pair →
    (admissible_parameter_pair : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : UniformModulusBoxApproximation w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      cartier_image_condition (residue_box_family r S.st.y q' (Real.toNNReal (2 / 5 * h)) admissible_parameter_pair) (admissible_parameter_pair / (2 / 5 * h) + 2)
              ((10 * r : ℝ)⁻¹ * (10 * (r + 1).choose 2 * D + C * (2 / 5 * h) * r ^ 3 * (specialized_height_data S.st.y + 1) ^ 2) +
                sc.T ^ c)
              (C * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) ∧
        wit_102 (residue_box_family r S.st.y q' (Real.toNNReal (2 / 5 * h)) admissible_parameter_pair) (admissible_parameter_pair / (2 / 5 * h) + 2) (C * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) ∧
        specialized_height_data (residue_box_family r S.st.y q' (Real.toNNReal (2 / 5 * h)) admissible_parameter_pair) ≤ C * Real.sqrt r * (specialized_height_data S.st.y + 1) ∧
        dist_le_of_observable_family_close (residue_box_family r S.st.y q' (Real.toNNReal (2 / 5 * h)) admissible_parameter_pair) (sc.T ^ (1 / 1000 : ℝ)) 100 (C / sc.T) := by
  obtain ⟨C₀, hC₀, hme_108⟩ := ConeIndexMatrix.exists_separated_scale_constant
  refine ⟨0, 1000 * C₀, by linarith, fun ce _ => ⟨10000 * (⌈1000 * C₀⌉₊ + 1), ?_⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ admissible_parameter_pair D R o ε U δ h_loc_24702 h_loc_22189 hr1 hrm hmn hlo_138 hq hlq h_le_5079 h_loc_10765
    hD0 hD1 hR1 eva_108 h_le_1001 h_le_1058 hδ hU S
  have h_ne_zero_819 : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast Fintype.card_pos
  have hrM : (r : ℝ) + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; nlinarith
  have h_loc_17165 : sc.T ^ 10 ≤ (q : ℝ) := by
    refine le_trans ?_ hq
    have h1 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
    have h2 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h4 : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    calc sc.T ^ 10 = 1 * 1 * 1 * sc.T ^ 10 := by ring
      _ ≤ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by gcongr
  have coefficient_norm_4 : 1 ≤ Real.log q := by
    have pol_110 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith [sc.hundred_le_thirtieth_power]) (by norm_num)
    have hq3 : Real.exp 1 ≤ (q : ℝ) := by linarith [Real.exp_one_lt_d9, sc.hundred_le_thirtieth_power]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log q := Real.log_le_log (Real.exp_pos 1) hq3
  have h_loc_5653 : 0 ≤ specialized_height_data S.st.y := by
    unfold specialized_height_data; split_ifs
    exacts [dist_nonneg, le_rfl]
  have h_loc_14326 := NonnegativeAverage.height_le_radius_add_error (by linarith) h_le_1001 S.st.rat
  have hch : (((r + 1).choose 2 : ℕ) : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by
    have h1 : (((r + 1).choose 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) :=
      Nat.choose_le_pow_div 2 (r + 1)
    have h2 : ((r + 1 : ℕ) : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 :=
      div_le_self (by positivity) (by norm_num [Nat.factorial])
    push_cast at h1 h2
    linarith
  have N := LogExpBounds_1.absolute_value_extension_estimate C₀ sc.T h Θ sc.ω.Λ r (Fintype.card (σ₀ × Fin (r + 1))) (Real.log q) R D o admissible_parameter_pair
    (specialized_height_data S.st.y) (((r + 1).choose 2 : ℕ) : ℝ) hC₀ sc.hundred_le_thirtieth_power h_loc_22189.ge h_loc_22189.pow_le h_loc_24702.scale_pow_le_2 h_loc_24702.bound_trans_eq h_loc_22189.hT
    (by exact_mod_cast hr1) hrM h_loc_22189.names coefficient_norm_4 hlq h_le_5079 h_loc_10765 hD0 hD1 hR1 h_le_1001 h_le_1058 h_loc_5653 h_loc_14326 (by positivity) hch
  dsimp only at N
  obtain ⟨⟨log_height_linear_family, h_loc_2220, h_le_889, hTS, h_loc_20097, hδ1, hδ2, hwit⟩, ⟨h_loc_11357, h_mem_1693⟩, ⟨h_loc_16323, hσ1, h_loc_23734, h_mem_644, heR, h_le_3369⟩,
      ⟨h_loc_19816, h_loc_6621, h_le_5998, h_loc_8380, hc1, nor_101, hc3⟩, ⟨hs1, det_eq_weight_two_minor, h_le_7763⟩, ⟨hfR, h_loc_4093, hfo⟩, ⟨pairing_neg_left, h_loc_8925, h_mem_286, h_loc_1208⟩⟩ := N
  have h_loc_2028 : SeparatedScaleBounds ((h * sc.T) ^ 3) sc.T sc.T⁻¹ := ⟨h_loc_2220, h_le_889, hTS, h_loc_20097, hδ1, hδ2, ⟨sc.ω, hwit⟩⟩
  have hrows := WeightedBoxFilter.quadratic_scale_product_bound h_loc_2028 hr1 (y := S.st.y) (by linarith) hD0 h_le_1001 h_loc_11357 h_mem_1693 S.st.rat
  set ϖ : ℝ≥0 := Real.toNNReal (2 / 5 * h) with h_arg_382
  have hϖ : (ϖ : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by linarith)
  have h_le_7456 : Real.log (∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) ≤
      (Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; exact h_mem_644
  have h_loc_576 : ∀ v : Option ℤ, cartier_image_condition (ExtendedRiemannHypothesis_1.complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : σ₀ × Fin (r + 1) => q') v 0 (replicate_siegel_family r S.st.y))
      (((r : ℝ) + 1) ^ 2 * (R + sc.T⁻¹) + 20 * ((r : ℝ) + 1) *
          (Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) *
          (1 + Real.log ((Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) / sc.T⁻¹)) + r + 2)
      ((((r + 1).choose 2 : ℕ) : ℝ) * D + ((r : ℝ) + 1) ^ 2 * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3) +
        ((r : ℝ) + 2) * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3))
      (((r : ℝ) + 1) ^ 2 * (o + sc.T⁻¹) + (2 * (r : ℝ) + r + 3) * sc.T⁻¹) := by
    intro v
    have := ExtendedRiemannHypothesis_1.complex_period_condition.finite_weight_family_estimate (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q') h_loc_2028 v 0 (by rw [NNReal.coe_zero, add_zero]; exact h_loc_16323) hσ1 h_loc_23734 h_le_7456
      (by rw [NNReal.coe_zero, add_zero]; exact heR) h_le_3369 hrows
    simpa only [NNReal.coe_zero, add_zero] using this
  have hsum : ∀ E : ℝ, ∑ i, ((ExtendedRiemannHypothesis_1.Filter.bounded_weighted_family_estimate (ExtendedRiemannHypothesis_1.Filter.marked_fiber_triple i) : ℝ≥0) : ℝ) * E = 10 * E := by
    intro E
    simp [Fin.sum_univ_three, ExtendedRiemannHypothesis_1.Filter.marked_fiber_triple, ExtendedRiemannHypothesis_1.Filter.bounded_weighted_family_estimate] <;> ring
  obtain ⟨h_arg_873, h_le_3791⟩ := hme_108 w h_loc_2028 ϖ (by rw [← NNReal.coe_le_coe, NNReal.coe_one, hϖ]; exact h_loc_19816) admissible_parameter_pair
    (fun v => ExtendedRiemannHypothesis_1.complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : σ₀ × Fin (r + 1) => q') v 0 (replicate_siegel_family r S.st.y))
    (fun _ => (((r + 1).choose 2 : ℕ) : ℝ) * D + ((r : ℝ) + 1) ^ 2 * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3) +
        ((r : ℝ) + 2) * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3))
    (ν := Real.sqrt ((r : ℝ) ^ 3) * specialized_height_data S.st.y) h_loc_6621 h_le_5998 (by positivity) (fun _ => h_loc_8380)
    (fun i => h_loc_576 _)
    (fun i => (ExtendedRiemannHypothesis_1.complex_period_condition.height_coordinate_factor_le (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q') _ _ _).trans (WeightedBoxFilter.siegel_family_height_bound r _))
    (by rw [hϖ]; exact hc1) (by rw [hϖ]; exact nor_101) (by rw [hsum, hϖ]; exact hc3)
  rw [hsum, hϖ] at h_arg_873
  have hcs : (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (10 * (r : ℝ))⁻¹ := by push_cast; ring
  have eval2_smul_of_is_homogeneous := cartier_image_smul h_loc_2028 (10 * r : ℝ≥0)⁻¹ (by rw [hcs]; exact hs1) det_eq_weight_two_minor h_le_7763 h_arg_873
  rw [hcs] at eval2_smul_of_is_homogeneous
  have hfin := cartier_image_condition_mono eval2_smul_of_is_homogeneous hfR h_loc_4093 hfo
  refine ⟨hfin, fun X hX => ?_, ?_, ?_⟩
  · obtain ⟨u, hu, hd⟩ := hfin X hX
    exact ⟨u, hu.range, hd⟩
  · show specialized_height_data (Inv_100.smul (10 * r : ℝ≥0)⁻¹ (ExtendedRiemannHypothesis_1.Filter.siegel_family_average ϖ admissible_parameter_pair _)) ≤ _
    rw [FinitePrimeWeights.height_smul, hcs]
    refine le_trans ?_ pairing_neg_left
    gcongr
  · have hS' : Real.log (∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; exact h_loc_8925
    have hw : ∀ i : Fin 3, dist_le_of_observable_family_close (Inv_100.smul (ExtendedRiemannHypothesis_1.Filter.bounded_weighted_family_estimate (ExtendedRiemannHypothesis_1.Filter.marked_fiber_triple i))
        (ExtendedRiemannHypothesis_1.complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : σ₀ × Fin (r + 1) => q') (ExtendedRiemannHypothesis_1.Filter.marked_fiber_triple i) 0 (replicate_siegel_family r S.st.y)))
        (sc.T ^ (1 / 1000 : ℝ)) (8 * r) 0 := by
      intro i
      refine analytic_matrix_bounds_mono (analytic_matrix_bounds_smul_1 _ (ExtendedRiemannHypothesis_1.complex_period_condition.analytic_bounds_coordinate_factor (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q') (ExtendedRiemannHypothesis_1.Filter.marked_fiber_triple i) 0 _ hS')) ?_ (by simp)
      have h_loc_8932 : ((ExtendedRiemannHypothesis_1.Filter.bounded_weighted_family_estimate (ExtendedRiemannHypothesis_1.Filter.marked_fiber_triple i) : ℝ≥0) : ℝ) ≤ 4 := by
        fin_cases i <;> simp [ExtendedRiemannHypothesis_1.Filter.marked_fiber_triple, ExtendedRiemannHypothesis_1.Filter.bounded_weighted_family_estimate] <;> norm_num
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have h_loc_9582 := mul_le_mul_of_nonneg_right h_loc_8932 (by positivity : (0 : ℝ) ≤ 2 * r)
      rw [NNReal.coe_zero, add_zero]
      linarith
    have exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
    have h_ne_zero_1094 : 0 < ϖ := by rw [← NNReal.coe_pos, hϖ]; linarith
    have hm := analytic_matrix_bounds_smul_1 (10 * r : ℝ≥0)⁻¹
      (analytic_matrix_bounds_smul_1 3 (analytic_bounds_family ExtendedRiemannHypothesis_1.Filter.zero_one_two_injective exists_ad_nilpotent_eigenvector_of_row_pairings (by norm_num) h_ne_zero_1094 admissible_parameter_pair hw))
    refine analytic_matrix_bounds_mono hm ?_ ?_
    · rw [hcs]; push_cast; linarith [h_mem_286]
    · rw [hcs, hϖ]; push_cast; linarith [h_loc_1208]

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition
