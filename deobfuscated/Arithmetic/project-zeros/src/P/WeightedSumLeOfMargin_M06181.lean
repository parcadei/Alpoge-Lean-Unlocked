module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ResidueMeasureOfGalois_M86618
public import P.ExistsChartForParameterFiber_M97304
import P.BoundedAndZeroSmul_M66979
import P.AbsoluteValueExtensionEstimate_M51900
import P.HeightLeRadiusAddError_M43701
import P.UpInjective_M45275
import P.SeparatedScaleBounds_M23067

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeLogBounds_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.SignedPairingIdentities ExtendedRiemannHypothesis_1.PrimeMeasureTheory

open Classical

namespace FiniteConeIndex

theorem weighted_sum_le_of_margin {bounded_weighted_family_estimate integral_weight_condition option_elim_comp_1 ϖ admissible_parameter_pair t : ℝ} (h_loc_8932 : bounded_weighted_family_estimate ≤ 4) (h_loc_23339 : 0 ≤ integral_weight_condition) (h_loc_10754 : 0 ≤ option_elim_comp_1) (hϖ : 1 ≤ ϖ) (ht : t ≤ 1)
    (hc : ϖ * (4 * integral_weight_condition + 4 * option_elim_comp_1 + 2) + 4 ≤ admissible_parameter_pair) : bounded_weighted_family_estimate * integral_weight_condition + t ≤ admissible_parameter_pair / ϖ := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : bounded_weighted_family_estimate * integral_weight_condition ≤ 4 * integral_weight_condition := mul_le_mul_of_nonneg_right h_loc_8932 h_loc_23339
  have h2 : bounded_weighted_family_estimate * integral_weight_condition + t ≤ 4 * integral_weight_condition + 4 * option_elim_comp_1 + 2 := by linarith
  have h3 : (bounded_weighted_family_estimate * integral_weight_condition + t) * ϖ ≤ (4 * integral_weight_condition + 4 * option_elim_comp_1 + 2) * ϖ := mul_le_mul_of_nonneg_right h2 (by linarith)
  nlinarith

theorem valuation_derivation_change_le {bounded_weighted_family_estimate o r T : ℝ} (h_loc_8932 : bounded_weighted_family_estimate ≤ 4) (ho : 0 ≤ o) (hr : 1 ≤ r) (hT : 1 ≤ T)
    (h_mem_771 : 17 * (r + 1) ^ 2 ≤ T ^ (1 / 10 : ℝ)) :
    bounded_weighted_family_estimate * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) + T⁻¹ ≤ 1000 * r ^ 2 * o + T ^ (-(9 / 10 : ℝ)) := by
  have adj_101 : 0 < T := by linarith
  have ha : 0 < T⁻¹ := inv_pos.2 adj_101
  have e : T ^ (-(9 / 10 : ℝ)) = T ^ (1 / 10 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add adj_101]
    norm_num
  have hX : 0 ≤ (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹ := by positivity
  have h1 : bounded_weighted_family_estimate * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) ≤
      4 * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) := mul_le_mul_of_nonneg_right h_loc_8932 hX
  have h2 : 4 * (r + 1) ^ 2 * o ≤ 1000 * r ^ 2 * o :=
    mul_le_mul_of_nonneg_right (by nlinarith) ho
  have h3 : (4 * (r + 1) ^ 2 + 4 * (2 * r + r + 3) + 1) * T⁻¹ ≤ 17 * (r + 1) ^ 2 * T⁻¹ :=
    mul_le_mul_of_nonneg_right (by nlinarith) ha.le
  have h4 : 17 * (r + 1) ^ 2 * T⁻¹ ≤ T ^ (1 / 10 : ℝ) * T⁻¹ := mul_le_mul_of_nonneg_right h_mem_771 ha.le
  rw [e]
  nlinarith [h1, h2, h3, h4]

end FiniteConeIndex

theorem finite_residue_family_estimate : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∀ ce : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (admissible_parameter_pair : ℕ) (D R o ε U δ : ℝ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → UltrascaleParameterBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → residue_family_bound η m g → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ admissible_parameter_pair →
    (admissible_parameter_pair : ℝ) ≤ 2 / 5 * h * Θ ^ C → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o →
    o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : UniformModulusBoxApproximation w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ, ∀ v : marked_geometric_fiber,
      wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : σ₀ × Fin (r + 1) => q') v 0 (replicate_siegel_family r S.st.y)))
        (admissible_parameter_pair / (2 / 5 * h)) (C₀ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
  refine ⟨1000, by norm_num, fun C hC ce => ⟨10000 * (⌈1000 * (C / 1000)⌉₊ + 1), fun c hc => ?_⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ admissible_parameter_pair D R o ε U δ h_loc_24702 h_loc_22189 hr1 hrm hmn hlo_138 hq hlq h_le_5079 h_loc_10765
    hD0 hD1 hR1 eva_108 h_le_1001 h_le_1058 hδ hU S v
  have h_loc_3918 : 1 ≤ C / 1000 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have h_loc_16539 : 1000 * (C / 1000) = C := by ring
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith [h_loc_22189.ge]
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have theta_pow_le_scale_1 : Θ ^ (10000 * (⌈1000 * (C / 1000)⌉₊ + 1)) ≤ sc.T :=
    (pow_le_pow_right₀ h_le_5806 hc).trans h_loc_22189.pow_le
  have h_loc_2794 : sc.T ^ (10000 * (⌈1000 * (C / 1000)⌉₊ + 1)) ≤ h :=
    (pow_le_pow_right₀ pol_110 hc).trans h_loc_24702.scale_pow_le_2
  have h_le_3732 : 1 ≤ h := le_trans (one_le_pow₀ pol_110) h_loc_24702.scale_pow_le_2
  have h_loc_7722 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  have hΛ : (h * sc.T) ^ (10000 * (⌈1000 * (C / 1000)⌉₊ + 1)) ≤ sc.ω.Λ :=
    (pow_le_pow_right₀ h_loc_7722 hc).trans h_loc_24702.bound_trans_eq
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
    have h_le_8034 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith [sc.hundred_le_thirtieth_power]) (by norm_num)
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
  have N := LogExpBounds_1.absolute_value_extension_estimate (C / 1000) sc.T h Θ sc.ω.Λ r (Fintype.card (σ₀ × Fin (r + 1))) (Real.log q) R D o admissible_parameter_pair
    (specialized_height_data S.st.y) (((r + 1).choose 2 : ℕ) : ℝ) h_loc_3918 sc.hundred_le_thirtieth_power h_loc_22189.ge theta_pow_le_scale_1 h_loc_2794 hΛ h_loc_22189.hT
    (by exact_mod_cast hr1) hrM h_loc_22189.names coefficient_norm_4 hlq (by rw [h_loc_16539]; exact h_le_5079) (by rw [h_loc_16539]; exact h_loc_10765)
    hD0 hD1 hR1 h_le_1001 h_le_1058 h_loc_5653 h_loc_14326 (by positivity) hch
  dsimp only at N
  obtain ⟨⟨log_height_linear_family, h_loc_2220, h_le_889, hTS, h_loc_20097, hδ1, hδ2, hwit⟩, ⟨h_loc_11357, h_mem_1693⟩, ⟨h_loc_16323, hσ1, h_loc_23734, h_mem_644, heR, h_le_3369⟩,
      ⟨h_loc_19816, h_loc_6621, h_le_5998, h_loc_8380, hc1, -, -⟩, -, -, ⟨-, h_loc_8925, -, -⟩⟩ := N
  have h_loc_2028 : SeparatedScaleBounds ((h * sc.T) ^ 3) sc.T sc.T⁻¹ := ⟨h_loc_2220, h_le_889, hTS, h_loc_20097, hδ1, hδ2, ⟨sc.ω, hwit⟩⟩
  have hrows := WeightedBoxFilter.quadratic_scale_product_bound h_loc_2028 hr1 (y := S.st.y) (by linarith) hD0 h_le_1001 h_loc_11357 h_mem_1693 S.st.rat
  have h_le_7456 : Real.log (∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) ≤
      (Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; exact h_mem_644
  have h_loc_576 := ExtendedRiemannHypothesis_1.complex_period_condition.finite_weight_family_estimate (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q')
    h_loc_2028 v 0 (by rw [NNReal.coe_zero, add_zero]; exact h_loc_16323) hσ1 h_loc_23734 h_le_7456
    (by rw [NNReal.coe_zero, add_zero]; exact heR) h_le_3369 hrows
  simp only [NNReal.coe_zero, add_zero] at h_loc_576
  have h_loc_8932 : ((ExtendedRiemannHypothesis_1.Filter.bounded_weighted_family_estimate v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v <;> simp [ExtendedRiemannHypothesis_1.Filter.bounded_weighted_family_estimate] <;> norm_num
  have eval2_smul_of_is_homogeneous := cartier_image_smul h_loc_2028 (ExtendedRiemannHypothesis_1.Filter.bounded_weighted_family_estimate v) (by linarith) heR h_le_3369 h_loc_576
  have h_loc_5650 : (17 : ℝ) ^ (1000 : ℕ) ≤ sc.T := by
    have h_le_4651 : 1000 ≤ c := by
      have : 10000 ≤ 10000 * (⌈1000 * (C / 1000)⌉₊ + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    calc (17 : ℝ) ^ (1000 : ℕ) ≤ 100 ^ (1000 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ Θ ^ (1000 : ℕ) := pow_le_pow_left₀ (by norm_num) h_loc_22189.ge _
      _ ≤ Θ ^ c := pow_le_pow_right₀ h_le_5806 h_le_4651
      _ ≤ sc.T := h_loc_22189.pow_le
  have h_loc_7572 : (17 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    calc (17 : ℝ) = ((17 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h_loc_5650 (by norm_num)
  have first_period_eq : (0 : ℝ) ≤ Fintype.card (σ₀ × Fin (r + 1)) := Nat.cast_nonneg _
  have hr' : (r : ℝ) + 1 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    hrM.trans ((le_mul_of_one_le_right first_period_eq coefficient_norm_4).trans h_loc_8925)
  have hp : sc.T ^ (1 / 1000 : ℝ) * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T ^ (1 / 10 : ℝ) := by
    have adj_101 : 0 < sc.T := lt_of_lt_of_le one_pos pol_110
    rw [← Real.rpow_add adj_101, ← Real.rpow_add adj_101]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_mem_771 : 17 * ((r : ℝ) + 1) ^ 2 ≤ sc.T ^ (1 / 10 : ℝ) := by
    have hr0 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
    calc 17 * ((r : ℝ) + 1) ^ 2 = 17 * (((r : ℝ) + 1) * ((r : ℝ) + 1)) := by ring
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ)) := by gcongr
      _ ≤ _ := hp
  refine witt_bound_of_cartier_image (cartier_image_condition_mono eval2_smul_of_is_homogeneous ?_ le_rfl ?_)
  · exact FiniteConeIndex.weighted_sum_le_of_margin h_loc_8932 h_loc_6621 h_le_5998 h_loc_19816 hδ2 hc1
  · exact FiniteConeIndex.valuation_derivation_change_le h_loc_8932 h_le_1001 (by exact_mod_cast hr1) pol_110 h_mem_771

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeLogBounds_1
