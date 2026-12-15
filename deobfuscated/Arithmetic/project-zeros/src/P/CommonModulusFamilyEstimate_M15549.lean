module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.ExistsCommonModulusApproximation_M29802
public import P.BoundedFamilyComparison_M48861
public import P.SiegelUniformizationUnitShear_M48174
public import P.EntropyLeOfObservable_M67268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ModularMeasure_9

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem common_modulus_family_estimate_1 (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, valuation_range * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
    ∀ (B' : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q) (X : characteristic_locus → EquivariantDomainMap 𝓔 N), siegel_uniformization_1 (exi_114 B' X) →
      |matrix_family_bilinear_form ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => scale_valuation_representation 1 (B' o) (X o)))
        (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')| ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
  obtain ⟨C₀, c₀, hF⟩ := ExtendedRiemannHypothesis_1.Filter.PrimeMeasureBounds_4.exists_common_modulus_approximation_4 hH 1
  refine ⟨C₀, max c₀ 4, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range h_loc_7091 h_loc_15062 Q _ hQ h_loc_21966 J B' X hBX
  have height_linear_forms_le := hF C₀ (max c₀ 4) le_rfl (le_max_left _ _) w sc g hE ε Θ r κ m N ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range
    h_loc_7091 h_loc_15062 Q hQ h_loc_21966 J B' X hBX
  clear hF
  obtain ⟨h_loc_434, -, h_le_8048⟩ := hE.exists_small_power_specialization
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_loc_434
  have h_loc_7521 : (400 : ℝ) ≤ sc.T := le_trans ((by norm_num : (400 : ℝ) ≤ 10 ^ 3).trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_loc_434
  clear h_loc_434
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le zero_lt_one pol_110
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.hundred_le_theta
  have h_le_4227 : Θ ^ 4 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ h_le_5806 (le_max_right c₀ 4)) hS.theta_pow_le_scale
  have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ 2 * Θ ^ 2 := by
    have hm : ((m : ℝ) + 1) ≤ 2 * Θ := by
      have : (m : ℝ) ≤ r := by exact_mod_cast hS.index_le_radius
      linarith [hS.r_le]
    have h_loc_8506 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    nlinarith [hS.kappa_le_theta]
  have submodule_criterion : sc.T⁻¹ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_7700 : matrix_family_bilinear_form ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => scale_valuation_representation 1 (B' o) (X o)))
      (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    refine height_linear_forms_le.trans (le_trans (le_of_eq ?_) submodule_criterion)
    simp
  have hAdd : siegel_uniformization_1 (fun o => scale_valuation_representation 1 (B' o) (X o)) := hBX.comp padic_coefficient_condition_of_finite
  have h_loc_2770 : ∀ α : NormalizedWeightCoordinates κ m, siegel_uniformization_1 (fun o => scale_valuation_representation 1 (B' o) (X o) α) := by
    intro α
    have hs : Function.Surjective (Pi.evalAddMonoidHom (fun α : NormalizedWeightCoordinates κ m => ZMod (Q α.2)) α) :=
      Function.surjective_eval α
    exact hAdd.comp (prime_condition_of_surjective _ hs)
  have hB : siegel_uniformization_1 B' := hBX.comp (com_125.PrimeMeasure_2.padic_condition_fst_equiv (Equiv.refl _))
  have h_le_2196 : H B' ≤ sc.T := by
    rw [hB.H, Fintype.card_pi]
    simp only [ZMod.card, Nat.cast_prod]
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α.2)))]
    have h1 : ∀ α : NormalizedWeightCoordinates κ m, Real.log (Q α.2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) / 2 := fun α =>
      (h_loc_21966 α.2).trans (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)) (by norm_num))
    calc ∑ α, Real.log (Q α.2 : ℝ) ≤ ∑ _α : NormalizedWeightCoordinates κ m, sc.T ^ (1 / 2 : ℝ) / 2 := Finset.sum_le_sum fun α _ => h1 α
      _ = (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * (sc.T ^ (1 / 2 : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 * Θ ^ 2) * (sc.T ^ (1 / 2 : ℝ) / 2) := by
        gcongr
      _ ≤ sc.T := by
        have hs : sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) = sc.T := by
          rw [← Real.rpow_add adj_101]; norm_num
        have h_loc_22141 : Θ ^ 2 ≤ sc.T ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          apply Real.le_sqrt_of_sq_le
          nlinarith
        have hp : 0 ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_nonneg adj_101.le _
        nlinarith
  have hei_109 := w.localized_filtration_lower_bound J (fun α o => scale_valuation_representation 1 (B' o) (X o) α) h_loc_2770 B' hB.1 h_le_2196
  have h_loc_18716 : 100 * (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * sc.e * sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    refine le_trans ?_ submodule_criterion
    have he0 : 0 ≤ sc.e := sc.ramification_index_pos.le
    have h_loc_17865 : sc.e * sc.T ^ 20 ≤ 1 := by
      have h_le_6587 : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
        rw [Real.rpow_neg adj_101.le]; norm_cast
      have hp : 0 < sc.T ^ 20 := by positivity
      have := mul_le_mul_of_nonneg_right (h_le_8048.trans_eq h_le_6587) hp.le
      rwa [inv_mul_cancel₀ hp.ne'] at this
    have h_loc_19907 : 200 * sc.T ^ 3 ≤ sc.T ^ 20 := by
      have h1 : sc.T ^ 3 * 200 ≤ sc.T ^ 3 * sc.T := by
        have : (0 : ℝ) ≤ sc.T ^ 3 := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) this
      have h2 : sc.T ^ 4 ≤ sc.T ^ 20 := pow_le_pow_right₀ pol_110 (by norm_num)
      nlinarith [h1, h2]
    have h_le_1350 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_5806 (by norm_num)) h_le_4227
    have hc : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ 2 * sc.T := hcard.trans (by linarith)
    have key : 100 * (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * sc.e * sc.T * sc.T ≤ 1 := by
      have hc0 : (0 : ℝ) ≤ Fintype.card (NormalizedWeightCoordinates κ m) := Nat.cast_nonneg _
      calc 100 * (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * sc.e * sc.T * sc.T
          ≤ 100 * (2 * sc.T) * sc.e * sc.T * sc.T := by gcongr
        _ = sc.e * (200 * sc.T ^ 3) := by ring
        _ ≤ sc.e * sc.T ^ 20 := mul_le_mul_of_nonneg_left h_loc_19907 he0
        _ ≤ 1 := h_loc_17865
    calc 100 * (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * sc.e * sc.T
        = (100 * (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * sc.e * sc.T * sc.T) * sc.T⁻¹ := by
          field_simp
      _ ≤ 1 * sc.T⁻¹ := mul_le_mul_of_nonneg_right key (inv_nonneg.2 adj_101.le)
      _ = sc.T⁻¹ := one_mul _
  rw [abs_le]
  refine ⟨?_, h_loc_7700⟩
  have : -(prime_power_residue_family_condition.neg_mul_error_bound sc 5) ≤ -(100 * (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * sc.e * sc.T) := neg_le_neg h_loc_18716
  exact this.trans hei_109

end ExtendedRiemannHypothesis_1.Filter.ModularMeasure_9
