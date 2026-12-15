module
public import P.FiniteMeasureScaleBounds_M03453
public import P.WeightScaleCardLowerBound_M02800
public import P.LeRealPowerOfPowLe_M53465
public import P.FrameMassUnionLeSum_M72227
public import P.ExistsUniformWeightPowerBound_M38826

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

namespace ResidueMeasure_14

theorem height_smul {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] (c : ℝ≥0) (y : Inv_100 w Γ) :
    specialized_height_data (Inv_100.smul c y) = c * specialized_height_data y := by
  unfold specialized_height_data
  split_ifs with h
  · exact gauss_valuation_smul _ _
  · simp

theorem specialized_height_nonneg_1 {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] (y : Inv_100 w Γ) : 0 ≤ specialized_height_data y := by
  unfold specialized_height_data
  split_ifs
  · exact matrix_norm_nonneg _
  · exact le_refl _

theorem weighted_product_norm_sq_le_sum {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ}
    [NeZero q] {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ x, w.InvariantPairApproximation sc q (a x)) :
    specialized_height_data (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100) ^ 2 ≤
      ∑ x, profile_comparison sc.n (a x) (a x) + (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) := by
  have he := sc.ramification_index_pos
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hlo_118 : 0 ≤ ∑ x, profile_comparison sc.n (a x) (a x) + (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) :=
    add_nonneg (Finset.sum_nonneg fun x _ => profile_comparison_nonneg _ _ _)
      (mul_nonneg (Nat.cast_nonneg _) (by positivity))
  unfold specialized_height_data
  split_ifs with h
  · obtain ⟨hU, hI⟩ := (joint_iff_marginals_and_independence (E := fun x o => h.choose o x)).mp h.choose_spec
    have hx : ∀ x, ((J x).toEquivariantApproximation.toInv_100.Y fun o => h.choose o x).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
        bou_100 (fun o => h.choose o x) ((J x).toEquivariantApproximation.toInv_100.Y fun o => h.choose o x) :=
      fun x => ⟨(J x).toEquivariantApproximation.toInv_100.mean _ (hU x), (J x).toEquivariantApproximation.toInv_100.fix _ (hU x)⟩
    obtain ⟨-, hn, -⟩ := filtration_estimate_of_indep hI hx hx
    have hper : ∀ x, isi_100 ((J x).toEquivariantApproximation.toInv_100.Y fun o => h.choose o x) ^ 2 ≤
        profile_comparison sc.n (a x) (a x) + 100 * sc.e * sc.T := fun x => by
      have h2 := (abs_le.mp (FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le w (J x) (hU x))).2
      change isi_100 ((J x).Y fun o => h.choose o x) ^ 2 ≤ _
      linarith
    show isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun x => (J x).toEquivariantApproximation.toInv_100.Y fun o => h.choose o x) ^ 2 ≤ _
    rw [hn]
    calc ∑ x, isi_100 ((J x).toEquivariantApproximation.toInv_100.Y fun o => h.choose o x) ^ 2
        ≤ ∑ x, (profile_comparison sc.n (a x) (a x) + 100 * sc.e * sc.T) := Finset.sum_le_sum fun x _ => hper x
      _ = ∑ x, profile_comparison sc.n (a x) (a x) + (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · simpa using hlo_118

theorem invariant_pair_fiber_estimate {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q Q : ℕ} [NeZero q] [NeZero Q] {a : AdmissibleScale Φ β r → ℕ → ℝ → ℝ≥0} (J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc q (a x))
    (v : marked_geometric_fiber) (X : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q) (hX : siegel_uniformization_1 X) :
    isi_100 ((change_box_modulus v Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y X) ^ 2 ≤
      ∑ x, profile_comparison sc.n (a x) (a x) + (Fintype.card (AdmissibleScale Φ β r) : ℝ) * (100 * sc.e * sc.T) := by
  rw [← siegel_value_eq_of_uniformization _ X hX]
  set P := Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100 with hP
  have hle : specialized_height_data (change_box_modulus (β := β) v Q P) ≤ specialized_height_data P := by
    unfold change_box_modulus
    rw [height_smul]
    have h1 := complex_period_condition.height_coordinate_factor_le (q' := fun _ : AdmissibleScale Φ β r => Q) v (2 * r : ℝ≥0)
      (Inv_100.smul (scale_threshold β r : ℝ≥0) P)
    rw [height_smul] at h1
    by_cases hρ : (scale_threshold β r : ℝ≥0) = 0
    · rw [hρ, inv_zero, NNReal.coe_zero, zero_mul]
      exact specialized_height_nonneg_1 _
    · calc ((scale_threshold β r : ℝ≥0)⁻¹ : ℝ≥0) * specialized_height_data _ ≤ ((scale_threshold β r : ℝ≥0)⁻¹ : ℝ≥0) * ((scale_threshold β r : ℝ≥0) * specialized_height_data P) :=
            mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
        _ = specialized_height_data P := by
            rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]
  calc specialized_height_data (change_box_modulus v Q P) ^ 2 ≤ specialized_height_data P ^ 2 := pow_le_pow_left₀ (specialized_height_nonneg_1 _) hle 2
    _ ≤ _ := weighted_product_norm_sq_le_sum J

theorem scale_error_le_negative_power_sq {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) : 100 * sc.e * sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have he0 := sc.ramification_index_pos
  have he : sc.e ≤ sc.T ^ (-20 : ℝ) := aev_102.2.2
  have hsq : sc.T ^ (2 : ℝ) = sc.T * sc.T := by rw [Real.rpow_two, sq]
  have h1 : 100 * sc.e * sc.T ≤ sc.T ^ (-20 : ℝ) * sc.T ^ (2 : ℝ) := by
    rw [hsq]
    have ha : sc.e * sc.T * 100 ≤ sc.e * sc.T * sc.T := mul_le_mul_of_nonneg_left hT (by positivity)
    have hb : sc.e * (sc.T * sc.T) ≤ sc.T ^ (-20 : ℝ) * (sc.T * sc.T) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    nlinarith [ha, hb]
  have h2 : sc.T ^ (-20 : ℝ) * sc.T ^ (2 : ℝ) = sc.T ^ (-18 : ℝ) := by
    rw [← Real.rpow_add adj_101]; norm_num
  have h3 : prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 = sc.T ^ (-((1 / 3 : ℝ) ^ 6) * 2) := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  rw [h3]
  calc 100 * sc.e * sc.T ≤ sc.T ^ (-18 : ℝ) := h1.trans h2.le
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)

theorem sqrt_mul_negative_power_le {sc : RationalUltrascale} {M : ℝ} (hT : 1 ≤ sc.T) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) :
    prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt M ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
  have adj_101 : 0 < sc.T := by linarith
  have hs : Real.sqrt M ≤ sc.T ^ (1 / 2000 : ℝ) := by
    calc Real.sqrt M ≤ Real.sqrt (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = sc.T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul adj_101.le]; norm_num
  have he1 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  calc prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt M ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 * sc.T ^ (1 / 2000 : ℝ) := mul_le_mul_of_nonneg_left hs he1
    _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 2000) := by unfold prime_power_residue_family_condition.neg_mul_error_bound; rw [Real.rpow_add adj_101]
    _ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

end ResidueMeasure_14

def residue_scale_condition_1 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q h_loc_22155 Q₂ measure_index_size : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q] [NeZero h_loc_22155] [NeZero Q₂] [NeZero measure_index_size],
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q ≤ RationalGradedStabilizer → 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q₂ ≤ h_loc_22155 →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h * sc.T ^ 2 * Q ≤ Q₂ →
    h_arg_10194 ≤ Real.log RationalGradedStabilizer → Real.log RationalGradedStabilizer ≤ US → h_arg_10194 ≤ Real.log h_loc_22155 → Real.log h_loc_22155 + 10 * Real.log sc.T ≤ US →
    ∀ J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η), ∀ J₂ : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc h_loc_22155 ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η),
      ∀ (v : Fin 3) (A : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂) (B' : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q)
          (Z : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size), siegel_uniformization_1 (fun o => (A o, (B' o, Z o))) →
          isi_100 ((change_box_modulus (some (projective_residue_finset v)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y (fun o => combine_residue_families_1 (B' o) (Z o))) ^ 2 ≤ isi_100 ((change_box_modulus (some (projective_residue_finset v)) Q₂ (Inv_100.wei_100 fun x => (J₂ x).toEquivariantApproximation.toInv_100)).Y A) ^ 2 + C * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * (Fintype.card (AdmissibleScale Φ β r) : ℝ)

theorem analytic_bound_of_coeff_vanishing : residue_scale_condition_1 := by
  obtain ⟨c₁, hK⟩ := ModularMeasure_5.finite_measure_scale_of_parameters
  refine ⟨max c₁ 729, 9, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q h_loc_22155 Q₂ measure_index_size _ _ _ _ _ hN hR h_le_4957 h_arg_6469 hY hQ₂ hl₁ hl₂ h_arg_239 h_arg_13924
    J J₂ v A B' Z hU
  have aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := hR.env.exists_small_power_specialization
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have first_period_eq : (0 : ℝ) ≤ (Fintype.card (AdmissibleScale Φ β r) : ℝ) := Nat.cast_nonneg _
  have h_le_3914 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 := sq_nonneg _
  have h_mem_481 : siegel_uniformization_1 fun o => (B' o, Z o) := FiniteIndexData.uniformization_comp_1 FiniteIndexData.snd_projection_condition _ hU
  have hX : siegel_uniformization_1 fun o => combine_residue_families_1 (B' o) (Z o) := by
    have h0 := siegel_uniformization_translate (q := fun _ : AdmissibleScale Φ β r => Q) h_mem_481 (fun d α => ((d α).val : ZMod Q))
    exact h0
  have height_linear_forms_le := ResidueMeasure_14.invariant_pair_fiber_estimate J (some (projective_residue_finset v)) _ hX
  have h_loc_6078 := mul_le_mul_of_nonneg_left (ResidueMeasure_14.scale_error_le_negative_power_sq aev_102) first_period_eq
  have hne_106 : 0 ≤ ∑ x : AdmissibleScale Φ β r, profile_comparison sc.n ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)
      ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η) := Finset.sum_nonneg fun _ _ => profile_comparison_nonneg _ _ _
  suffices hei_109 : ∑ x : AdmissibleScale Φ β r, profile_comparison sc.n ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)
      ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η) ≤
      isi_100 ((change_box_modulus (some (projective_residue_finset v)) Q₂ (Inv_100.wei_100 fun x => (J₂ x).toEquivariantApproximation.toInv_100)).Y A) ^ 2 +
        8 * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * (Fintype.card (AdmissibleScale Φ β r) : ℝ) by
    have h_loc_102 : (Fintype.card (AdmissibleScale Φ β r) : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 =
        prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * (Fintype.card (AdmissibleScale Φ β r) : ℝ) := mul_comm _ _
    nlinarith [height_linear_forms_le, h_loc_6078, hei_109, h_loc_102]
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  · have hE : ∑ x : AdmissibleScale Φ β r, profile_comparison sc.n ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)
        ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η) = 0 := by
      rw [Finset.univ_eq_empty, Finset.sum_empty]
    rw [hE]
    positivity
  have h_le_5827 : (1 : ℝ) ≤ scale_threshold β r := by
    have h1 := PrimeMeasure_11.one_le_weight_index hN
    unfold scale_threshold
    exact_mod_cast le_trans h1 (Nat.le_add_right _ _)
  have hR₁ := hR.mono (le_max_left c₁ 729)
  have hle_124 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  obtain ⟨invariant_pair_approx, h_loc_19040⟩ := hK hN hR₁ h_arg_239 (by linarith) J₂
  have h_le_3732 : 1 ≤ h := le_trans (one_le_pow₀ pol_110) hR.env.cubic_splitting_bound
  have polynomial_relation_iff : 1 ≤ sc.T ^ 2 := one_le_pow₀ pol_110
  have h_ne_zero_368 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have h_loc_16353 : 1 ≤ h * sc.T ^ 2 := one_le_mul_of_one_le_of_one_le h_le_3732 polynomial_relation_iff
  have h_loc_969 : (Q : ℝ) ≤ Q₂ := by nlinarith [mul_le_mul_of_nonneg_right h_loc_16353 h_ne_zero_368]
  have h_mem_2499 : sc.τ * Q ≤ sc.τ * Q₂ := mul_le_mul_of_nonneg_left h_loc_969 sc.tau_pos.le
  have h_le_6119 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₂ := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with h_loc_13118 | h_loc_13118
    · have h_loc_10516 : sc.T ≤ sc.T ^ 2 := by nlinarith
      have : 10 * sc.Y ^ sc.n * sc.T ≤ 10   * sc.Y ^ sc.n * sc.T ^ 2 :=
        mul_le_mul_of_nonneg_left h_loc_10516 (by positivity)
      linarith
    · have h1 : 10 * sc.Y ^ sc.n * sc.T < 0 := by nlinarith
      have h2 : 0 ≤ sc.τ * Q₂ := mul_nonneg sc.tau_pos.le (Nat.cast_nonneg _)
      linarith
  have h_loc_15614 : Real.log h_loc_22155 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [hR.small_scale_le]
  have hA : siegel_uniformization_1 A := FiniteIndexData.uniformization_comp_1 FiniteIndexData.fst_satisfies_prime_condition _ hU
  have hl := PrimeMeasure_11.prime_power_residue_finset_bound hN aev_102 hR.env.step_bound J₂ invariant_pair_approx h_loc_19040 h_arg_6469 h_le_6119 h_loc_15614 v A hA
  have h_lt_505 : (scale_threshold β r : ℝ) ≠ 0 := by positivity
  have hδ : (scale_threshold β r : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) / (scale_threshold β r : ℝ) =
      prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by field_simp
  have h_lt_190 := ResidueMeasure_14.sqrt_mul_negative_power_le pol_110 hR.env.step_bound
  have h_le_2983 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have h_loc_8716 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 / (scale_threshold β r : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := div_le_self h_le_2983 h_le_5827
  rw [hδ] at hl
  set G : ℝ := ∑ x : AdmissibleScale Φ β r, profile_comparison sc.n ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)
      ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η) with h_loc_7129
  set M : ℝ := (Fintype.card (AdmissibleScale Φ β r) : ℝ) with h_arg_5284
  set x₂ : ℝ := isi_100 ((change_box_modulus (some (projective_residue_finset v)) Q₂ (Inv_100.wei_100 fun x => (J₂ x).toEquivariantApproximation.toInv_100)).Y A) with hx₂
  have ha : Real.sqrt G - 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ x₂ := by linarith
  have hs := PrimeMeasure_11.sq_sub_twice_mul_le_sq (Real.sqrt_nonneg G) (by positivity) ha
  rw [Real.sq_sqrt hne_106] at hs
  have hB : G ≤ Θ * M := PrimeMeasure_11.finite_measure_scale_consequence hR J
  have h_le_3767 : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.weight_coordinate_le_theta
  have hM1 : (1 : ℝ) ≤ M := by
    rw [h_arg_5284]
    exact_mod_cast Fintype.card_pos
  have hsN : Real.sqrt G ≤ (1 + Θ) * M := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h_loc_6977 : Θ * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 :=
    PrimeMeasure_11.neg_mul_error_le_sq (le_max_right _ _) hR.env.power_le_tensor_height
  have h_le_210 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 := by
    have := PrimeMeasure_11.neg_mul_error_le_sq (Θ := 1) (sc := sc) (c := 729) le_rfl (by rw [one_pow]; exact pol_110)
    simpa using this
  have hlo_102 : 2 * Real.sqrt G * (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) ≤ 8 * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M := by
    have h3 : 2 * Real.sqrt G * (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) ≤ 2 * ((1 + Θ) * M) * (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : 2 * ((1 + Θ) * M) * (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) = 4 * M * (prime_power_residue_family_condition.neg_mul_error_bound sc 5 + Θ * prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by ring
    have h5 : 4 * M * (prime_power_residue_family_condition.neg_mul_error_bound sc 5 + Θ * prime_power_residue_family_condition.neg_mul_error_bound sc 5) ≤ 4 * M * (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have abv_100 : 4 * M * (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2) = 8 * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M := by ring
    linarith
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures
