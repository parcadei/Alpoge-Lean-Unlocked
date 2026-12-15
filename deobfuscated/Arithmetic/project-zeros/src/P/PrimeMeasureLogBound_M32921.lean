module

public import P.FiniteMeasureScaleBounds_M03453
public import P.SmulConcatenateIntervals_M16458
public import P.WeightScaleCardLowerBound_M02800
public import P.LeRealPowerOfPowLe_M53465
public import P.CombineResidueCoordinatesSpec_M58629

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.MeasuredSetChoice

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

theorem prime_measure_log_bound : PrimeMeasure_11.integral_transform_condition_1 := by
  obtain ⟨submodule_size_bound, hK⟩ := ModularMeasure_5.finite_measure_scale_of_parameters
  refine ⟨max submodule_size_bound 4000, 2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q q₁ measure_index_size _ _ _ _ hN hR h_le_4957 h_arg_6980 h_arg_4633 hY h_le_8366 h_arg_13818 _h₁ _h₂
    _h₃ h_arg_4606 J v B' Z h_mem_481
  have aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := hR.env.exists_small_power_specialization
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_2983 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_nonneg adj_101.le _
  have hn : 0 ≤ isi_100 ((change_box_modulus (some (projective_residue_finset v)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y
      (fun o => combine_residue_families_1 (B' o) (Z o))) := dist_nonneg
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  ·
    have hW : IsEmpty (AdmissibleScale Φ β r) := by unfold AdmissibleScale; infer_instance
    have hsum : (∑ x : AdmissibleScale Φ β r, profile_comparison sc.n ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)
        ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)) = 0 := by
      rw [Finset.univ_eq_empty, Finset.sum_empty]
    rw [hsum, Real.sqrt_zero]
    linarith
  have h_loc_11725 : (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.step_bound
  have h_le_4631 : Real.log RationalGradedStabilizer ≤ sc.T ^ (1 / 1000 : ℝ) := h_arg_13818.trans hR.small_scale_le
  have h_ne_zero_368 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · have h_loc_10516 : sc.T ≤ sc.T ^ 2 := by nlinarith
      have h2 : 10 * sc.Y ^ sc.n * sc.T     ≤ 10 * sc.Y ^ sc.n * sc.T ^ 2 :=
        mul_le_mul_of_nonneg_left h_loc_10516 (by linarith)
      linarith
    · have h2 : sc.Y ^ sc.n * sc.T < 0 := mul_neg_of_neg_of_pos hy adj_101
      have h3 : 0 < sc.τ * Q := mul_pos sc.tau_pos h_ne_zero_368
      linarith
  obtain ⟨invariant_pair_approx, h_loc_16190⟩ := hK hN (hR.mono (le_max_left submodule_size_bound 4000)) h_le_8366 h_arg_13818 J
  have hX : siegel_uniformization_1 (fun o => combine_residue_families_1 (B' o) (Z o)) := FiniteIndexData.uniformization_comp_1 BlockNormalForm.combine_residue_coordinates_spec _ h_mem_481
  have hl := PrimeMeasure_11.prime_power_residue_finset_bound hN aev_102 h_loc_11725 J invariant_pair_approx h_loc_16190 h_le_4957 hQ' h_le_4631 v _ hX
  have h_le_5827 : (1 : ℝ) ≤ (scale_threshold β r : ℝ) := by
    have := PrimeMeasure_11.one_le_weight_index hN
    unfold scale_threshold
    exact_mod_cast (by omega : 1 ≤ coordinates_of_weight_operator β r + 2 * r)
  have h_lt_505 : (0 : ℝ) < (scale_threshold β r : ℝ) := by linarith
  have hδ : (scale_threshold β r : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) / (scale_threshold β r : ℝ) =
      prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by
    rw [mul_assoc]
    exact mul_div_cancel_left₀ _ h_lt_505.ne'
  rw [hδ] at hl
  have hsq : Real.sqrt (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) :=
    calc Real.sqrt (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ Real.sqrt (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt h_loc_11725
      _ = sc.T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul adj_101.le]
        norm_num
  have he1 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    have hpos : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_nonneg adj_101.le _
    calc prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 * sc.T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq hpos
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 2000) := by
          unfold prime_power_residue_family_condition.neg_mul_error_bound
          rw [Real.rpow_add adj_101]
      _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; rfl
  have h_loc_8716 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 / (scale_threshold β r : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := div_le_self h_le_2983 h_le_5827
  linarith

theorem exists_uniform_modular_log_constants : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q q₁ measure_index_size : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q] [NeZero q₁] [NeZero measure_index_size],
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q ≤ RationalGradedStabilizer → 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * measure_index_size ≤ q₁ →
    sc.T ^ C * measure_index_size ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_arg_10194 ≤ Real.log RationalGradedStabilizer → Real.log RationalGradedStabilizer ≤ US →
    zc ≤ Real.log q₁ → zc ≤ Real.log measure_index_size → h_arg_10194 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η),
      ∀ (v : Fin 3) (B' : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q) (Z : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size),
        siegel_uniformization_1 (fun o => (B' o, Z o)) →
          ∑ x : AdmissibleScale Φ β r, com_125.profile_comparison sc.n ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η) ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η) ≤
            isi_100 ((change_box_modulus (some (projective_residue_finset v)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y
                    (fun o => combine_residue_families_1 (B' o) (Z o))) ^ 2 + C * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * (Fintype.card (AdmissibleScale Φ β r) : ℝ) := by
  obtain ⟨c, C, hC⟩ := PrimeMeasure_11.log_bound_of_prime_measure_bound prime_measure_log_bound
  refine ⟨c, C, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q q₁ measure_index_size _ _ _ _ hN hR h_le_4957 hq₁ h_ne_zero_107 hY h₁ h₂ h₃ h₄ h₅ h₆
    J v B' Z hU
  have h := hC hN hR h_le_4957 hq₁ h_ne_zero_107 hY h₁ h₂ h₃ h₄ h₅ h₆ J v B' Z hU
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.MeasuredSetChoice
