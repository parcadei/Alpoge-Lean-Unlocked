module

public import P.ExistsIterateCloseToConstant_M86898

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.AdelicMeasure_7
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem frame_pairing_eq_gamma_div {E : BlowupSequenceOpenCover L} (F : E.WeightSequenceData) :
    galois_weight_pairing_2 F.m' (E.frame_vanishing_and_independence F.v) (F.e 0) = F.γ / (E.A : ℝ) := by
  classical
  have h_loc_3996 : ∀ s t : ℕ, s ≠ t → Disjoint (E.g.tendsto_centered_value_log s) (E.g.tendsto_centered_value_log t) := by
    have key : ∀ s t : ℕ, s < t → Disjoint (E.g.tendsto_centered_value_log s) (E.g.tendsto_centered_value_log t) := by
      intro s t hst
      rw [Set.disjoint_left]
      intro x hx hy
      simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hx hy
      have hle : E.g.β * Real.exp (((s : ℝ) + 1) * E.g.η) ≤ E.g.β * Real.exp ((t : ℝ) * E.g.η) := by
        apply mul_le_mul_of_nonneg_left _ E.g.beta_condition.le
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ E.g.inv_sq_pos.le
        exact_mod_cast hst
      linarith [hx.2, hy.1]
    intro s t hst
    rcases lt_or_gt_of_ne hst with h | h
    · exact key s t h
    · exact (key t s h).symm
  have h_loc_21192 : ∀ a b : ℕ, a ≠ b → Disjoint (E.real_slice a) (E.real_slice b) := by
    have key : ∀ a b : ℕ, a < b → Disjoint (E.real_slice a) (E.real_slice b) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro x hx hy
      simp only [BlowupSequenceOpenCover.real_slice, Set.mem_iUnion] at hx hy
      obtain ⟨s, hs, hxs⟩ := hx
      obtain ⟨t, ht, field_condition_of_dehomogenization_1⟩ := hy
      simp only [BlowupSequenceOpenCover.eli_100, Finset.mem_Ico] at hs ht
      have h1 : (a + 1) * E.N₁ ≤ b * E.N₁ := Nat.mul_le_mul_right _ hab
      have h2 : s < t := lt_of_lt_of_le (lt_of_lt_of_le hs.2 (Nat.sub_le _ _)) (h1.trans ht.1)
      exact Set.disjoint_left.mp (h_loc_3996 s t h2.ne) hxs field_condition_of_dehomogenization_1
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact key a b h
    · exact (key b a h).symm
  have hsub : E.real_slice F.i ⊆ Set.Ioi 0 := by
    intro μ hμ
    simp only [BlowupSequenceOpenCover.real_slice, Set.mem_iUnion] at hμ
    obtain ⟨t, _, ht⟩ := hμ
    simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at ht
    exact lt_trans (mul_pos E.g.beta_condition (Real.exp_pos _)) ht.1
  have hmeas : MeasurableSet (E.real_slice F.i) :=
    Finset.measurableSet_biUnion _ fun t _ => measurableSet_Ioc
  have h_loc_21217 : ∀ t : ℕ, ∫ μ in E.g.tendsto_centered_value_log t, μ⁻¹ = E.g.η := by
    intro t
    have ha : 0 < E.g.β * Real.exp ((t : ℝ) * E.g.η) := mul_pos E.g.beta_condition (Real.exp_pos _)
    have hb : 0 < E.g.β * Real.exp (((t : ℝ) + 1) * E.g.η) := mul_pos E.g.beta_condition (Real.exp_pos _)
    have hab : E.g.β * Real.exp ((t : ℝ) * E.g.η) ≤ E.g.β * Real.exp (((t : ℝ) + 1) * E.g.η) := by
      apply mul_le_mul_of_nonneg_left _ E.g.beta_condition.le
      apply Real.exp_le_exp.mpr
      rw [add_mul, one_mul]
      linarith [E.g.inv_sq_pos]
    rw [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha hb,
      mul_div_mul_left _ _ E.g.beta_condition.ne', ← Real.exp_sub, Real.log_exp]
    ring
  have h_loc_7123 : ∫ μ in E.real_slice F.i, μ⁻¹ = E.arithmetic_measure_constant := by
    rw [BlowupSequenceOpenCover.real_slice, integral_biUnion_finset (s := fun t => E.g.tendsto_centered_value_log t) _
      (fun t _ => measurableSet_Ioc)]
    · simp only [h_loc_21217, Finset.sum_const, BlowupSequenceOpenCover.eli_100, Nat.card_Ico, nsmul_eq_mul]
      have hc : (F.i + 1) * E.N₁ - 1 - F.i * E.N₁ = E.N₁ - 1 := by
        rw [add_mul, one_mul]
        omega
      rw [hc, Nat.cast_sub (by have := E.two_le_threshold; omega), Nat.cast_one, BlowupSequenceOpenCover.arithmetic_measure_constant]
    · intro s _ t _ hst
      exact h_loc_3996 s t hst
    · intro t _
      have ha : 0 < E.g.β * Real.exp ((t : ℝ) * E.g.η) := mul_pos E.g.beta_condition (Real.exp_pos _)
      refine (ContinuousOn.integrableOn_Icc (continuousOn_inv₀.mono ?_)).mono_set Set.Ioc_subset_Icc_self
      intro μ hμ
      exact ne_of_gt (lt_of_lt_of_le ha hμ.1)
  have exists_square_parameter_configuration : ∀ j, F.α (j + 1) ≤ F.α j := by
    intro j
    rcases F.step_eq_zero_or_bounded j with h | ⟨h, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg E.g.beta_condition.le (by linarith [E.sc.hundred_le_thirtieth_power])
      linarith
  have hα : ∀ k, 0 ≤ F.α k := by
    intro k
    by_cases hk : F.r ≤ k
    · rw [F.coeff_eq_zero_of_ge k hk]
    · have h := antitone_nat_of_succ_le exists_square_parameter_configuration (le_of_lt (not_le.mp hk))
      rw [F.coeff_eq_zero_of_ge F.r le_rfl] at h
      exact h
  have hA : (0 : ℝ) ≤ (E.A : ℝ) := NNReal.coe_nonneg _
  have hsum : ∀ k μ, μ ∈ E.real_slice F.i → E.frame_vanishing_and_independence F.v F.τ k μ = F.v F.τ F.i k := by
    intro k μ hμ
    simp only [BlowupSequenceOpenCover.frame_vanishing_and_independence]
    rw [Finset.sum_eq_single F.i]
    · rw [Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
    · intro j _ hj
      have hj' : μ ∉ E.real_slice j := fun h => Set.disjoint_left.mp (h_loc_21192 F.i j (Ne.symm hj)) hμ h
      rw [Set.indicator_of_notMem hj', mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr F.relfinrank_and_pow_lt_char) h
  have h_loc_5629 : ∀ k, ∫ μ in Set.Ioi (0 : ℝ), ((E.frame_vanishing_and_independence F.v F.τ k μ : ℝ≥0) : ℝ) * ((F.e 0 F.τ k μ : ℝ≥0) : ℝ) / μ
      = E.arithmetic_measure_constant * (F.α k * (F.v F.τ F.i k : ℝ)) / (E.A : ℝ) := by
    intro k
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ μ, ((E.frame_vanishing_and_independence F.v F.τ k μ : ℝ≥0) : ℝ) * ((F.e 0 F.τ k μ : ℝ≥0) : ℝ) / μ =
        (E.real_slice F.i).indicator (fun μ => ((F.v F.τ F.i k : ℝ) * (F.α k / (E.A : ℝ))) * μ⁻¹) μ := by
      intro μ
      by_cases hμ : μ ∈ E.real_slice F.i
      · have he : F.e 0 F.τ k μ = (F.α k / (E.A : ℝ)).toNNReal := by
          simp only [BlowupSequenceOpenCover.WeightSequenceData.e, BlowupSequenceOpenCover.galois_weight_of_sequence, ↓reduceIte, add_zero,
            Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
        rw [Set.indicator_of_mem hμ, hsum k μ hμ, he, Real.coe_toNNReal _ (div_nonneg (hα k) hA),
          div_eq_mul_inv]
      · have he : F.e 0 F.τ k μ = 0 := by
          simp only [BlowupSequenceOpenCover.WeightSequenceData.e, BlowupSequenceOpenCover.galois_weight_of_sequence, ↓reduceIte,
            Set.indicator_of_notMem hμ, mul_zero]
        rw [Set.indicator_of_notMem hμ, he, NNReal.coe_zero, mul_zero, zero_div]
    rw [integral_congr_ae (ae_of_all _ exists_ad_nilpotent_eigenvector_of_row_pairings), setIntegral_indicator hmeas,
      Set.inter_eq_right.mpr hsub, integral_const_mul, h_loc_7123]
    ring
  have h_loc_8279 : ∑ j ∈ Finset.range F.r, F.α j * (F.v F.τ F.i j : ℝ) =
      ∑ k ∈ Finset.range F.m', F.α k * (F.v F.τ F.i k : ℝ) := by
    apply Finset.sum_subset (Finset.range_mono F.r_le)
    intro k _ hk
    rw [F.coeff_eq_zero_of_ge k (by simpa using hk), zero_mul]
  unfold galois_weight_pairing_2 profile_comparison
  rw [Finset.sum_eq_single F.τ]
  · rw [Finset.sum_congr rfl fun k _ => h_loc_5629 k, ← Finset.sum_div, ← Finset.mul_sum,
      BlowupSequenceOpenCover.WeightSequenceData.γ, h_loc_8279]
  · intro τ' _ hτ'
    apply Finset.sum_eq_zero
    intro k _
    have h0 : ∀ μ, F.e 0 τ' k μ = 0 := by
      intro μ
      simp only [BlowupSequenceOpenCover.WeightSequenceData.e, BlowupSequenceOpenCover.galois_weight_of_sequence, hτ', ↓reduceIte]
    simp only [h0, NNReal.coe_zero, mul_zero, zero_div, integral_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.AdelicMeasure_7

end
