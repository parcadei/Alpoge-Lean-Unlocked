module
public import P.AdjointInvariantProjector_M93831
public import P.UniformFamilyProfileBound_M99911
public import P.CenteredIndependentSumEq_M61396
public import P.DegreeBudgetBounds_M71620
public import P.RankPreservingEvaluationBound_M42909
public import P.NormalizeEqSelfOfZero_M27767
public import P.EqZeroOfDerivationRelation_M91936

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem ValuativeRankOneBounds.family_mass_lower_bound {g : FiniteSetWithZeroAndFinset} (s : ValuativeRankOneBounds g) (n : ℕ) :
    (1 - g.η) * family_mass n s.concatenate_intervals ≤ s.rank_one_radius := by
  classical
  have hβ := g.beta_condition
  have hη := g.inv_sq_pos
  have h_le_3447 := g.scale_eq_4
  have hm : ∀ i : ℕ, MeasurableSet (g.tendsto_centered_value_log i) := fun i => measurableSet_Ioc
  have hle : ∀ i : ℕ, g.β * Real.exp (i * g.η) ≤ g.β * Real.exp ((i + 1) * g.η) := by
    intro i
    have : (i : ℝ) * g.η ≤ (i + 1) * g.η := by nlinarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) hβ.le
  have hsub : ∀ i : ℕ, g.tendsto_centered_value_log i ⊆ Set.Ioi 0 := by
    intro i μ hμ
    exact lt_trans (by positivity) hμ.1
  have hI : ∀ i : ℕ, Integrable ((g.tendsto_centered_value_log i).indicator (fun _ => (1 : ℝ)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro i
    have h : IntegrableOn (fun _ => (1 : ℝ)) (g.tendsto_centered_value_log i) volume := by
      unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log
      exact (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (h.integrable_indicator (hm i)).integrableOn
  have bounded_field_representation_one : ∀ i : ℕ, ∫ μ in Set.Ioi (0 : ℝ), (g.tendsto_centered_value_log i).indicator (fun _ => (1 : ℝ)) μ =
      g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η) := by
    intro i
    rw [integral_indicator (hm i), Measure.restrict_restrict (hm i), Set.inter_eq_left.mpr (hsub i),
      setIntegral_const]
    simp only [Measure.real, FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Real.volume_Ioc, smul_eq_mul, mul_one]
    rw [ENNReal.toReal_ofReal (sub_nonneg.2 (hle i))]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ (m : ℕ) (μ : ℝ), (s.concatenate_intervals m μ : ℝ) = ∑ i ∈ Finset.range g.K,
      (if m < s.f i then (s.φ i : ℝ) else 0) * (g.tendsto_centered_value_log i).indicator (fun _ => (1 : ℝ)) μ := by
    intro m μ
    simp only [ValuativeRankOneBounds.concatenate_intervals, NNReal.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hμ : μ ∈ g.tendsto_centered_value_log i <;> split_ifs <;> simp [hμ, Set.indicator_apply]
  have hm1 : ∀ m : ℕ, ∫ μ in Set.Ioi (0 : ℝ), (s.concatenate_intervals m μ : ℝ) = ∑ i ∈ Finset.range g.K,
      (if m < s.f i then (s.φ i : ℝ) else 0) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)) := by
    intro m
    simp_rw [exists_ad_nilpotent_eigenvector_of_row_pairings m]
    rw [integral_finset_sum _ (fun i _ => (hI i).const_mul _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, bounded_field_representation_one i]
  have hD : family_mass n s.concatenate_intervals = ∑ i ∈ Finset.range g.K,
      (∑ m ∈ Finset.range n, if m < s.f i then (s.φ i : ℝ) else 0) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)) := by
    unfold family_mass
    simp_rw [hm1]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  rw [hD, Finset.mul_sum]
  unfold ValuativeRankOneBounds.rank_one_radius
  refine Finset.sum_le_sum fun i _ => ?_
  have h_loc_20465 : (∑ m ∈ Finset.range n, if m < s.f i then (s.φ i : ℝ) else 0) ≤ (s.f i : ℝ) * s.φ i := by
    have hc : ((Finset.range n).filter (fun m => m < s.f i)).card ≤ s.f i := by
      calc _ ≤ (Finset.range (s.f i)).card := Finset.card_le_card (fun m hm => by
              simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; exact hm.2)
        _ = s.f i := Finset.card_range _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (NNReal.coe_nonneg _)
  have he := Real.exp_pos ((i : ℝ) * g.η)
  have h1 : Real.exp ((i + 1) * g.η) = Real.exp (i * g.η) * Real.exp g.η := by
    rw [← Real.exp_add]; ring_nf
  have h2 : (1 - g.η) * Real.exp g.η ≤ 1 := by
    have h3 := Real.add_one_le_exp (-g.η)
    have h4 : Real.exp (-g.η) * Real.exp g.η = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos g.η]
  have hlo_102 : (1 - g.η) * (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)) ≤
      g.η * (g.β * Real.exp (i * g.η)) := by
    rw [h1]
    have h5 := mul_le_mul_of_nonneg_left h2 (le_of_lt (mul_pos hβ he))
    nlinarith [h5]
  have h_loc_2176 : 0 ≤ 1 - g.η := by linarith
  have hlen0 := sub_nonneg.2 (hle i)
  have hfφ : 0 ≤ (s.f i : ℝ) * s.φ i := by positivity
  calc (1 - g.η) * ((∑ m ∈ Finset.range n, if m < s.f i then (s.φ i : ℝ) else 0) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)))
      ≤ (1 - g.η) * (((s.f i : ℝ) * s.φ i) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η))) := by gcongr
    _ = ((s.f i : ℝ) * s.φ i) * ((1 - g.η) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η))) := by ring
    _ ≤ ((s.f i : ℝ) * s.φ i) * (g.η * (g.β * Real.exp (i * g.η))) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem rank_one_projector_estimate (hH : galois_field_measure_condition) : ∃ c₂ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : FlatUltrafilterModel), masked_coefficient_condition_1 w.A →
    ∀ (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (S z : ℝ), AdjointInvariantProjector c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (HomogeneousMonomialCircuit : σ → ValuativeRankOneBounds g) (q Ω : σ → ℕ) [∀ α, NeZero (q α)],
      Frame c' sc g S z N (fun α => (HomogeneousMonomialCircuit α).concatenate_intervals) q Ω → (∀ α i, (HomogeneousMonomialCircuit α).φ i = 1) →
      (∀ α i, (HomogeneousMonomialCircuit α).f i ≤ sc.n) →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (q α) (HomogeneousMonomialCircuit α).concatenate_intervals) (A : Finset σ) (Ps : Finset Nat.Primes),
      (∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc.T) →
    ∀ X : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1), siegel_uniformization_1 (fun ω k => X k ω) →
      -(2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β * S ^ c₂) -
          (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 4 ≤
        ∑ P ∈ Ps, Real.log P * (w.prime_pairing P (w.invariant_pair_value N J X) (w.line_estimate_of_local_max N (ultrascale_ball_weight sc g) Ω P A X) -
          N * ∑ α ∈ A, (HomogeneousMonomialCircuit α).rank_one_radius) := by
  classical
  obtain ⟨c₂', tot_100, hC⟩ := uniform_family_profile_bound hH 7
  obtain ⟨cS, h_loc_24376⟩ := LogarithmicPrimeSums.PrimeLocalMeasure.rank_one_family_scale_bound_1 hH
  refine ⟨2 * c₂' + 13, tot_100 + cS + 30, ?_⟩
  intro c' hc' w hI sc g S z hM σ _ _ N HomogeneousMonomialCircuit q Ω _ hF hφ hf J A Ps hPs X hX
  have h_loc_2220 : (100 : ℝ) ≤ S := le_trans hM.one_le_z hM.valuation_bound_of_transcendental_ratio
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_ne_zero_1056 : 0 < g.β := g.beta_condition
  have hST : S ^ 30 ≤ sc.T := le_trans (pow_le_pow_right₀ hS1 (by omega)) hM.pow_le_scale_1
  have h_loc_22088 : sc.T ^ (tot_100 + cS + 30) ≤ g.β := hM.log_terms_le_fractional_powers.2.2.2.1
  have h_le_1511 : sc.T ^ 30 ≤ g.β := le_trans (pow_le_pow_right₀ pol_110 (by omega)) h_loc_22088
  have h_le_3936 : sc.T ≤ g.β := le_trans (le_self_pow₀ pol_110 (by norm_num)) h_le_1511
  have h_le_1699 : (1 : ℝ) ≤ g.β := le_trans pol_110 h_le_3936
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have h_le_649 : S ≤ sc.T := le_trans (le_self_pow₀ hS1 (by norm_num)) hST
  have hS2 : S ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) hST
  have h_loc_4837 : S ^ 20 ≤ (N : ℝ) := hF.eight_le_level
  have h_loc_15806 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) h_loc_4837
  have hN1 : 1 ≤ N := by exact_mod_cast h_loc_15806
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · have matrix_comparison_of_local_data : Fintype.card σ = 0 := Fintype.card_eq_zero
    have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    have h_loc_9239 : w.invariant_pair_value N J X = 0 := by
      unfold FlatUltrafilterModel.invariant_pair_value FlatUltrafilterModel.invariant_approximation_element
      rw [Finset.univ_eq_empty, sum_empty_eq_zero]
    rw [matrix_comparison_of_local_data, hA, h_loc_9239]
    simp [FlatUltrafilterModel.prime_pairing, com_125.eq_zero_of_derivation_relation]
  have val_151 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨α₀⟩
  have h_mem_802 : (Fintype.card σ : ℝ) ≤ S := hF.card_le
  have h_loc_8439 : (0 : ℝ) ≤ z := by linarith [hM.one_le_z]
  have h_mem_158 : z ≤ S := hM.valuation_bound_of_transcendental_ratio
  have h_loc_16434 : z ≤ sc.T := le_trans h_mem_158 h_le_649
  have h_mem_1543 : (Fintype.card σ : ℝ) ≤ sc.T := le_trans h_mem_802 h_le_649
  have number_field_polynomial_4 : 1 ≤ Real.exp (g.K * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le)
  have double_block_equiv_1 : Real.exp (g.K * g.η) ≤ 2 := hM.exp_le_pow_mul_exp
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_parameter
  have hnz : (sc.n : ℝ) ≤ z := hM.scale_error_le_fourth_pow
  have exc_101 : 0 ≤ ultrascale_ball_weight sc g :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h_ne_zero_1056.le) (Real.exp_pos _).le
  have h_loc_24212 : g.β ≤ ultrascale_ball_weight sc g := by
    unfold ultrascale_ball_weight
    have : 1 ≤ (sc.n : ℝ) * Real.exp (g.K * g.η) := one_le_mul_of_one_le_of_one_le hn1 number_field_polynomial_4
    nlinarith
  have height_pair_one : ultrascale_ball_weight sc g ≤ 2 * z * g.β := by
    unfold ultrascale_ball_weight
    have h1 : (sc.n : ℝ) * Real.exp (g.K * g.η) ≤ z * 2 := mul_le_mul hnz double_block_equiv_1 (Real.exp_pos _).le h_loc_8439
    nlinarith
  have h_le_2108 : ultrascale_ball_weight sc g ≤ g.β * sc.T := by
    have h_le_950 : 2 * z ≤ sc.T := by nlinarith
    nlinarith
  have h_le_6439 : g.β / sc.T ≤ ultrascale_ball_weight sc g := le_trans (div_le_self h_ne_zero_1056.le pol_110) h_loc_24212
  have hRS : FiniteMeasureScaleBounds cS sc g := FiniteMeasureScaleBounds.mono (by omega) hM.log_terms_le_fractional_powers
  have h_le_66 : AdjointInvariantProjector tot_100 sc g S z := ⟨FiniteMeasureScaleBounds.mono (by omega) hM.log_terms_le_fractional_powers, hM.one_le_z, hM.valuation_bound_of_transcendental_ratio,
      le_trans (pow_le_pow_right₀ hS1 (by omega)) hM.pow_le_scale_1, hM.scale_error_le_fourth_pow, hM.log_bound_eq, hM.filtration_mono, hM.exp_le_pow_mul_exp, hM.scale_eq_4,
      le_trans (pow_le_pow_right₀ h_loc_8098 (by omega)) hM.bound_eq_trans⟩
  obtain ⟨hU, -⟩ := (joint_iff_marginals_and_independence (E := fun k ω => X k ω)).mp hX
  have h_le_6454 : (1 : ℝ) ≤ sc.Y := by
    obtain ⟨P₀, h_arg_10824, -⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists sc.ω ((J α₀).names (X (α₀, ⟨0, hN1⟩)) (hU _)) sc.ultrascale_error_lt_one
    have h7 : (7 : ℝ) ≤ P₀ := by exact_mod_cast sc.ω.seven_le_mem P₀ h_arg_10824
    linarith [(sc.exists_computable_growth_exponent P₀ h_arg_10824).2]
  have h_loc_13118 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ h_le_6454
  have hqm : ∀ c₀ : ℕ, c₀ ≤ c' → ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := fun c₀ hc α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_loc_8098 hc) (by linarith)) (hF.one_le_place_scale α)
  have h_loc_5753 : ∀ α, 1 ≤ Ω α := fun α =>
    Nat.pos_of_dvd_of_pos (hF.omega_dvd_modulus α) (Nat.pos_of_ne_zero (NeZero.ne (q α)))
  have h_le_8036 : ∀ α, sc.T ^ cS ≤ Ω α := by
    intro α
    have h1 : sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ 2 * sc.T ^ c' * Ω α := le_trans (hF.one_le_place_scale α) (hF.omega_mul_upsilon_le_exp α)
    have h_loc_11702 : 0 < sc.T ^ c' := pow_pos (by linarith) _
    have h_le_4452 : 0 ≤ g.β ^ c' * sc.T ^ c' := mul_nonneg (pow_nonneg h_ne_zero_1056.le _) h_loc_11702.le
    rw [mul_pow] at h1
    have h2 : g.β ^ c' * sc.T ^ c' ≤ (2 * Ω α) * sc.T ^ c' := by nlinarith
    have h3 : g.β ^ c' ≤ 2 * Ω α := le_of_mul_le_mul_right h2 h_loc_11702
    have h4 : g.β ≤ g.β ^ c' := le_self_pow₀ h_le_1699 (by omega)
    have e1 : sc.T ^ (cS + 1) ≤ sc.T ^ (tot_100 + cS + 30) := pow_le_pow_right₀ pol_110 (by omega)
    have e2 : 2 * sc.T ^ cS ≤ sc.T ^ (cS + 1) := by
      rw [pow_succ]; nlinarith [pow_pos (by linarith : (0 : ℝ) < sc.T) cS]
    linarith
  have h_loc_12415 : ∀ α, (Ω α : ℝ) * sc.T ^ cS ≤ q α := fun α => le_trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ pol_110 (by omega)) (Nat.cast_nonneg _)) (hF.pow_mul_weight_le α)
  have he : 100 * sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ (tot_100 + cS + 30))⁻¹ := hM.log_terms_le_fractional_powers.1.1
    have hme_102 : 0 < sc.T ^ (tot_100 + cS + 30) := pow_pos (by linarith) _
    have h2 : 100 * sc.T ≤ sc.T ^ (tot_100 + cS + 30) := by
      have : sc.T ^ 2 ≤ sc.T ^ (tot_100 + cS + 30) := pow_le_pow_right₀ pol_110 (by omega)
      have h_loc_18083 : 100 * sc.T ≤ sc.T ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right h_loc_22210 (by linarith)
      linarith
    have h3 : sc.e * sc.T ^ (tot_100 + cS + 30) ≤ 1 := by
      calc _ ≤ (sc.T ^ (tot_100 + cS + 30))⁻¹ * sc.T ^ (tot_100 + cS + 30) := mul_le_mul_of_nonneg_right h1 hme_102.le
        _ = 1 := inv_mul_cancel₀ hme_102.ne'
    calc 100 * sc.e * sc.T = sc.e * (100 * sc.T) := by ring
      _ ≤ sc.e * sc.T ^ (tot_100 + cS + 30) := mul_le_mul_of_nonneg_left h2 sc.ramification_index_pos.le
      _ ≤ 1 := h3
  have h_loc_12435 : (g.K : ℝ) * g.η ≤ 1 := by linarith [Real.add_one_le_exp ((g.K : ℝ) * g.η)]
  have h_le_7190 : 0 ≤ (g.K : ℝ) * g.η := mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le
  have hlo_169 : (sc.n : ℝ) * (g.K * g.η) ≤ z := by nlinarith
  have h_le_2625 : (N : ℝ) ^ 10 ≤ sc.T := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg N) hF.period_index_le_exp 10
    rwa [← Real.rpow_natCast (sc.T ^ (1 / 10 : ℝ)) 10, ← Real.rpow_mul (by linarith),
      show (1 / 10 : ℝ) * ((10 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have hs : ∀ (α : σ) (_ : Nat.Primes), (if α ∈ A then ultrascale_ball_weight sc g else 0) = 0 ∨
      (g.β / sc.T ≤ (if α ∈ A then ultrascale_ball_weight sc g else 0) ∧
        (if α ∈ A then ultrascale_ball_weight sc g else 0) ≤ g.β * sc.T) := by
    intro α _
    by_cases h : α ∈ A
    · right; rw [if_pos h]; exact ⟨h_le_6439, h_le_2108⟩
    · left; rw [if_neg h]
  have h_mem_1607 : ∀ (α : σ) (_ : Nat.Primes), (if α ∈ A then ultrascale_ball_weight sc g else 0) ≤ ultrascale_ball_weight sc g := by
    intro α _; split_ifs <;> linarith
  have prime_bound_le : 0 < ((N : ℝ) ^ 2 * S ^ 10)⁻¹ := inv_pos.2 (mul_pos (pow_pos (by linarith) 2) (pow_pos (by linarith) 10))
  have hδ1 : ((N : ℝ) ^ 2 * S ^ 10)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_loc_15806) (one_le_pow₀ hS1))
  let ν : DenseRationalPlaceSystem.LocalDivisorSpaces w.A :=
    { supp := Ps
      n := fun ℓ => (w.A.pl ℓ).exists_fixed_tripotent_of_idempotent (w.line_estimate_of_local_max N (ultrascale_ball_weight sc g) Ω ℓ A X)
      compact_chart_density_gluing := fun ℓ => ((w.A.pl ℓ).filtration_projection_properties (w.line_estimate_of_local_max N (ultrascale_ball_weight sc g) Ω ℓ A X) 0).2.1 }
  have h_loc_21403 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).exists_fixed_tripotent_of_idempotent (prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ × Fin N =>
      (if k.1 ∈ A then ultrascale_ball_weight sc g else 0).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) := fun P _ => by
    show (w.A.pl P).exists_fixed_tripotent_of_idempotent (w.line_estimate_of_local_max N (ultrascale_ball_weight sc g) Ω P A X) = _
    rw [LogarithmicPrimeSums.PrimeDistribution_4.line_estimate_eq_character_sum w N (ultrascale_ball_weight sc g) Ω P A X hX]
  obtain ⟨y, hyR, h_loc_14963, h_mem_1263⟩ := h_loc_24376 w hI sc g hRS σ h_mem_1543 HomogeneousMonomialCircuit hf (fun _ => g.β * Real.exp (g.K * g.η))
    (fun α => LogarithmicPrimeSums.PrimeDistribution_4.rank_preserving_evaluation_bound (HomogeneousMonomialCircuit α)) q z (hqm cS (by omega)) hF.measure_eq_1 h_loc_16434 J (S ^ c₂')
    (g.β * S ^ c₂') (S ^ 7)⁻¹ √((Fintype.card σ : ℝ) * (z + 1)) (one_le_pow₀ hS1)
    (fun X' hX' => hC w sc g S z h_le_66 σ h_mem_802 (fun α => (HomogeneousMonomialCircuit α).concatenate_intervals) hF.tiles q (hqm tot_100 (by omega)) hF.measure_eq_1 J X' hX')
    (fun X' hX' => LogarithmicPrimeSums.PrimeDistribution_4.ultrafilter_coordinate_approximation w J hF.tiles hlo_169 he X' hX')
    Ω h_loc_5753 h_le_8036 h_loc_12415 Ps (fun P hP => (hPs P hP).2) (fun α _ => if α ∈ A then ultrascale_ball_weight sc g else 0)
    (fun _ => ultrascale_ball_weight sc g) hs h_mem_1607 (fun _ => exc_101) (fun _ => h_le_2108) N hN1 ((N : ℝ) ^ 2 * S ^ 10)⁻¹ prime_bound_le hδ1 X hX ν rfl h_loc_21403
  have h_loc_18177 : (w.invariant_pair_value N J X).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
    w.projection_sum_eq_zero_1 Finset.univ _ fun k _ => (J k.1).mean _ (hU k)
  have h_loc_22369 : ∀ P : Nat.Primes, (w.line_estimate_of_local_max N (ultrascale_ball_weight sc g) Ω P A X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    intro P
    unfold FlatUltrafilterModel.line_estimate_of_local_max
    exact w.projection_sum_eq_zero_1 _ _ fun k _ =>
      (LogarithmicPrimeSums.PrimeDistribution_4.weighted_residue_sum_bound w Ω P X hX (fun _ => (ultrascale_ball_weight sc g).toNNReal) k).1
  have hb : ∀ P ∈ Ps, (w.A.pl P).b y (ν.n P) - (√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (ultrascale_ball_weight sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z)) ≤
      w.prime_pairing P (w.invariant_pair_value N J X) (w.line_estimate_of_local_max N (ultrascale_ball_weight sc g) Ω P A X) := by
    intro P _
    have hl := coordinate_dist_bound (w.A.pl P) hyR.mean h_loc_18177 (ν.compact_chart_density_gluing P)
    have hd : dist (ν.n P) ProjectiveKobayashiChain.o = isi_100 (w.line_estimate_of_local_max N (ultrascale_ball_weight sc g) Ω P A X) := by
      show dist ((w.A.pl P).exists_fixed_tripotent_of_idempotent (w.line_estimate_of_local_max N (ultrascale_ball_weight sc g) Ω P A X)) ProjectiveKobayashiChain.o = _
      rw [(w.A.pl P).dist_basepoint_eq_filtration_value, normalize_eq_self_of_zero (h_loc_22369 P)]
    have hn := LogarithmicPrimeSums.PrimeDistribution_4.line_estimate_of_log_bound w N exc_101 Ω P A X hX h_loc_8439 hF.measure_eq_1
    have height_bound_prod : dist y (w.invariant_pair_value N J X) * dist (ν.n P) ProjectiveKobayashiChain.o ≤ (√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (ultrascale_ball_weight sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z)) := by
      rw [hd]; exact mul_le_mul h_loc_14963 hn (matrix_norm_nonneg _) (le_trans dist_nonneg h_loc_14963)
    have h2 := (abs_le.mp hl).2
    show _ ≤ (w.A.pl P).b (w.invariant_pair_value N J X) (ν.n P)
    linarith
  have hlo_117 : 0 ≤ w.d.D y := w.d.degree_nonneg_of_rank_zero hyR.fin
  have h_loc_23671 : w.d.local_divisor_weight ν y = w.d.D y - ∑ P ∈ Ps, Real.log P * (w.A.pl P).b y (ν.n P) := rfl
  have hγ : ∀ P ∈ Ps, ∑ α, ((HomogeneousMonomialCircuit α).local_exponent_sum_sub_correction (g.β * Real.exp (g.K * g.η)) (if α ∈ A then ultrascale_ball_weight sc g else 0) P -
      g.β / (2 * sc.T)) = (∑ α ∈ A, (HomogeneousMonomialCircuit α).rank_one_radius) - (Fintype.card σ : ℝ) * (g.β / (2 * sc.T)) := by
    intro P hP
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    have h1 : ∀ α, (HomogeneousMonomialCircuit α).local_exponent_sum_sub_correction (g.β * Real.exp (g.K * g.η)) (if α ∈ A then ultrascale_ball_weight sc g else 0) P =
        if α ∈ A then (HomogeneousMonomialCircuit α).rank_one_radius else 0 := by
      intro α
      split_ifs
      · exact LogarithmicPrimeSums.PrimeDistribution_4.ball_weight_lower_bound_eq sc (HomogeneousMonomialCircuit α) (hf α) (hPs P hP).1
      · exact LogarithmicPrimeSums.PrimeDistribution_4.refined_transfer_value_zero (HomogeneousMonomialCircuit α) _ _
    rw [Finset.sum_congr rfl fun α _ => h1 α, Finset.sum_ite_mem, Finset.univ_inter]
  have h_le_5730 : ∑ P ∈ Ps, Real.log P * ((N : ℝ) * (∑ α, ((HomogeneousMonomialCircuit α).local_exponent_sum_sub_correction (g.β * Real.exp (g.K * g.η))
        (if α ∈ A then ultrascale_ball_weight sc g else 0) P - g.β / (2 * sc.T)) - (S ^ 7)⁻¹ * (10 * ultrascale_ball_weight sc g * √((Fintype.card σ : ℝ) * z))) -
        (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * ultrascale_ball_weight sc g * √((Fintype.card σ : ℝ) * z))) =
      (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (((∑ α ∈ A, (HomogeneousMonomialCircuit α).rank_one_radius) - (Fintype.card σ : ℝ) * (g.β / (2 * sc.T))) - (S ^ 7)⁻¹ * (10 * ultrascale_ball_weight sc g * √((Fintype.card σ : ℝ) * z))) - (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * ultrascale_ball_weight sc g * √((Fintype.card σ : ℝ) * z))) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun P hP => by rw [hγ P hP]
  rw [h_le_5730] at h_mem_1263
  obtain ⟨hE, h_loc_24024⟩ := LogarithmicPrimeSums.LogMonotonicity.deg_101 c₂' h_loc_2220 h_loc_8439 h_mem_158 val_151 h_mem_802 h_loc_4837 h_le_2625 hST h_le_1511 exc_101 height_pair_one
  have hle_124 : 0 ≤ (∑ P ∈ Ps, Real.log P) :=
    Finset.sum_nonneg fun P _ => Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have qua_113 : ∑ P ∈ Ps, Real.log P * (w.A.pl P).b y (ν.n P) - (∑ P ∈ Ps, Real.log P) * ((√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (ultrascale_ball_weight sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z))) ≤
      ∑ P ∈ Ps, Real.log P * w.prime_pairing P (w.invariant_pair_value N J X) (w.line_estimate_of_local_max N (ultrascale_ball_weight sc g) Ω P A X) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hb P hP) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
  have hgoal : ∑ P ∈ Ps, Real.log P * (w.prime_pairing P (w.invariant_pair_value N J X) (w.line_estimate_of_local_max N (ultrascale_ball_weight sc g) Ω P A X) -
      (N : ℝ) * (∑ α ∈ A, (HomogeneousMonomialCircuit α).rank_one_radius)) = ∑ P ∈ Ps, Real.log P * w.prime_pairing P (w.invariant_pair_value N J X) (w.line_estimate_of_local_max N (ultrascale_ball_weight sc g) Ω P A X) -
        (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (∑ α ∈ A, (HomogeneousMonomialCircuit α).rank_one_radius)) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun P _ => by ring
  have hcast : ((Fintype.card σ * N : ℕ) : ℝ) = (Fintype.card σ : ℝ) * (N : ℝ) := by push_cast; ring
  rw [hgoal, hcast]
  have h_loc_3361 := mul_le_mul_of_nonneg_left hE hle_124
  have local_valuation_transfer_of_variable_family : (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (((∑ α ∈ A, (HomogeneousMonomialCircuit α).rank_one_radius) - (Fintype.card σ : ℝ) * (g.β / (2 * sc.T))) - (S ^ 7)⁻¹ * (10 * ultrascale_ball_weight sc g * √((Fintype.card σ : ℝ) * z))) - (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * ultrascale_ball_weight sc g * √((Fintype.card σ : ℝ) * z))) - (∑ P ∈ Ps, Real.log P) * ((√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (ultrascale_ball_weight sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z))) - (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (∑ α ∈ A, (HomogeneousMonomialCircuit α).rank_one_radius)) = -((∑ P ∈ Ps, Real.log P) * ((N : ℝ) * ((Fintype.card σ : ℝ) * (g.β / (2 * sc.T))) + (N : ℝ) * ((S ^ 7)⁻¹ * (10 * ultrascale_ball_weight sc g * √((Fintype.card σ : ℝ) * z))) + (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * ultrascale_ball_weight sc g * √((Fintype.card σ : ℝ) * z)) + (√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (ultrascale_ball_weight sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z)) )) := by ring
  have complex_function_pairing : (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ : ℝ) * (N : ℝ)) * g.β / S ^ 4 = (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ : ℝ) * (N : ℝ) * g.β / S ^ 4) := by ring
  linarith

end ExtendedRiemannHypothesis_1
