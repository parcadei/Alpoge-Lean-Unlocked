module

public import P.AdjointInvariantProjector_M93831
public import P.FamilyMassLowerBound_M97508
public import P.RightEndpointMemLogBall_M56721
public import P.MeasurableOfBallBound_M97350
public import P.BoxConeZeroLocus_M28623
public import P.WeightedFiberFinsetBound_M78664
public import P.EqZeroOfDerivationRelation_M27568
public import P.LogSizePowerBound_M95918
public import P.NormalizeEqSelfOfZero_M27767
public import P.ProjectionActionEqZeroOfLoc_M30268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ResidueIntegral NonnegativeLog

set_option maxHeartbeats 800000 in
theorem exists_auxiliary_masked_coefficient_threshold (hH : galois_field_measure_condition) : ∃ c₂ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : FlatUltrafilterModel), masked_coefficient_condition_1 w.A →
    ∀ (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (S z : ℝ), AdjointInvariantProjector c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (A : Finset σ) (Ps : Finset Nat.Primes),
      (∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc.T) →
    ∀ X : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1), siegel_uniformization_1 (fun ω k => X k ω) →
      -(2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β * S ^ c₂) -
          (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 3 ≤
        ∑ P ∈ Ps, Real.log P * (w.prime_pairing P (w.invariant_pair_value N J X) (w.line_estimate_of_local_max N (ultrascale_ball_weight sc g) Ω P A X) -
          N * ∑ α ∈ A, (family_mass sc.n (a α) - g.β / z ^ 2)) := by
  obtain ⟨h_arg_6443, c₀, hG⟩ := rank_one_projector_estimate hH
  obtain ⟨h_arg_10760, cN, h_le_1955⟩ := exists_family_scale_exponents hH 10
  obtain ⟨relation_idempotent_presentation, blo_104⟩ := weight_projector_estimate hH c₀ cN
  refine ⟨h_arg_6443 + 2 * h_arg_10760 + 33, relation_idempotent_presentation + c₀ + cN + 1, ?_⟩
  intro c' hc' w hiso sc g S z hM σ _ _ N a q Ω _ hF J A Ps hPs X hX
  have h_loc_2220 : (100 : ℝ) ≤ S := hM.one_le_z.trans hM.valuation_bound_of_transcendental_ratio
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_loc_22088 : sc.T ^ c' ≤ g.β := hM.log_terms_le_fractional_powers.2.2.2.1
  have h_le_1699 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ (by linarith)) h_loc_22088
  have h_le_5078 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have h_le_360 : 0 ≤ ∑ P ∈ Ps, Real.log P := Finset.sum_nonneg fun P _ => h_le_5078 P
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    subst hA
    have hc : Fintype.card σ = 0 := Fintype.card_eq_zero
    have h0 : ∀ P : Nat.Primes, w.prime_pairing P (w.invariant_pair_value N J X) (w.line_estimate_of_local_max N (ultrascale_ball_weight sc g) Ω P ∅ X) = 0 := by
      intro P
      rw [invariant_pair_value_zero w N J X]
      exact eq_zero_of_derivation_relation w P _
    simp [h0, hc]
  obtain ⟨α₀⟩ := hσ
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) hF.eight_le_level
  have h_mem_1734 : 1 ≤ N := by exact_mod_cast hN1
  have h_loc_17465 : (N : ℝ) ≤ sc.T := hF.period_index_le_exp.trans (by
    calc sc.T ^ (1 / 10 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have h_le_5071 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨α₀⟩
  set M : ℝ := ((Fintype.card σ * N : ℕ) : ℝ) with h_arg_5284
  have h_loc_10337 : M = (Fintype.card σ : ℝ) * N := by rw [h_arg_5284]; push_cast; ring
  have hM1 : (1 : ℝ) ≤ M := by rw [h_loc_10337]; nlinarith
  have hNM : (N : ℝ) ≤ M := by rw [h_loc_10337]; nlinarith
  have h_mem_1466 : (A.card : ℝ) * N ≤ M := by
    rw [h_loc_10337]
    have : (A.card : ℝ) ≤ Fintype.card σ := by exact_mod_cast Finset.card_le_univ A
    nlinarith
  have h_loc_3903 : Real.log sc.T ≤ z := by
    have h_loc_5753 : (1 : ℝ) ≤ Ω α₀ := by
      have eva_108 : Ω α₀ ≠ 0 := fun h => by
        have hd := hF.omega_dvd_modulus α₀
        rw [h, zero_dvd_iff] at hd
        exact NeZero.ne (q α₀) hd
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr eva_108
    have h_loc_2425 : sc.T ≤ q α₀ := calc
      sc.T = sc.T ^ 1 := (pow_one _).symm
      _ ≤ sc.T ^ c' := pow_le_pow_right₀ (by linarith) (by omega)
      _ = sc.T ^ c' * 1 := (mul_one _).symm
      _ ≤ sc.T ^ c' * Ω α₀ := by gcongr
      _ ≤ q α₀ := hF.pow_mul_weight_le α₀
    exact (Real.log_le_log (by linarith) h_loc_2425).trans (hF.measure_eq_1 α₀)
  have h_mem_158 : z ≤ S := hM.valuation_bound_of_transcendental_ratio
  have h_le_6197 : (100 : ℝ) ≤ z := hM.one_le_z
  have hnz : (sc.n : ℝ) ≤ z := hM.scale_error_le_fourth_pow
  have h_le_3087 : Real.exp (g.K * g.η) ≤ 2 := hM.exp_le_pow_mul_exp
  have h_lt_468 : g.η ≤ (z ^ 3)⁻¹ := hM.scale_eq_4
  set L : ℕ := ⌈S ^ 7⌉₊ with h_loc_21268
  have coefficient_norm_4 : S ^ 7 ≤ L := Nat.le_ceil _
  have h_le_1860 : (1 : ℝ) ≤ S ^ 7 := one_le_pow₀ hS1
  have hL2 : (L : ℝ) ≤ 2 * S ^ 7 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 7 by positivity)
    linarith
  have matrix_polynomial_data_1 : S ^ 6 ≤ (L : ℝ) := (pow_le_pow_right₀ hS1 (by norm_num)).trans coefficient_norm_4
  have h_mem_1849 : (1 : ℝ) ≤ L := h_le_1860.trans coefficient_norm_4
  have h_loc_11313 : (0 : ℝ) < L := by linarith
  have h_le_2752 : 1 ≤ L := by exact_mod_cast h_mem_1849
  obtain ⟨sc', hn', hT', hY', first_period_eq, hMN, h_mem_1601, h_loc_19040⟩ := blo_104 c' (by omega) w sc g S z hM σ N a q Ω hF J L coefficient_norm_4 hL2
  set t := ultrascale_ball_weight sc g with h_arg_10601
  have exc_101 : 0 ≤ t := by
    simp only [h_arg_10601, ultrascale_ball_weight]
    have := g.beta_condition
    positivity
  have height_pair_one : t ≤ 2 * z * g.β := by
    simp only [h_arg_10601, ultrascale_ball_weight]
    have := g.beta_condition
    calc (sc.n : ℝ) * g.β * Real.exp (g.K * g.η) ≤ z * g.β * 2 := by gcongr
      _ = 2 * z * g.β := by ring
  have hθ : ∀ l : Fin L, (0 : ℝ) ≤ (((l : ℕ) : ℝ) + 1) / L := fun l => by positivity
  have h_loc_9611 : ∀ (l : Fin L) α, nonnegative_function_family_bound sc.n (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).concatenate_intervals ∧
      g.is_ball_bound (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).concatenate_intervals ∧
      ∀ m μ, (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).concatenate_intervals m μ ≤ 1 :=
    fun l α => rank_one_weights_le_one (J α).concatenate_intervals (hF.tiles α) (hθ l)
  have hqc : ∀ k : ℕ, k ≤ c' → ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤ q α := by
    intro k hk α
    have h_mem_2083 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
    have ten_101 : (g.β * sc.T) ^ k ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_mem_2083 hk
    rcases le_or_gt 0 (sc.Y ^ sc.n) with h_mem_1528 | h_mem_1528
    · exact le_trans (mul_le_mul_of_nonneg_left ten_101 h_mem_1528) (hF.one_le_place_scale α)
    · have : sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h_mem_1528.le (by positivity)
      exact this.trans (Nat.cast_nonneg _)
  have h_finite_128 : ∀ l : Fin L,
      Frame c' sc' g S z N (fun α => (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).concatenate_intervals) q Ω :=
    fun l => ⟨hF.card_le, hF.eight_le_level, by rw [hT']; exact hF.period_index_le_exp, fun α => (h_loc_9611 l α).2.1,
      by rw [hY', hn', hT']; exact hF.one_le_place_scale, hF.measure_eq_1, hF.omega_dvd_modulus, by rw [hT']; exact hF.pow_mul_weight_le,
      by rw [hT']; exact hF.omega_mul_upsilon_le_exp⟩
  have htd : ultrascale_ball_weight sc' g = t := by simp only [h_arg_10601, ultrascale_ball_weight, hn']
  have h_loc_14481 : ∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc'.T := by rw [hT']; exact hPs
  let ν : DenseRationalPlaceSystem.LocalDivisorSpaces w.A := ⟨Ps, fun P => (w.A.pl P).exists_fixed_tripotent_of_idempotent (w.line_estimate_of_local_max N t Ω P A X),
    fun P => ((w.A.pl P).filtration_projection_properties (w.line_estimate_of_local_max N t Ω P A X) (w.line_estimate_of_local_max N t Ω P A X)).2.1⟩
  have hbs : ∀ y : w.A.M.F, polynomial_sum_bound ν y = ∑ P ∈ Ps, Real.log P * w.prime_pairing P y (w.line_estimate_of_local_max N t Ω P A X) :=
    fun y => rfl
  set h_loc_8873 := ∑ P ∈ Ps, Real.log P with h_arg_2001
  have h_loc_20603 : ∀ l : Fin L, -(2 * M * g.β * S ^ h_arg_6443) - h_loc_8873 * M * g.β / S ^ 4 ≤
      polynomial_sum_bound ν (w.invariant_pair_value N (fun α => h_mem_1601 α l) X) -
        h_loc_8873 * (N * ∑ α ∈ A, (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).rank_one_radius) := by
    intro l
    have h := hG c' (by omega) w hiso sc' g S z first_period_eq σ N
      (fun α => rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)) q Ω (h_finite_128 l) (fun α i => rfl)
      (fun α i => by rw [hn']; exact rank_one_index_le _ _ _ _ _) (fun α => h_mem_1601 α l) A Ps h_loc_14481 X hX
    rw [htd] at h
    have e : ∑ P ∈ Ps, Real.log P * (w.prime_pairing P (w.invariant_pair_value N (fun α => h_mem_1601 α l) X) (w.line_estimate_of_local_max N t Ω P A X) -
        N * ∑ α ∈ A, (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).rank_one_radius) =
        polynomial_sum_bound ν (w.invariant_pair_value N (fun α => h_mem_1601 α l) X) -
          h_loc_8873 * (N * ∑ α ∈ A, (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).rank_one_radius) := by
      rw [hbs, h_arg_2001, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun P _ => by ring
    linarith
  have h_loc_19563 : ∀ l : Fin L, w.WeightedFiberEstimate (w.invariant_pair_value N (fun α => h_mem_1601 α l) X) (2 * N * S ^ h_arg_10760)
      (2 * N * g.β * S ^ h_arg_10760) (2 * Real.sqrt N * (S ^ 10)⁻¹) := by
    intro l
    exact h_le_1955 w sc' g S z hMN σ hF.card_le _ (fun α => (h_loc_9611 l α).2.1) q
      (by rw [hY', hn', hT']; exact hqc cN (by omega)) hF.measure_eq_1 (fun α => h_mem_1601 α l) N h_mem_1734
      (by rw [hT']; exact h_loc_17465) X hX
  have h_loc_8439 : (0 : ℝ) < z := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_ne_zero_1056 : (0 : ℝ) < g.β := g.beta_condition
  have h_loc_3318 : ∀ P ∈ Ps, (w.line_estimate_of_local_max N t Ω P A X).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
      isi_100 (w.line_estimate_of_local_max N t Ω P A X) ≤ 4 * S ^ 2 * g.β * Real.sqrt M := by
    intro P hP
    obtain ⟨h0, h1⟩ := line_estimate_of_log_bound w N exc_101 Ω P A X hX hF.measure_eq_1
    refine ⟨h0, h1.trans ?_⟩
    have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
    have h_le_110 : Real.log P ≤ z := (Real.log_le_log (by linarith) (hPs P hP).2).trans h_loc_3903
    have combine_arithmetic_bounds : (N : ℝ) * A.card * (Real.log P + z) ≤ M * (2 * S) := by
      have h2 : Real.log P + z ≤ 2 * S := by linarith
      have h3 : 0 ≤ Real.log P + z := by linarith [h_le_5078 P]
      calc (N : ℝ) * A.card * (Real.log P + z) = (A.card * N) * (Real.log P + z) := by ring
        _ ≤ M * (2 * S) := mul_le_mul h_mem_1466 h2 h3 (by linarith)
    have det_eq_weight_two_minor : Real.sqrt (2 * S) ≤ 2 * S := by
      calc Real.sqrt (2 * S) ≤ Real.sqrt ((2 * S) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 * S := Real.sqrt_sq (by linarith)
    calc t * Real.sqrt (N * A.card * (Real.log P + z)) ≤ (2 * z * g.β) * Real.sqrt (M * (2 * S)) :=
          mul_le_mul height_pair_one (Real.sqrt_le_sqrt combine_arithmetic_bounds) (Real.sqrt_nonneg _) (by positivity)
      _ = (2 * z * g.β) * (Real.sqrt M * Real.sqrt (2 * S)) := by rw [Real.sqrt_mul (by linarith)]
      _ ≤ (2 * S * g.β) * (Real.sqrt M * (2 * S)) :=
          mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_left det_eq_weight_two_minor (Real.sqrt_nonneg _))
            (by positivity) (by positivity)
      _ = 4 * S ^ 2 * g.β * Real.sqrt M := by ring
  have hlo_166 : local_divisor_measure ν ≤ h_loc_8873 * (4 * S ^ 2 * g.β * Real.sqrt M) := by
    have polynomial_criterion_of_level_bounds : local_divisor_measure ν = ∑ P ∈ Ps, Real.log P * dist ((w.A.pl P).exists_fixed_tripotent_of_idempotent (w.line_estimate_of_local_max N t Ω P A X)) ProjectiveKobayashiChain.o := by
      simp only [local_divisor_measure, ν]
    rw [polynomial_criterion_of_level_bounds, h_arg_2001, Finset.sum_mul]
    refine Finset.sum_le_sum fun P hP => ?_
    have hd : dist ((w.A.pl P).exists_fixed_tripotent_of_idempotent (w.line_estimate_of_local_max N t Ω P A X)) ProjectiveKobayashiChain.o = isi_100 (w.line_estimate_of_local_max N t Ω P A X) := by
      rw [(w.A.pl P).dist_basepoint_eq_filtration_value, maximal_ideal_map_fixed (h_loc_3318 P hP).1]
    rw [hd]
    exact mul_le_mul_of_nonneg_left (h_loc_3318 P hP).2 (h_le_5078 P)
  have h_ne_zero_1158 : 0 ≤ local_divisor_measure ν := local_divisor_weight_nonneg ν
  have prime_bound_le : (0 : ℝ) < (S ^ 10)⁻¹ := by positivity
  have hδ1 : (S ^ 10)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have hR1 : (1 : ℝ) ≤ 2 * N * S ^ h_arg_10760 := by
    have h1 : (1 : ℝ) ≤ N * S ^ h_arg_10760 := one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ hS1)
    linarith
  have hsplit := weighted_fiber_finset_bound w (Finset.univ : Finset (Fin L)) (N := L) (by simp)
    (fun l => w.invariant_pair_value N (fun α => h_mem_1601 α l) X) (fun l _ => invariant_pair_component_zero w N _ X hX)
    (fun _ => 2 * N * g.β * S ^ h_arg_10760) (fun _ => 2 * Real.sqrt N * (S ^ 10)⁻¹) (fun l _ => h_loc_19563 l)
    prime_bound_le hδ1 hR1 ν
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsplit
  obtain ⟨Y', h_arg_11979⟩ : ∃ Y', Y' = prime_power_fiber_scaling_finset_sum Finset.univ fun l : Fin L => (L : ℝ≥0)⁻¹ • w.invariant_pair_value N (fun α => h_mem_1601 α l) X :=
    ⟨_, rfl⟩
  obtain ⟨map_polynomial_family_comp, h_arg_7209⟩ : ∃ map_polynomial_family_comp, map_polynomial_family_comp = polynomial_sum_bound ν (prime_power_fiber_scaling_finset_sum Finset.univ fun l : Fin L => w.invariant_pair_value N (fun α => h_mem_1601 α l) X) :=
    ⟨_, rfl⟩
  have h_loc_12165 : polynomial_sum_bound ν Y' = (L : ℝ)⁻¹ * map_polynomial_family_comp := by
    have h_loc_22130 : Y' = (L : ℝ≥0)⁻¹ • prime_power_fiber_scaling_finset_sum Finset.univ (fun l : Fin L => w.invariant_pair_value N (fun α => h_mem_1601 α l) X) := by
      rw [h_arg_11979]; exact (com_125.smul_finset_sum_character _ _ _).symm
    rw [h_loc_22130, h_arg_7209, hbs, hbs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    have h := (w.A.pl P).bound_smul ((L : ℝ≥0)⁻¹) 0
      (prime_power_fiber_scaling_finset_sum Finset.univ (fun l : Fin L => w.invariant_pair_value N (fun α => h_mem_1601 α l) X)) ((w.A.pl P).exists_fixed_tripotent_of_idempotent (w.line_estimate_of_local_max N t Ω P A X))
    rw [Mri_100.scalar_action_zero] at h
    simp only [FlatUltrafilterModel.prime_pairing]
    rw [h]
    push_cast
    ring
  have h_loc_19757 : (w.invariant_pair_value N J X).mul_volume_ball_le_lintegral_of_circle_average = 0 := invariant_pair_component_zero w N J X hX
  have h_loc_22842 : Y'.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [h_arg_11979]; exact projection_sum_smul_eq_zero w _ _ _ (fun l _ => invariant_pair_component_zero w N _ X hX)
  have hlip : polynomial_sum_bound ν Y' - polynomial_sum_bound ν (w.invariant_pair_value N J X) ≤ dist (w.invariant_pair_value N J X) Y' * local_divisor_measure ν := by
    rw [hbs, hbs, ← Finset.sum_sub_distrib]
    show _ ≤ _ * ∑ P ∈ Ps, Real.log P * dist ((w.A.pl P).exists_fixed_tripotent_of_idempotent (w.line_estimate_of_local_max N t Ω P A X)) ProjectiveKobayashiChain.o
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun P _ => ?_
    have h := coordinate_dist_bound (w.A.pl P) h_loc_19757 h_loc_22842 (ν.compact_chart_density_gluing P)
    have h' := (abs_le.mp h).1
    simp only [FlatUltrafilterModel.prime_pairing]
    have hl := h_le_5078 P
    calc Real.log P * (w.A.pl P).b Y' ((w.A.pl P).exists_fixed_tripotent_of_idempotent (w.line_estimate_of_local_max N t Ω P A X)) -
          Real.log P * (w.A.pl P).b (w.invariant_pair_value N J X) ((w.A.pl P).exists_fixed_tripotent_of_idempotent (w.line_estimate_of_local_max N t Ω P A X)) =
          Real.log P * ((w.A.pl P).b Y' ((w.A.pl P).exists_fixed_tripotent_of_idempotent (w.line_estimate_of_local_max N t Ω P A X)) -
            (w.A.pl P).b (w.invariant_pair_value N J X) ((w.A.pl P).exists_fixed_tripotent_of_idempotent (w.line_estimate_of_local_max N t Ω P A X))) := by ring
      _ ≤ Real.log P * (dist (w.invariant_pair_value N J X) Y' * dist ((w.A.pl P).exists_fixed_tripotent_of_idempotent (w.line_estimate_of_local_max N t Ω P A X)) ProjectiveKobayashiChain.o) :=
          mul_le_mul_of_nonneg_left (by rw [← neg_sub]; exact neg_le.mpr h') hl
      _ = dist (w.invariant_pair_value N J X) Y' * (Real.log P * dist ((w.A.pl P).exists_fixed_tripotent_of_idempotent (w.line_estimate_of_local_max N t Ω P A X)) ProjectiveKobayashiChain.o) := by ring
  have hnr : dist (w.invariant_pair_value N J X) Y' ≤ Real.sqrt M / S ^ 6 := by
    have := h_loc_19040 X hX
    rw [← h_arg_11979] at this
    rw [h_loc_10337]
    exact this
  have hlt_103 : 0 ≤ g.η := g.inv_sq_pos.le
  have h_le_3447 : 0 ≤ 1 - g.η := by linarith [g.scale_eq_4]
  have h_loc_1940 : 0 ≤ Real.exp (g.K * g.η) - 1 := by
    have h1 := Real.add_one_le_exp (g.K * g.η)
    have h2 : 0 ≤ (g.K : ℝ) * g.η := mul_nonneg (Nat.cast_nonneg _) hlt_103
    linarith
  have h_loc_4271 : ∀ α, (L : ℝ) * (family_mass sc.n (a α) - g.β / z ^ 2 - 2 * z * g.β / S ^ 6) ≤
      ∑ l : Fin L, (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).rank_one_radius := by
    intro α
    have hd := rank_one_weight_mass_estimate (g := g) (J α).concatenate_intervals (hF.tiles α) (J α).le_one h_le_2752
    have exists_normalized_moment_derivative := family_mass_le_exp_sub_one (g := g) (J α).concatenate_intervals (hF.tiles α) (J α).le_one
    rw [← Fin.sum_univ_eq_sum_range
      (fun l : ℕ => family_mass sc.n (rank_one_bounds_of_weights g sc.n (a α) (((l : ℝ) + 1) / L)).concatenate_intervals) L] at hd
    have hfg : (1 - g.η) * ∑ l : Fin L, family_mass sc.n (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).concatenate_intervals ≤
        ∑ l : Fin L, (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).rank_one_radius := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => ValuativeRankOneBounds.family_mass_lower_bound _ _
    have h_le_2881 : 0 ≤ g.β * Real.exp (g.K * g.η) := mul_nonneg h_ne_zero_1056.le (Real.exp_pos _).le
    have hε : (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) / L ≤ 2 * z * g.β / S ^ 6 := by
      rw [div_le_div_iff₀ h_loc_11313 (pow_pos hS0 6)]
      have h1 : (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) ≤ z * (g.β * 2) :=
        mul_le_mul hnz (mul_le_mul_of_nonneg_left h_le_3087 h_ne_zero_1056.le) h_le_2881 h_loc_8439.le
      calc (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) * S ^ 6 ≤ z * (g.β * 2) * S ^ 6 :=
            mul_le_mul_of_nonneg_right h1 (pow_pos hS0 6).le
        _ ≤ z * (g.β * 2) * L := mul_le_mul_of_nonneg_left matrix_polynomial_data_1 (mul_nonneg h_loc_8439.le (by linarith))
        _ = 2 * z * g.β * L := by ring
    have h_le_3096 : family_mass sc.n (a α) ≤ z * g.β := by
      have h1 : (sc.n : ℝ) * (g.β * (Real.exp (g.K * g.η) - 1)) ≤ z * (g.β * 1) :=
        mul_le_mul hnz (mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_1056.le) (mul_nonneg h_ne_zero_1056.le h_loc_1940) h_loc_8439.le
      linarith
    have h_loc_7175 : g.η * family_mass sc.n (a α) ≤ g.β / z ^ 2 := by
      calc g.η * family_mass sc.n (a α) ≤ g.η * (z * g.β) := mul_le_mul_of_nonneg_left h_le_3096 hlt_103
        _ ≤ (z ^ 3)⁻¹ * (z * g.β) := mul_le_mul_of_nonneg_right h_lt_468 (mul_nonneg h_loc_8439.le h_ne_zero_1056.le)
        _ = g.β / z ^ 2 := by field_simp
    have hε0 : 0 ≤ (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) / L :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) h_le_2881) h_loc_11313.le
    set s := ∑ l : Fin L, family_mass sc.n (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).concatenate_intervals with hs
    set D := family_mass sc.n (a α) with hD
    set ε := (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) / L with h_arg_3884
    have h_le_610 : (L : ℝ) * (D - ε) ≤ s := by
      have h1 := mul_le_mul_of_nonneg_left hd h_loc_11313.le
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ h_loc_11313.ne', one_mul] at h1
      linarith
    have h2 : (1 - g.η) * ((L : ℝ) * (D - ε)) ≤ (1 - g.η) * s := mul_le_mul_of_nonneg_left h_le_610 h_le_3447
    have h4 : (L : ℝ) * (g.η * D) ≤ L * (g.β / z ^ 2) := mul_le_mul_of_nonneg_left h_loc_7175 h_loc_11313.le
    have h5 : (L : ℝ) * ε ≤ L * (2 * z * g.β / S ^ 6) := mul_le_mul_of_nonneg_left hε h_loc_11313.le
    have abv_100 : 0 ≤ (L : ℝ) * (g.η * ε) := mul_nonneg h_loc_11313.le (mul_nonneg hlt_103 hε0)
    linarith
  have h_loc_14233 : ∑ l : Fin L, h_loc_8873 * (N * ∑ α ∈ A, (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).rank_one_radius) -
      L * (2 * M * g.β * S ^ h_arg_6443 + h_loc_8873 * M * g.β / S ^ 4) ≤ ∑ l : Fin L, polynomial_sum_bound ν (w.invariant_pair_value N (fun α => h_mem_1601 α l) X) := by
    have h := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin L))) => h_loc_20603 l
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    linarith
  have hswap : ∑ l : Fin L, h_loc_8873 * (N * ∑ α ∈ A, (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).rank_one_radius) =
      h_loc_8873 * (N * ∑ α ∈ A, ∑ l : Fin L, (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).rank_one_radius) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  rw [hswap] at h_loc_14233
  have hA : (L : ℝ) * ∑ α ∈ A, (family_mass sc.n (a α) - g.β / z ^ 2) - L * (A.card * (2 * z * g.β / S ^ 6)) ≤
      ∑ α ∈ A, ∑ l : Fin L, (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).rank_one_radius := by
    have h := Finset.sum_le_sum fun α (_ : α ∈ A) => h_loc_4271 α
    have e : ∑ α ∈ A, (L : ℝ) * (family_mass sc.n (a α) - g.β / z ^ 2 - 2 * z * g.β / S ^ 6) =
        L * ∑ α ∈ A, (family_mass sc.n (a α) - g.β / z ^ 2) - L * (A.card * (2 * z * g.β / S ^ 6)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have h_loc_13869 : 0 ≤ h_loc_8873 * N := mul_nonneg h_le_360 (Nat.cast_nonneg N)
  have h_loc_9097 := mul_le_mul_of_nonneg_left hA h_loc_13869
  have h_le_1032 : h_loc_8873 * N * (A.card * (2 * z * g.β / S ^ 6)) ≤ 2 * (h_loc_8873 * M * g.β / S ^ 5) := by
    calc h_loc_8873 * N * (A.card * (2 * z * g.β / S ^ 6)) = h_loc_8873 * (A.card * N) * (2 * z * g.β / S ^ 6) := by ring
      _ ≤ h_loc_8873 * M * (2 * S * g.β / S ^ 6) := by gcongr
      _ = 2 * (h_loc_8873 * M * g.β / S ^ 5) := by field_simp; try ring
  have h_loc_9319 := mul_le_mul_of_nonneg_left h_le_1032 h_loc_11313.le
  have h_le_2035 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (by linarith)
  have h_le_4820 : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM1
  have h_le_6327 : Real.sqrt N ≤ Real.sqrt M := Real.sqrt_le_sqrt hNM
  have hdt : dist (w.invariant_pair_value N J X) Y' * local_divisor_measure ν ≤ 4 * (h_loc_8873 * M * g.β / S ^ 4) := by
    calc dist (w.invariant_pair_value N J X) Y' * local_divisor_measure ν ≤ (Real.sqrt M / S ^ 6) * (h_loc_8873 * (4 * S ^ 2 * g.β * Real.sqrt M)) :=
          mul_le_mul hnr hlo_166 h_ne_zero_1158 (by positivity)
      _ = 4 * (h_loc_8873 * (Real.sqrt M * Real.sqrt M) * g.β / S ^ 4) := by field_simp; try ring
      _ = 4 * (h_loc_8873 * M * g.β / S ^ 4) := by rw [h_le_2035]
  have h_le_1962 : 2 * (L * (2 * Real.sqrt N * (S ^ 10)⁻¹) + 4 * L * (S ^ 10)⁻¹) * local_divisor_measure ν ≤
      L * (48 * (h_loc_8873 * M * g.β / S ^ 8)) := by
    have hk : 2 * Real.sqrt N + 4 ≤ 6 * Real.sqrt M := by linarith
    have hpre : 0 ≤ 2 * (L : ℝ) * (S ^ 10)⁻¹ := by positivity
    calc 2 * (L * (2 * Real.sqrt N * (S ^ 10)⁻¹) + 4 * L * (S ^ 10)⁻¹) * local_divisor_measure ν =
          (2 * L * (S ^ 10)⁻¹) * (2 * Real.sqrt N + 4) * local_divisor_measure ν := by ring
      _ ≤ (2 * L * (S ^ 10)⁻¹) * (6 * Real.sqrt M) * (h_loc_8873 * (4 * S ^ 2 * g.β * Real.sqrt M)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk hpre) hlo_166 h_ne_zero_1158 (by positivity)
      _ = L * (48 * (h_loc_8873 * (Real.sqrt M * Real.sqrt M) * g.β / S ^ 8)) := by field_simp; try ring
      _ = L * (48 * (h_loc_8873 * M * g.β / S ^ 8)) := by rw [h_le_2035]
  have h_loc_1826 := mul_le_mul_of_nonneg_left (log_size_power_bound h_arg_10760 h_loc_2220 hN1 h_loc_17465 h_loc_3903 h_mem_158 h_mem_1849 hL2) h_loc_11313.le
  have h_ne_zero_1086 : (L : ℝ) * polynomial_sum_bound ν Y' = map_polynomial_family_comp := by rw [h_loc_12165, ← mul_assoc, mul_inv_cancel₀ h_loc_11313.ne', one_mul]
  rw [← h_arg_7209] at hsplit
  have h_loc_24501 := absorb_polynomial_terms h_arg_6443 h_arg_10760 h_loc_2220 (Nat.cast_nonneg N) hNM h_le_1699
  have h_le_6141 := sum_inverse_power_errors (Λ := h_loc_8873) (M := M) (β := g.β) h_loc_2220 (by positivity)
  have h_mem_416 : ∑ P ∈ Ps, Real.log P * (w.prime_pairing P (w.invariant_pair_value N J X) (w.line_estimate_of_local_max N t Ω P A X) -
      N * ∑ α ∈ A, (family_mass sc.n (a α) - g.β / z ^ 2)) =
      polynomial_sum_bound ν (w.invariant_pair_value N J X) - h_loc_8873 * (N * ∑ α ∈ A, (family_mass sc.n (a α) - g.β / z ^ 2)) := by
    rw [hbs, h_arg_2001, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun P _ => by ring
  rw [h_mem_416]
  have h_loc_12473 := mul_le_mul_of_nonneg_left (hlip.trans hdt) h_loc_11313.le
  have h_loc_19016 := mul_le_mul_of_nonneg_left (add_le_add h_loc_24501 h_le_6141) h_loc_11313.le
  have key : (L : ℝ) * (-(2 * M * g.β * S ^ (h_arg_6443 + 2 * h_arg_10760 + 33)) - h_loc_8873 * M * g.β / S ^ 3) ≤
      L * (polynomial_sum_bound ν (w.invariant_pair_value N J X) - h_loc_8873 * (N * ∑ α ∈ A, (family_mass sc.n (a α) - g.β / z ^ 2))) := by
    linarith
  exact le_of_mul_le_mul_left key h_loc_11313

end ExtendedRiemannHypothesis_1

end
