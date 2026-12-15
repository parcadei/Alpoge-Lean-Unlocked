module

public import P.RightEndpointMemLogBall_M56721
public import P.IntegrableOnProfileProduct_M97274
public import P.ParameterFiberSumIdentity_M53766
public import P.FiniteWeightedFiberBound_M01786
public import P.FiniteBallConditionOfLe_M17259
import P.DisjointOfIndexNe_M04793
import P.UniformizationCoord_M01095

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueIntegral

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

private theorem right_endpoint_mem_log_interval (g : FiniteSetWithZeroAndFinset) (i : ℕ) : g.β * Real.exp ((i + 1) * g.η) ∈ g.tendsto_centered_value_log i := by
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc, le_refl, and_true]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right (by linarith) g.inv_sq_pos)) g.beta_condition

private theorem step_profile_eq_sum_indicators {g : FiniteSetWithZeroAndFinset} {a : ℕ → ℝ → ℝ≥0} (ht : g.is_ball_bound a) (m : ℕ) :
    a m = fun μ => ∑ i ∈ Finset.range g.K,
      (g.tendsto_centered_value_log i).indicator (fun _ => a m (g.β * Real.exp ((i + 1) * g.η))) μ := by
  funext μ
  by_cases h : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem hμ]
      exact ht.1 m i hi μ hμ _ (right_endpoint_mem_log_interval g i)
    · intro j _ hji
      exact Set.indicator_of_notMem (Set.disjoint_left.1 (FiniteSetWithZeroAndFinset.disjoint_of_index_ne g (Ne.symm hji)) hμ) _
    · intro hi'
      exact absurd (Finset.mem_range.2 hi) hi'
  · push_neg at h
    rw [ht.2 m μ h]
    exact (Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (h i (Finset.mem_range.1 hi)) _).symm

private theorem measurable_of_ball_bound {g : FiniteSetWithZeroAndFinset} {a : ℕ → ℝ → ℝ≥0} (ht : g.is_ball_bound a) (m : ℕ) :
    Measurable (a m) := by
  rw [step_profile_eq_sum_indicators ht m]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator measurableSet_Ioc

private theorem ball_bound_weighted_sum {g : FiniteSetWithZeroAndFinset} {ι : Type} (s : Finset ι) (c : ι → ℝ≥0) {b : ι → ℕ → ℝ → ℝ≥0}
    (ht : ∀ i, g.is_ball_bound (b i)) : g.is_ball_bound (fun m μ => ∑ i ∈ s, c i * b i m μ) := by
  constructor
  · intro m j hj μ hμ μ' hμ'
    exact Finset.sum_congr rfl fun i _ => by rw [(ht i).1 m j hj μ hμ μ' hμ']
  · intro m μ hμ
    exact Finset.sum_eq_zero fun i _ => by rw [(ht i).2 m μ hμ, mul_zero]

set_option maxHeartbeats 800000 in
theorem weight_projector_estimate (hH : galois_field_measure_condition) : ∀ c₀ h_loc_21981 : ℕ, ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' →
    ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (S z : ℝ), AdjointInvariantProjector c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ) [∀ α, NeZero (q α)],
      Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (L : ℕ), S ^ 7 ≤ L → (L : ℝ) ≤ 2 * S ^ 7 →
    ∃ sc' : RationalUltrascale, sc'.n = sc.n ∧ sc'.T = sc.T ∧ sc'.Y = sc.Y ∧ AdjointInvariantProjector c₀ sc' g S z ∧ AdjointInvariantProjector h_loc_21981 sc' g S z ∧
      ∃ h_mem_1601 : ∀ α (l : Fin L), w.InvariantPairApproximation sc' (q α) (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).concatenate_intervals,
      ∀ X : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1), siegel_uniformization_1 (fun ω k => X k ω) →
        dist (w.invariant_pair_value N J X) (prime_power_fiber_scaling_finset_sum Finset.univ fun l : Fin L => (L : ℝ≥0)⁻¹ • w.invariant_pair_value N (fun α => h_mem_1601 α l) X) ≤
          Real.sqrt (Fintype.card σ * N) / S ^ 6 := by
  obtain ⟨cF, h_loc_23296⟩ := exists_measure_approximation_exponent hH
  intro c₀ h_loc_21981
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = c₀ + h_loc_21981 + 4 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = r * cF := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = c₀ + h_loc_21981 + u + 1 := ⟨_, rfl⟩
  refine ⟨20 * (k + 2 * r + 3) + u + 30, ?_⟩
  intro c' hc' w sc g S z hM σ _ _ N a q Ω _ h_le_5518 J L coefficient_norm_4 hL2
  obtain ⟨⟨⟨h_loc_6344, h_mem_1684⟩, hW⟩, h_le_6197, h_mem_158, hST, hnz, h_loc_25213, h_loc_20812, parabolic_lie_automorphism_exp_of_nilpotent_ad, hη, hco_100⟩ := hM
  obtain ⟨h_loc_22224, h_arg_7854, h_arg_11372, h_le_1835, h_le_3920, h_arg_2113, h_arg_3340, hWY⟩ := id hW
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_le_3897 : ∀ j, j ≤ c' → S ^ j ≤ sc.T := fun j hj => (pow_le_pow_right₀ hS1 hj).trans hST
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have matrix_submodule_eq : (10 : ℝ) ^ 6 ≤ sc.T := by
    have h := h_le_3897 3 (by omega)
    have h' : (100 : ℝ) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    norm_num at h' ⊢
    linarith
  have hβ : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans h_arg_11372
  have h_ne_zero_1056 : (0 : ℝ) ≤ g.β := by linarith
  have hX1 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ pol_110
  have h_loc_24386 : (0 : ℝ) < g.β * sc.T := by linarith
  have h_le_169 : ∀ j : ℕ, sc.T ^ j ≤ (g.β * sc.T) ^ j := fun j =>
    pow_le_pow_left₀ adj_101.le (le_mul_of_one_le_left adj_101.le hβ) j
  have h_le_196 : g.β * sc.T ^ r ≤ (g.β * sc.T) ^ r := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by omega)) (pow_nonneg adj_101.le r)
  have h_loc_20584 : (g.β * sc.T ^ r) ^ cF ≤ (g.β * sc.T) ^ u := by
    rw [hu, pow_mul]
    exact pow_le_pow_left₀ (mul_nonneg h_ne_zero_1056 (pow_nonneg adj_101.le r)) h_le_196 cF
  have h_loc_23 : (sc.T ^ r) ^ cF ≤ sc.T ^ c' := by
    rw [← pow_mul, ← hu]
    exact pow_le_pow_right₀ pol_110 (by omega)
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
  have h_le_1176 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.seven_le_mem P hP
  have h_le_6472 : sc.lo ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).1.trans (sc.exists_computable_growth_exponent P hP).2
  have h_le_6454 : (1 : ℝ) ≤ sc.Y := le_trans (by norm_num) (h_le_1176.trans (sc.exists_computable_growth_exponent P hP).2)
  have h_loc_3706 : Real.log sc.Y ≤ sc.T := by
    have h0 := Real.log_nonneg h_le_6454
    have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_parameter
    nlinarith [sc.log_bound_eq]
  have h_loc_14727 : (1 : ℝ) ≤ L := le_trans (one_le_pow₀ hS1) coefficient_norm_4
  have h_lt_325 : (0 : ℝ) < L := by linarith
  have h_le_7056 : 1 ≤ L := by exact_mod_cast h_loc_14727
  have h_ne_zero_522 : (L : ℝ) ≤ sc.T := by
    refine hL2.trans (le_trans ?_ (h_le_3897 8 (by omega)))
    calc 2 * S ^ 7 ≤ S * S ^ 7 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hS0.le 7)
      _ = S ^ 8 := by ring
  have h_loc_11483 : (L : ℝ≥0) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 h_le_7056)
  have hee : sc.e ≤ (sc.T ^ r)⁻¹ := h_loc_6344.trans (inv_anti₀ (pow_pos adj_101 r) (pow_le_pow_right₀ pol_110 (by omega)))
  have h_le_20 : sc.T ≤ (g.β * sc.T) ^ k :=
    (le_mul_of_one_le_left adj_101.le hβ).trans (le_self_pow₀ hX1 (by omega))
  have h_le_4504 : (sc.T ^ r)⁻¹ ≤ 1 / sc.T := by
    rw [one_div]
    exact inv_anti₀ adj_101 (le_self_pow₀ pol_110 (by omega))
  have hτ' : sc.τ ≤ ((sc.T ^ r)⁻¹ / sc.T) ^ 4 :=
    sc.tau_eq_1.trans (pow_le_pow_left₀ (div_nonneg sc.ramification_index_pos.le adj_101.le) (div_le_div_of_nonneg_right hee adj_101.le) 4)
  have h_loc_20888 : ((g.β * sc.T) ^ k / (sc.T ^ r)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc ((g.β * sc.T) ^ k * sc.T ^ r) ^ 20 ≤ ((g.β * sc.T) ^ k * (g.β * sc.T) ^ r) ^ 20 :=
          pow_le_pow_left₀ (mul_nonneg (pow_nonneg h_loc_24386.le k) (pow_nonneg adj_101.le r))
            (mul_le_mul_of_nonneg_left (h_le_169 r) (pow_nonneg h_loc_24386.le k)) 20
      _ = (g.β * sc.T) ^ (20 * (k + r)) := by ring
      _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hX1 (by omega)
      _ ≤ sc.ω.Λ := h_le_3920
  let sc' : RationalUltrascale :=
    { ω := sc.ω, n := sc.n, T := sc.T, e := (sc.T ^ r)⁻¹, τ := sc.τ, G := (g.β * sc.T) ^ k, lo := sc.lo,
      Y := sc.Y, exists_computable_growth_exponent := sc.exists_computable_growth_exponent, one_le_parameter := sc.one_le_parameter, log_bound_eq := sc.log_bound_eq, hundred_le_thirtieth_power := sc.hundred_le_thirtieth_power,
      cubic_splitting_bound := h_le_20, ramification_index_pos := inv_pos.2 (pow_pos adj_101 r), linear_count_le_log_cube := h_le_4504, tau_pos := sc.tau_pos, tau_eq_1 := hτ',
      bound_trans_eq := h_loc_20888 }
  have h_loc_4049 : ∀ j, j ≤ c₀ + h_loc_21981 → AdjointInvariantProjector j sc' g S z := fun j hj =>
    { log_terms_le_fractional_powers := ⟨⟨inv_anti₀ (pow_pos adj_101 j) (pow_le_pow_right₀ pol_110 (by omega)), h_mem_1684⟩,
        (AdmissibleScale.finite_ball_condition_of_le hW pol_110 (by omega) : AdmissibleScale j sc g sc.T)⟩
      one_le_z := h_le_6197, valuation_bound_of_transcendental_ratio := h_mem_158, pow_le_scale_1 := (pow_le_pow_right₀ hS1 (by omega)).trans hST, scale_error_le_fourth_pow := hnz,
      log_bound_eq := h_loc_25213, filtration_mono := h_loc_20812, exp_le_pow_mul_exp := parabolic_lie_automorphism_exp_of_nilpotent_ad, scale_eq_4 := hη,
      bound_eq_trans := pow_le_pow_right₀ hX1 (by omega) }
  have hθ : ∀ l : Fin L, (0 : ℝ) ≤ (((l : ℕ) : ℝ) + 1) / L := fun l => by positivity
  have h_loc_9611 : ∀ α (l : Fin L),
      nonnegative_function_family_bound sc.n (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).concatenate_intervals ∧
      g.is_ball_bound (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).concatenate_intervals ∧
      ∀ m μ, (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).concatenate_intervals m μ ≤ 1 := fun α l =>
    rank_one_weights_le_one (J α).concatenate_intervals (h_le_5518.tiles α) (hθ l)
  have hWr : AdmissibleScale cF sc' g (sc.T ^ r) := by
    have hXm : (g.β * sc.T ^ r) ^ cF ≤ (g.β * sc.T) ^ c' := h_loc_20584.trans (pow_le_pow_right₀ hX1 (by omega))
    refine ⟨h_loc_22224.trans (le_self_pow₀ pol_110 (by omega)), h_arg_7854.trans (le_self_pow₀ pol_110 (by omega)), h_loc_23.trans h_arg_11372,
      hXm.trans h_le_1835, hXm.trans h_le_3920, h_arg_2113, fun P hP => ?_, hWY⟩
    obtain ⟨hl, hr'⟩ := h_arg_3340 P hP
    refine ⟨hl, hr'.trans ?_⟩
    have : (sc.T ^ c')⁻¹ ≤ ((sc.T ^ r) ^ cF)⁻¹ := inv_anti₀ (pow_pos (pow_pos adj_101 r) cF) h_loc_23
    gcongr
  have h_loc_11438 : ∀ α (l : Fin L),
      Nonempty (w.InvariantPairApproximation sc' (q α) (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).concatenate_intervals) := by
    intro α l
    have h_loc_487 : sc.τ ≤ ((sc.T ^ r) ^ cF)⁻¹ := by
      have he1 : sc.e ≤ 1 := sc.linear_count_le_log_cube.trans (by rw [div_le_one adj_101]; exact pol_110)
      have hx : sc.e / sc.T ≤ sc.e := div_le_self sc.ramification_index_pos.le pol_110
      refine sc.tau_eq_1.trans ((pow_le_of_le_one (div_nonneg sc.ramification_index_pos.le adj_101.le) (hx.trans he1) (by norm_num)).trans
        (hx.trans (h_loc_6344.trans (inv_anti₀ (pow_pos (pow_pos adj_101 r) cF) h_loc_23))))
    have tan_101 : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos _)
    exact h_loc_23296 w sc' g (sc.T ^ r) (le_self_pow₀ pol_110 (by omega)) le_rfl hWr
      (h_loc_20584.trans (pow_le_pow_right₀ hX1 (by omega))) h_loc_487 h_mem_1684 _ (q α) (h_loc_9611 α l).1 (h_loc_9611 α l).2.1 (h_loc_9611 α l).2.2
      ((mul_le_mul_of_nonneg_left (h_loc_20584.trans (pow_le_pow_right₀ hX1 (by omega))) (pow_nonneg (by linarith) _)).trans
        (h_le_5518.one_le_place_scale α))
      ((Real.log_le_iff_le_exp tan_101).1 (J α).measure_eq_1)
  let h_mem_1601 : ∀ α (l : Fin L), w.InvariantPairApproximation sc' (q α) (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).concatenate_intervals :=
    fun α l => (h_loc_11438 α l).some
  have hee' : (sc.T ^ r)⁻¹ ≤ 60 * (L : ℝ) * (sc.T ^ r)⁻¹ :=
    le_mul_of_one_le_left (inv_nonneg.2 (pow_nonneg adj_101.le r)) (by linarith)
  have h_lt_116 : 0 < 60 * (L : ℝ) * (sc.T ^ r)⁻¹ := mul_pos (by linarith) (inv_pos.2 (pow_pos adj_101 r))
  have h_loc_20982 : 60 * (L : ℝ) * (sc.T ^ r)⁻¹ ≤ 1 / sc.T := by
    have h3 : 60 * (L : ℝ) * sc.T ≤ sc.T ^ r := by
      calc 60 * (L : ℝ) * sc.T ≤ 60 * sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) adj_101.le
        _ ≤ sc.T * sc.T * sc.T :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) adj_101.le) adj_101.le
        _ = sc.T ^ 3 := by ring
        _ ≤ sc.T ^ r := pow_le_pow_right₀ pol_110 (by omega)
    rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos adj_101 r) adj_101]
    linarith
  have h_mem_1138 : sc.τ ≤ (60 * (L : ℝ) * (sc.T ^ r)⁻¹ / sc.T) ^ 4 :=
    sc.tau_eq_1.trans (pow_le_pow_left₀ (div_nonneg sc.ramification_index_pos.le adj_101.le)
      (div_le_div_of_nonneg_right (hee.trans hee') adj_101.le) 4)
  have h_le_1925 : (max sc.G ((g.β * sc.T) ^ (k + r + 3)) / (60 * (L : ℝ) * (sc.T ^ r)⁻¹)) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G ((g.β * sc.T) ^ (k + r + 3)) with h | h
    · rw [max_eq_right h]
      calc _ ≤ ((g.β * sc.T) ^ (k + r + 3) / (sc.T ^ r)⁻¹) ^ 20 :=
            pow_le_pow_left₀ (div_nonneg (pow_nonneg h_loc_24386.le _) h_lt_116.le)
              (div_le_div_of_nonneg_left (pow_nonneg h_loc_24386.le _) (inv_pos.2 (pow_pos adj_101 r)) hee') 20
        _ ≤ ((g.β * sc.T) ^ (k + r + 3) * (g.β * sc.T) ^ r) ^ 20 := by
            rw [div_inv_eq_mul]
            exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg h_loc_24386.le _) (pow_nonneg adj_101.le _))
              (mul_le_mul_of_nonneg_left (h_le_169 r) (pow_nonneg h_loc_24386.le _)) 20
        _ = (g.β * sc.T) ^ (20 * (k + 2 * r + 3)) := by ring
        _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hX1 (by omega)
        _ ≤ sc.ω.Λ := h_le_3920
    · rw [max_eq_left h]
      have hne_106 : 0 ≤ sc.G := by linarith [sc.cubic_splitting_bound]
      exact (pow_le_pow_left₀ (div_nonneg hne_106 h_lt_116.le)
        (div_le_div_of_nonneg_left hne_106 sc.ramification_index_pos (hee.trans hee')) 20).trans sc.bound_trans_eq
  let h_loc_1583 : RationalUltrascale :=
    { ω := sc.ω, n := sc.n, T := sc.T, e := 60 * (L : ℝ) * (sc.T ^ r)⁻¹, τ := sc.τ,
      G := max sc.G ((g.β * sc.T) ^ (k + r + 3)), lo := sc.lo, Y := sc.Y, exists_computable_growth_exponent := sc.exists_computable_growth_exponent,
      one_le_parameter := sc.one_le_parameter, log_bound_eq := sc.log_bound_eq, hundred_le_thirtieth_power := sc.hundred_le_thirtieth_power, cubic_splitting_bound := sc.cubic_splitting_bound.trans (le_max_left _ _),
      ramification_index_pos := h_lt_116, linear_count_le_log_cube := h_loc_20982, tau_pos := sc.tau_pos, tau_eq_1 := h_mem_1138, bound_trans_eq := h_le_1925 }
  have h_exists_39 : ∀ α, ∃ J' : w.InvariantPairApproximation h_loc_1583 (q α) (a α), J'.Y = (J α).Y := fun α =>
    FlatUltrafilterModel.InvariantPairApproximation.small_range_specialization w (J α) (sc' := h_loc_1583) rfl rfl rfl rfl le_rfl (hee.trans hee') (le_max_left _ _) le_rfl
      (J α).hat
  choose witt_lift_condition h_loc_8545 using h_exists_39
  have h_lt_1332 : ∀ α m μ, ∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).concatenate_intervals m μ ≤ 1 := by
    intro α m μ
    calc _ ≤ ∑ l ∈ (Finset.univ : Finset (Fin L)), (L : ℝ≥0)⁻¹ * 1 :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ((h_loc_9611 α l).2.2 m μ) (by positivity)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_inv_cancel₀ h_loc_11483]
  have h_le_7296 : Real.log ((g.β * sc.T) ^ k / (sc.T ^ r)⁻¹) ≤ sc.T := by
    rw [div_inv_eq_mul]
    have h1 : (g.β * sc.T) ^ k * sc.T ^ r ≤ sc.Y := calc
      _ ≤ (g.β * sc.T) ^ k * (g.β * sc.T) ^ r := mul_le_mul_of_nonneg_left (h_le_169 r) (pow_nonneg h_loc_24386.le k)
      _ = (g.β * sc.T) ^ (k + r) := by ring
      _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hX1 (by omega)
      _ ≤ sc.lo := h_le_1835
      _ ≤ sc.Y := h_le_6472
    exact (Real.log_le_log (mul_pos (pow_pos h_loc_24386 k) (pow_pos adj_101 r)) h1).trans h_loc_3706
  have h_le_6322 : 10 ^ 5 * (L : ℝ) ^ 2 * sc.T * (g.β * sc.T) ^ k ≤ max sc.G ((g.β * sc.T) ^ (k + r + 3)) := by
    refine le_trans ?_ (le_max_right _ _)
    have h4 : 10 ^ 5 * (L : ℝ) ^ 2 * sc.T ≤ sc.T ^ 4 := by
      have h_loc_12180 : (L : ℝ) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ h_lt_325.le h_ne_zero_522 2
      calc 10 ^ 5 * (L : ℝ) ^ 2 * sc.T ≤ 10 ^ 5 * sc.T ^ 2 * sc.T :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_loc_12180 (by norm_num)) adj_101.le
        _ = 10 ^ 5 * sc.T ^ 3 := by ring
        _ ≤ sc.T * sc.T ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg adj_101.le 3)
        _ = sc.T ^ 4 := by ring
    calc 10 ^ 5 * (L : ℝ) ^ 2 * sc.T * (g.β * sc.T) ^ k ≤ sc.T ^ 4 * (g.β * sc.T) ^ k :=
          mul_le_mul_of_nonneg_right h4 (pow_nonneg h_loc_24386.le k)
      _ ≤ (g.β * sc.T) ^ (r + 3) * (g.β * sc.T) ^ k :=
          mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ pol_110 (by omega)).trans (h_le_169 _)) (pow_nonneg h_loc_24386.le k)
      _ = (g.β * sc.T) ^ (k + r + 3) := by ring
  have h_mem_2241 : ∀ α, ∃ F : w.InvariantPairApproximation h_loc_1583 (q α) (fun m μ => ∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).concatenate_intervals m μ),
      ∀ V, F.Y V = prime_power_fiber_scaling_finset_sum Finset.univ fun l => (L : ℝ≥0)⁻¹ • (h_mem_1601 α l).Y V := by
    intro α
    exact FlatUltrafilterModel.equivariant_approximation_sum w (sc := h_loc_1583) (Finset.univ : Finset (Fin L)) (N := L) (by simp) h_le_7056
      (fun l => (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).concatenate_intervals) (fun _ => (L : ℝ≥0)⁻¹)
      (fun l => (h_mem_1601 α l).toEquivariantApproximation) (inv_pos.2 (pow_pos adj_101 r)).le (fun l _ => (h_loc_9611 α l).1)
      (fun l _ => (h_mem_1601 α l).supp) (fun _ _ => inv_le_one_of_one_le₀ (by exact_mod_cast h_le_7056))
      (h_lt_1332 α) (inv_pos.2 (pow_pos adj_101 r))
      (by
        show (L : ℝ) * (sc.T ^ r)⁻¹ + 60 * (L : ℝ) * (sc.T ^ r)⁻¹ / 2 ≤ 60 * (L : ℝ) * (sc.T ^ r)⁻¹
        have : 0 ≤ (L : ℝ) * (sc.T ^ r)⁻¹ := mul_nonneg h_lt_325.le (inv_nonneg.2 (pow_nonneg adj_101.le r))
        linarith)
      le_rfl (one_le_pow₀ hX1) h_le_7296 (h_ne_zero_522.trans (by show sc.T ≤ Real.exp sc.T; linarith [Real.add_one_le_exp sc.T])) h_le_6322
      (J α).hat (J α).measure_eq_1
  choose F hF using h_mem_2241
  have h_loc_20497 : ∀ α, g.is_ball_bound (fun m μ => ∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).concatenate_intervals m μ) := fun α =>
    ball_bound_weighted_sum Finset.univ (fun _ => (L : ℝ≥0)⁻¹) fun l => (h_loc_9611 α l).2.1
  have hδ : ∀ α m μ, |((a α m μ : ℝ≥0) : ℝ) - ((∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).concatenate_intervals m μ : ℝ≥0) : ℝ)| ≤ (L : ℝ)⁻¹ := by
    intro α m μ
    have hx0 : (0 : ℝ) ≤ (a α m μ : ℝ) := NNReal.coe_nonneg _
    have hx1 : (a α m μ : ℝ) ≤ 1 := by exact_mod_cast (J α).le_one m μ
    obtain ⟨h1, h2⟩ := threshold_sum_bounds h_le_7056 hx0 hx1
    rw [Finset.sum_range] at h1 h2
    have h_loc_16210 : ((∑ l ∈ (Finset.univ : Finset (Fin L)),
        (L : ℝ≥0)⁻¹ * (rank_one_bounds_of_weights g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).concatenate_intervals m μ : ℝ≥0) : ℝ) =
        (L : ℝ)⁻¹ * ∑ l : Fin L, (if (((l : ℕ) : ℝ) + 1) / L < (a α m μ : ℝ) then (1 : ℝ) else 0) := by
      push_cast
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [rank_one_profile_eq_indicator (J α).concatenate_intervals (h_le_5518.tiles α) (hθ l)]
      split_ifs <;> simp
    rw [h_loc_16210, abs_sub_le_iff]
    constructor <;> linarith
  have h_loc_3555 : (sc.n : ℝ) * g.K * g.η ≤ S := by
    have coordinate_height_bound_one : (1 : ℝ) ≤ z := by linarith
    have h_loc_8439 : (0 : ℝ) < z := by linarith
    have h_loc_20426 : z * (z ^ 3)⁻¹ ≤ 1 :=
      (mul_inv_le_iff₀ (pow_pos h_loc_8439 3)).2 (by rw [one_mul]; exact le_self_pow₀ coordinate_height_bound_one (by norm_num))
    calc (sc.n : ℝ) * g.K * g.η ≤ z * S * (z ^ 3)⁻¹ :=
          mul_le_mul (mul_le_mul hnz h_loc_20812 (Nat.cast_nonneg _) h_loc_8439.le) hη g.inv_sq_pos.le (mul_nonneg h_loc_8439.le hS0.le)
      _ = S * (z * (z ^ 3)⁻¹) := by ring
      _ ≤ S * 1 := mul_le_mul_of_nonneg_left h_loc_20426 hS0.le
      _ = S := mul_one S
  have hA : (sc.n : ℝ) * g.K * g.η * ((L : ℝ)⁻¹) ^ 2 ≤ (S ^ 13)⁻¹ := by
    have h_loc_212 : ((L : ℝ)⁻¹) ^ 2 ≤ (S ^ 14)⁻¹ := by
      calc ((L : ℝ)⁻¹) ^ 2 ≤ ((S ^ 7)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.2 h_lt_325.le) (inv_anti₀ (pow_pos hS0 7) coefficient_norm_4) 2
        _ = (S ^ 14)⁻¹ := by rw [inv_pow, ← pow_mul]
    calc (sc.n : ℝ) * g.K * g.η * ((L : ℝ)⁻¹) ^ 2 ≤ S * (S ^ 14)⁻¹ :=
          mul_le_mul h_loc_3555 h_loc_212 (sq_nonneg _) hS0.le
      _ = (S ^ 13)⁻¹ := by
          rw [show (S ^ 14 : ℝ) = S * S ^ 13 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ hS0.ne', one_mul]
  have hB : 400 * (60 * (L : ℝ) * (sc.T ^ r)⁻¹) * sc.T ≤ (S ^ 13)⁻¹ := by
    have h_loc_6700 : 48000 * S ^ 20 ≤ sc.T := by
      have h3 : (48000 : ℝ) ≤ S ^ 3 := by
        have h' : (100 : ℝ) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
        norm_num at h'
        linarith
      calc 48000 * S ^ 20 ≤ S ^ 3 * S ^ 20 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hS0.le _)
        _ = S ^ 23 := by ring
        _ ≤ sc.T := h_le_3897 23 (by omega)
    have h_loc_8922 : sc.T ^ 2 ≤ sc.T ^ r := pow_le_pow_right₀ pol_110 (by omega)
    have h_le_6181 : (S ^ 13)⁻¹ * S ^ 13 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hS0.ne')
    have hSn : 0 ≤ (S ^ 13)⁻¹ := inv_nonneg.2 (pow_nonneg hS0.le _)
    rw [show 400 * (60 * (L : ℝ) * (sc.T ^ r)⁻¹) * sc.T = 24000 * L * sc.T / sc.T ^ r by ring,
      div_le_iff₀ (pow_pos adj_101 r)]
    calc 24000 * (L : ℝ) * sc.T ≤ 24000 * (2 * S ^ 7) * sc.T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 (by norm_num)) adj_101.le
      _ = (S ^ 13)⁻¹ * (48000 * S ^ 20 * sc.T) := by linear_combination (-(48000 * S ^ 7 * sc.T)) * h_le_6181
      _ ≤ (S ^ 13)⁻¹ * (sc.T * sc.T) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_loc_6700 adj_101.le) hSn
      _ = (S ^ 13)⁻¹ * sc.T ^ 2 := by ring
      _ ≤ (S ^ 13)⁻¹ * sc.T ^ r := mul_le_mul_of_nonneg_left h_loc_8922 hSn
  refine ⟨sc', rfl, rfl, rfl, h_loc_4049 c₀ (by omega), h_loc_4049 h_loc_21981 (by omega), h_mem_1601, fun X hX => ?_⟩
  have h_loc_9239 : w.invariant_pair_value N J X = w.invariant_pair_value N witt_lift_condition X := by
    simp only [FlatUltrafilterModel.invariant_pair_value, FlatUltrafilterModel.invariant_approximation_element, h_loc_8545]
  have hreg := invariant_pair_coordinate_bound w N L F h_mem_1601 (L : ℝ≥0)⁻¹ (fun α V => hF α V) X hX
  rw [h_loc_9239, ← hreg]
  have h_loc_5629 : ∀ transfer_of_algebraic_independent_images : σ × Fin N, dist ((witt_lift_condition transfer_of_algebraic_independent_images.1).Y (X transfer_of_algebraic_independent_images)) ((F transfer_of_algebraic_independent_images.1).Y (X transfer_of_algebraic_independent_images)) ^ 2 ≤ 2 * (S ^ 13)⁻¹ := by
    intro transfer_of_algebraic_independent_images
    have h_loc_3096 : siegel_uniformization_1 (X transfer_of_algebraic_independent_images) := (joint_iff_marginals_and_independence.mp hX).1 transfer_of_algebraic_independent_images
    have h1 := observable_dist_sq_le_profiles w (witt_lift_condition transfer_of_algebraic_independent_images.1) (F transfer_of_algebraic_independent_images.1) h_loc_3096
    have h2 := profile_perturbation_bound (n := sc.n) (measurable_of_ball_bound (h_le_5518.tiles transfer_of_algebraic_independent_images.1))
      (measurable_of_ball_bound (h_loc_20497 transfer_of_algebraic_independent_images.1)) (h_le_5518.tiles transfer_of_algebraic_independent_images.1) (h_loc_20497 transfer_of_algebraic_independent_images.1) (J transfer_of_algebraic_independent_images.1).le_one
      (h_lt_1332 transfer_of_algebraic_independent_images.1) (hδ transfer_of_algebraic_independent_images.1)
    calc _ ≤ _ := h1
      _ ≤ (sc.n : ℝ) * g.K * g.η * ((L : ℝ)⁻¹) ^ 2 + 400 * (60 * (L : ℝ) * (sc.T ^ r)⁻¹) * sc.T :=
          add_le_add h2 le_rfl
      _ ≤ (S ^ 13)⁻¹ + (S ^ 13)⁻¹ := add_le_add hA hB
      _ = 2 * (S ^ 13)⁻¹ := by ring
  have hsq : dist (w.invariant_pair_value N witt_lift_condition X) (w.invariant_pair_value N F X) ^ 2 ≤ Fintype.card σ * N * (2 * (S ^ 13)⁻¹) := by
    rw [uniform_family_distance w N witt_lift_condition F X hX]
    calc _ ≤ ∑ h_arg_1957 : σ × Fin N, 2 * (S ^ 13)⁻¹ := Finset.sum_le_sum fun transfer_of_algebraic_independent_images _ => h_loc_5629 transfer_of_algebraic_independent_images
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have h_le_950 : 2 * (S ^ 13)⁻¹ ≤ (S ^ 12)⁻¹ := by
    have h2 : 2 * S⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hS0]
      linarith
    calc 2 * (S ^ 13)⁻¹ = (S ^ 12)⁻¹ * (2 * S⁻¹) := by
          rw [show (S ^ 13 : ℝ) = S ^ 12 * S by ring, mul_inv]
          ring
      _ ≤ (S ^ 12)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (pow_nonneg hS0.le _))
      _ = (S ^ 12)⁻¹ := mul_one _
  have hlo_118 : 0 ≤ Real.sqrt (Fintype.card σ * N) / S ^ 6 := div_nonneg (Real.sqrt_nonneg _) (pow_nonneg hS0.le _)
  refine (pow_le_pow_iff_left₀ dist_nonneg hlo_118 (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
  rw [div_pow, Real.sq_sqrt (by positivity)]
  calc _ ≤ _ := hsq
    _ ≤ Fintype.card σ * N * (S ^ 12)⁻¹ := mul_le_mul_of_nonneg_left h_le_950 (by positivity)
    _ = _ := by rw [div_eq_mul_inv, ← pow_mul]

end ExtendedRiemannHypothesis_1.ResidueIntegral

end
