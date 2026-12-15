module
public import P.RationalMatrixAlgebraConditions_M09698
public import P.LocalExponentSumSubCorrection_M52190
public import P.LogarithmicProductBound_M23816
public import P.SumFiltrationIncrementsCongr_M47044
public import P.QuadraticRootHeightBound_M80471
public import P.HeightBoundOfDegreewiseEstimate_M71475
public import P.DistResidueMapLe_M30227
public import P.SiegelUniformizationCoordinate_M48199

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem denominator_growth_of_le {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : denominator_growth_condition K Q) (hK : K' ≤ K) :
    denominator_growth_condition K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem div_le_neg_mul_error {sc : RationalUltrascale} {x ϖ : ℝ} (hx : x ≤ sc.T ^ (1 / 2 : ℝ)) (hϖ : sc.T ≤ ϖ) :
    x / ϖ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : 0 < sc.T := by linarith
  have h1 : x / ϖ ≤ sc.T ^ (1 / 2 : ℝ) / sc.T := by
    rcases le_or_gt x 0 with h0 | h0
    · have : x / ϖ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 (by linarith)
      exact this.trans (by positivity)
    · calc x / ϖ ≤ x / sc.T := div_le_div_of_nonneg_left h0.le adj_101 hϖ
        _ ≤ sc.T ^ (1 / 2 : ℝ) / sc.T := by gcongr
  have h2 : sc.T ^ (1 / 2 : ℝ) / sc.T = sc.T ^ ((1 / 2 : ℝ) - 1) := by
    rw [Real.rpow_sub_one adj_101.ne']
  rw [h2] at h1
  refine h1.trans ?_
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem scale_error_three_le_four {sc : RationalUltrascale} (hT : (10 : ℝ) ^ 41 ≤ sc.T) : 10 * prime_power_residue_family_condition.neg_mul_error_bound sc 3 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by
  have adj_101 : 0 < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hlo_156 : (10 : ℝ) ≤ sc.T ^ (2 / 81 : ℝ) := by
    have e1 : ((10 : ℝ) ^ (41 : ℕ)) ^ (2 / 81 : ℝ) = (10 : ℝ) ^ ((41 : ℝ) * (2 / 81)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have e2 : (10 : ℝ) ≤ (10 : ℝ) ^ ((41 : ℝ) * (2 / 81)) := by
      calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 10).symm
        _ ≤ (10 : ℝ) ^ ((41 : ℝ) * (2 / 81)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    calc (10 : ℝ) ≤ ((10 : ℝ) ^ (41 : ℕ)) ^ (2 / 81 : ℝ) := e1 ▸ e2
      _ ≤ sc.T ^ (2 / 81 : ℝ) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 4)) = sc.T ^ (-((1 / 3 : ℝ) ^ 3)) * sc.T ^ (2 / 81 : ℝ) := by
    rw [← Real.rpow_add adj_101]
    norm_num
  rw [hsplit, mul_comm]
  exact mul_le_mul_of_nonneg_left hlo_156 (by positivity)

theorem exists_uniform_radius_constants (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (κ m : ℕ), 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], denominator_growth_condition ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (𝒥 : Set ℝ), MeasurableSet 𝒥 → 𝒥 ⊆ Set.Ici (10 * (ϖ : ℝ)) →
    ∀ J : ∀ i, w.InvariantPairApproximation sc (Q i) (com_125.Cone.pri_103 sc.n (𝒥.indicator fun _ => (1 : ℝ≥0))),
      FiniteIndexData.SquareCornerBounds (siegel_family_average ϖ R fun v => siegel_family_of_pair_approximations (κ := κ) J v)
        (Inv_100.smul ((5 * m : ℕ) : ℝ≥0) (Inv_100.wei_100 fun α : NormalizedWeightCoordinates κ m => (J α.2).toEquivariantApproximation.toInv_100))
        (prime_power_residue_family_condition.neg_mul_error_bound sc 4) := by
  obtain ⟨-, c₁, h_loc_20222⟩ := uniform_scale_estimate
  obtain ⟨c₂, htu⟩ := PrimeConfiguration.exists_uniform_residue_exponent
  obtain ⟨c₃, hra⟩ := PrimeConfiguration.exists_uniform_radius_threshold
  refine ⟨0, max (max c₁ c₂) (max c₃ 40), ?_⟩
  intro w sc g h_le_4956 Θ hΘ theta_pow_le_scale_1 κ m hm h_loc_10017 h_loc_6687 ϖ R h_le_632 h_loc_6679 h_loc_5993 h_loc_19021 Q _ hQ h_le_6758 𝒥 h_arg_1708 h_arg_4114 J
  unfold FiniteIndexData.SquareCornerBounds
  intro X hX
  have hc₁ : c₁ ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc₂ : c₂ ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc₃ : c₃ ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_loc_4026 : 40 ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_right _ _) (le_max_right _ _)
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_2746 : ∀ c', c' ≤ max (max c₁ c₂) (max c₃ 40) → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ h_le_5806 h).trans theta_pow_le_scale_1
  have h_mem_2083 : sc.T ^ (max (max c₁ c₂) (max c₃ 40)) ≤ g.β := h_le_4956.log_terms_le_fractional_powers.2.2.2.1
  have h_le_1196 : (100 : ℝ) ≤ g.β := le_trans h_loc_22210 (le_trans (le_self_pow₀ pol_110 (by omega)) h_mem_2083)
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_loc_19363 : ∀ c', c' ≤ max (max c₁ c₂) (max c₃ 40) → denominator_growth_condition ((g.β * sc.T) ^ c') Q :=
    fun c' h => denominator_growth_of_le hQ (pow_le_pow_right₀ h_loc_8098 h)
  have h_loc_7180 := h_le_4956.exists_small_power_specialization
  have hlo : (g.β * sc.T) ^ (max (max c₁ c₂) (max c₃ 40)) ≤ sc.lo := h_le_4956.log_terms_le_fractional_powers.2.2.2.2.1
  have h_loc_19816 : (1 : ℝ≥0) ≤ ϖ := by
    have : (1 : ℝ) ≤ ϖ := by linarith
    exact_mod_cast this
  have hS := h_loc_20222 w sc g (RationalMatrixAlgebraConditions.mono h_le_4956 hc₁) Θ hΘ (h_le_2746 c₁ hc₁) κ m hm h_loc_10017 h_loc_6687 ϖ R h_le_632 h_loc_6679 h_loc_5993 h_loc_19021 Q
    (h_loc_19363 c₁ hc₁) h_le_6758 _ J X hX
  have hU := htu w sc g (RationalMatrixAlgebraConditions.mono h_le_4956 hc₂) Θ hΘ (h_le_2746 c₂ hc₂) κ m h_loc_10017 h_loc_6687 Q _ J X hX
  obtain ⟨hA, hA'⟩ := hra w sc g (RationalMatrixAlgebraConditions.mono h_le_4956 hc₃) Θ hΘ (h_le_2746 c₃ hc₃) κ m hm h_loc_10017 h_loc_6687 ϖ R h_le_632 h_loc_6679
    h_loc_5993 h_loc_19021 Q (h_loc_19363 c₃ hc₃) h_le_6758 _ J X hX
  have hprime : ∀ P ∈ sc.ω.S, (m : ℝ) < ((P : ℕ) : ℝ) ∧
      (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ ((P : ℕ) : ℝ) ≤ sc.Y := by
    intro P hP
    obtain ⟨h_lt_244, h_loc_19448⟩ := sc.exists_computable_growth_exponent P hP
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    refine ⟨?_, ?_, h_loc_19448⟩
    · have h1 : (m : ℝ) ≤ sc.T := h_loc_10017.trans ((le_self_pow₀ h_le_5806 (by omega)).trans theta_pow_le_scale_1)
      have h2 : sc.T < g.β * sc.T := by nlinarith
      have h3 : g.β * sc.T ≤ (g.β * sc.T) ^ (max (max c₁ c₂) (max c₃ 40)) := le_self_pow₀ h_loc_8098 (by omega)
      have h4 : sc.lo ≤ ((P : ℕ) : ℝ) := by exact_mod_cast h_lt_244
      linarith
    · calc (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.n * Real.log sc.Y := by
            gcongr
            all_goals exact_mod_cast h_loc_19448
        _ ≤ sc.T ^ (1 / 1000 : ℝ) := h_loc_7180.2.1
  have hτ1 : sc.τ ≤ 1 := by
    have he : sc.e / sc.T ≤ 1 := by
      rw [div_le_one adj_101]
      linarith [sc.linear_count_le_log_cube, (div_le_one adj_101).mpr pol_110, show 1 / sc.T ≤ 1 from (div_le_one adj_101).mpr pol_110]
    exact sc.tau_eq_1.trans (pow_le_one₀ (div_nonneg sc.ramification_index_pos.le adj_101.le) he)
  have exists_residue_coordinates : ∀ P ∈ sc.ω.S, ∃ E : NormalizedWeightCoordinates κ m → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
      prime_power_residue_condition_1 sc.τ E (fun α o => ((X o α).val : ℤ)) := by
    intro P hP
    have h_loc_19448 := (hprime P hP).2.2
    have hQP : ∀ α : NormalizedWeightCoordinates κ m, (((P : ℕ) : ℝ) ^ sc.n) ≤ sc.τ / 10 * Q α.2 := by
      intro α
      have hh := (J α.2).hat
      have : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_loc_19448 _
      linarith
    have h_lt_421 : ∀ α : NormalizedWeightCoordinates κ m, (0 : ℝ) < Q α.2 := fun α => by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    obtain ⟨E, h_loc_22855, h_loc_18923⟩ := uniform_coordinates_at_good_prime (q := fun α : NormalizedWeightCoordinates κ m => Q α.2)
      (X := fun α o => X o α) hX (m := (P : ℕ) ^ sc.n) (fun α => by
        have h1 := hQP α
        have h2 : ((P : ℕ) : ℝ) ^ sc.n ≤ Q α.2 := by nlinarith [h_lt_421 α, sc.tau_pos]
        exact_mod_cast h2)
    refine ⟨E, h_loc_22855, fun α => (h_loc_18923 α).trans ?_⟩
    rw [div_le_iff₀ (h_lt_421 α)]
    push_cast
    nlinarith [hQP α, h_lt_421 α, sc.tau_pos]
  have h_loc_21951 : sc.ω.hol_101 (1 / 8 + 1 / 8) fun P =>
      dist (w.A.map_105 P ((siegel_family_average ϖ R fun v => siegel_family_of_pair_approximations (κ := κ) J v).Y X))
        (w.A.map_105 P ((Inv_100.smul ((5 * m : ℕ) : ℝ≥0)
          (Inv_100.wei_100 fun α : NormalizedWeightCoordinates κ m => (J α.2).toEquivariantApproximation.toInv_100)).Y X)) ≤ 3 * prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω hS hU) le_rfl ?_
    rintro P hP ⟨hPs, h_loc_14659⟩
    obtain ⟨h_loc_19757, h_loc_25213, -⟩ := hprime P hP
    have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
    obtain ⟨E, hE⟩ := exists_residue_coordinates P hP
    have h1 := hPs h7 E hE
    have h2 := h_loc_14659 h7 E hE
    have h_le_5222 : m < (P : ℕ) := by exact_mod_cast h_loc_19757
    have h_le_110 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast P.2.pos)
    have h3 := (PrimeConfiguration.measurable_tail_estimate w sc h7 h_le_5222 h_loc_19816 h_arg_1708 h_arg_4114 E hE.1).trans
      (div_le_neg_mul_error ?_ h_le_632)
    · have h13 := (dist_triangle _ _ _).trans (add_le_add h1 h3)
      have := (dist_triangle_right _ _ _).trans (add_le_add h13 h2)
      linarith
    · rw [← Real.sqrt_eq_rpow]
      apply Real.sqrt_le_sqrt
      have h_le_1820 : Θ ^ 10 ≤ sc.T := h_le_2746 10 (by omega)
      have h_le_1837 : Θ ^ 5 ≤ sc.T ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        calc Θ ^ 5 = Real.sqrt ((Θ ^ 5) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt sc.T := Real.sqrt_le_sqrt (by rw [← pow_mul]; exact h_le_1820)
      have hL : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
        h_loc_25213.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
      have h_lt_325 : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) := by positivity
      have hk : (κ : ℝ) * ((m : ℝ) + 1) * (m : ℝ) ^ 2 ≤ Θ * (2 * Θ) * Θ ^ 2 := by
        have h1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
        have h2 : (m : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by positivity) h_loc_10017 2
        gcongr
      have h_le_7234 : Θ * (2 * Θ) * Θ ^ 2 ≤ Θ ^ 5 := by
        have : 0 ≤ Θ ^ 4 := by positivity
        nlinarith
      have h_loc_10516 : sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) = sc.T := by
        rw [← Real.rpow_add adj_101]
        norm_num
      calc (κ : ℝ) * (((m : ℝ) + 1) * (m : ℝ) ^ 2 * sc.n * Real.log ((P : ℕ) : ℝ))
          = ((κ : ℝ) * ((m : ℝ) + 1) * (m : ℝ) ^ 2) * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) := by ring
        _ ≤ Θ ^ 5 * sc.T ^ (1 / 2 : ℝ) := by
            apply mul_le_mul (hk.trans h_le_7234) hL h_lt_325 (by positivity)
        _ ≤ sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) := by gcongr
        _ = sc.T := h_loc_10516
  have hG : (100 : ℝ) ≤ sc.G := h_loc_22210.trans sc.cubic_splitting_bound
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := by linarith
  have h_le_3902 : 0 < sc.ω.Λ := sc.ω.lambda_pos
  obtain ⟨S, h_loc_17124⟩ : ∃ S : ℝ, S = sc.G ^ 10 + 2 := ⟨_, rfl⟩
  obtain ⟨N, h_loc_22791⟩ : ∃ N : ℝ, N = sc.G ^ 10 + sc.G ^ 10 + 2000 * S * (2 * S / (1 / sc.T)) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [h_loc_17124]; positivity
  have lie_103 : 0 < N := by rw [h_loc_22791]; positivity
  have root_relations : S ≤ 3 * sc.G ^ 10 := by
    have : (1 : ℝ) ≤ sc.G ^ 10 := one_le_pow₀ continuous_matrix_eq
    linarith
  have hN' : N ≤ 36002 * sc.G ^ 21 := by
    have e : N = 2 * sc.G ^ 10 + 4000 * S ^ 2 * sc.T := by
      rw [h_loc_22791]
      field_simp
      ring
    have h_loc_3809 : sc.G ^ 10 ≤ sc.G ^ 21 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
    have hS2 : S ^ 2 ≤ (3 * sc.G ^ 10) ^ 2 := pow_le_pow_left₀ hS0.le root_relations 2
    have h1 : 4000 * S ^ 2 * sc.T ≤ 4000 * (3 * sc.G ^ 10) ^ 2 * sc.G := by
      gcongr
      exact sc.cubic_splitting_bound
    have h2 : 4000 * (3 * sc.G ^ 10) ^ 2 * sc.G = 36000 * sc.G ^ 21 := by ring
    rw [e]
    linarith
  have h_loc_15676 : 32 * S * N * sc.T ^ 2 ≤ sc.ω.Λ := by
    have h1 : 32 * S * N * sc.T ^ 2 ≤ 32 * (3 * sc.G ^ 10) * (36002 * sc.G ^ 21) * sc.G ^ 2 := by
      gcongr
      exact sc.cubic_splitting_bound
    have h2 : 32 * (3 * sc.G ^ 10) * (36002 * sc.G ^ 21) * sc.G ^ 2 = 3456192 * sc.G ^ 33 := by ring
    have h3 : (3456192 : ℝ) * sc.G ^ 33 ≤ sc.G ^ 40 := by
      have h7 : (3456192 : ℝ) ≤ sc.G ^ 7 :=
        calc (3456192 : ℝ) ≤ 100 ^ 7 := by norm_num
          _ ≤ sc.G ^ 7 := pow_le_pow_left₀ (by norm_num) hG 7
      calc (3456192 : ℝ) * sc.G ^ 33 ≤ sc.G ^ 7 * sc.G ^ 33 := by gcongr
        _ = sc.G ^ 40 := by ring
    have h4 : sc.G ^ 40 ≤ sc.G ^ (max (max c₁ c₂) (max c₃ 40)) := pow_le_pow_right₀ continuous_matrix_eq h_loc_4026
    have h5 := h_le_4956.bound_trans_eq
    linarith
  have hK0 : 0 < 4 * N / sc.ω.Λ := by positivity
  have h_le_3439 : sc.G ^ 10 + 2 * (1 / sc.T) ≤ S := by
    have : 1 / sc.T ≤ 1 := (div_le_one adj_101).mpr pol_110
    rw [h_loc_17124]
    linarith
  have hε : 1 / 8 + 1 / 8 + (sc.G ^ 10 + sc.G ^ 10 + 2000 * S * (2 * S / (1 / sc.T))) /
      (4 * N / sc.ω.Λ * sc.ω.Λ) < 1 := by
    rw [← h_loc_22791]
    have e : N / (4 * N / sc.ω.Λ * sc.ω.Λ) = 1 / 4 := by
      field_simp
    rw [e]
    norm_num
  have hfin := com_125.FlatUltrafilterModel.weighted_fiber_comparison w hA hA' (δ := 1 / sc.T) (S := S) (K := 4 * N / sc.ω.Λ)
    (by positivity) h_le_3439 h_le_3439 hK0 sc.ω h_loc_21951 hε
  have hsq : Real.sqrt (8 * S * (4 * N / sc.ω.Λ)) ≤ 1 / sc.T := by
    have h1 : 8 * S * (4 * N / sc.ω.Λ) ≤ (1 / sc.T) ^ 2 := by
      calc 8 * S * (4 * N / sc.ω.Λ) = 32 * S * N / sc.ω.Λ := by ring
        _ ≤ 32 * S * N / (32 * S * N * sc.T ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h_loc_15676
        _ = (1 / sc.T) ^ 2 := by
            field_simp
    calc Real.sqrt (8 * S * (4 * N / sc.ω.Λ)) ≤ Real.sqrt ((1 / sc.T) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 1 / sc.T := Real.sqrt_sq (by positivity)
  have h_loc_10309 : (10 : ℝ) ^ 41 ≤ sc.T := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans h_loc_7180.1
  have h_loc_18726 : (409 : ℝ) / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
    refine div_le_neg_mul_error ?_ le_rfl
    rw [← Real.sqrt_eq_rpow]
    calc (409 : ℝ) = Real.sqrt (409 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt sc.T := Real.sqrt_le_sqrt (by
          have : (409 : ℝ) ^ 2 ≤ 10 ^ 41 := by norm_num
          linarith)
  have hlo_156 := scale_error_three_le_four h_loc_10309
  have h_loc_20242 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have h_loc_3442 : 2 * (100 / sc.T + 100 / sc.T + 4 * (1 / sc.T)) + 1 / sc.T = 409 / sc.T := by
    field_simp
    ring
  linarith

end ExtendedRiemannHypothesis_1.Filter
