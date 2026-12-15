module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.ExistsModulusApproximationConstants_M54702

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ResidueSetMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

private def rescaled_ultrascale (sc : RationalUltrascale) (hle_120 : sc.T ^ 3 ≤ sc.G) (he : sc.e ≤ (sc.T ^ 5)⁻¹) : RationalUltrascale where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ 3
  e := sc.e * sc.T ^ 2
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  exists_computable_growth_exponent := sc.exists_computable_growth_exponent
  one_le_parameter := sc.one_le_parameter
  log_bound_eq := by
    have h1 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
    have h3 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ h1 (by norm_num)
    linarith [sc.log_bound_eq]
  hundred_le_thirtieth_power := by
    have h1 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
    exact h1.trans (le_self_pow₀ (by linarith) (by norm_num))
  cubic_splitting_bound := hle_120
  ramification_index_pos := mul_pos sc.ramification_index_pos (by have := sc.hundred_le_thirtieth_power; positivity)
  linear_count_le_log_cube := by
    have adj_101 : 0 < sc.T := by linarith [sc.hundred_le_thirtieth_power]
    rw [show sc.T ^ 5 = sc.T ^ 3 * sc.T ^ 2 by ring, mul_inv] at he
    have h2 : 0 < sc.T ^ 2 := by positivity
    calc sc.e * sc.T ^ 2 ≤ (sc.T ^ 3)⁻¹ * (sc.T ^ 2)⁻¹ * sc.T ^ 2 := mul_le_mul_of_nonneg_right he h2.le
      _ = 1 / sc.T ^ 3 := by field_simp
  tau_pos := sc.tau_pos
  tau_eq_1 := by
    have adj_101 : 0 < sc.T := by linarith [sc.hundred_le_thirtieth_power]
    have e1 : sc.e * sc.T ^ 2 / sc.T ^ 3 = sc.e / sc.T := by field_simp
    rw [e1]
    exact sc.tau_eq_1
  bound_trans_eq := by
    have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
    have hne_106 : 0 ≤ sc.G := by linarith [sc.cubic_splitting_bound, sc.hundred_le_thirtieth_power]
    have h2 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ pol_110
    have hd : sc.G / (sc.e * sc.T ^ 2) ≤ sc.G / sc.e := by
      apply div_le_div_of_nonneg_left hne_106 sc.ramification_index_pos
      nlinarith [sc.ramification_index_pos]
    exact le_trans (pow_le_pow_left₀ (div_nonneg hne_106 (mul_pos sc.ramification_index_pos (by positivity)).le) hd 20) sc.bound_trans_eq

private theorem approximation_eq_of_coordinates_eq {w : com_125.FlatUltrafilterModel} {sc sc' : RationalUltrascale} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc q a) (J' : w.InvariantPairApproximation sc' q a) (h : J'.Y = J.Y) :
    J'.toEquivariantApproximation.toInv_100 = J.toEquivariantApproximation.toInv_100 := by
  unfold com_125.FlatUltrafilterModel.EquivariantApproximation.toInv_100
  congr 1

private theorem rescaled_error_eq_prev (sc sc' : RationalUltrascale) (h : sc'.T = sc.T ^ 3) : prime_power_residue_family_condition.neg_mul_error_bound sc' 5 = prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by
  have adj_101 : 0 ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul adj_101]
  norm_num

theorem common_modulus_finset_estimate (hH : galois_field_measure_condition) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, valuation_range * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
    ∀ (B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q) (X : characteristic_locus → EquivariantDomainMap 𝓔 N), siegel_uniformization_1 (exi_114 B X) →
      dist ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => scale_valuation_representation 1 (B o) (X o)) ⊞₂
          witt_lift_matrix_condition w.A.toNormalizedMeasureAction B)
        ((combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100).Y X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by
  obtain ⟨C₁, c₁, hS⟩ := exists_modulus_approximation_constants_1 hH
  refine ⟨C₁, 3 * c₁ + 62, ?_⟩
  intro C c hC hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter h_loc_18029 𝓔 hinj valuation_range h_loc_7091 h_loc_15062 Q _ hQ h_loc_21966 J B X hBX
  obtain ⟨⟨he, h_mem_1684⟩, hK, h_loc_12435, h_loc_22088, h_le_6179, h_mem_1573, hlo, h_loc_5707, hY⟩ := hE.log_terms_le_fractional_powers
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_loc_7910 : ∀ k, k ≤ c → sc.T ^ k ≤ sc.T ^ c := fun k hk => pow_le_pow_right₀ pol_110 hk
  have h_le_1624 : ∀ k, k ≤ c → sc.e ≤ (sc.T ^ k)⁻¹ := fun k hk =>
    he.trans (inv_anti₀ (by positivity) (h_loc_7910 k hk))
  have h_loc_14487 : ∀ x : ℝ, 1 ≤ x → ∀ k, 3 * k ≤ c → (x ^ 3) ^ k ≤ x ^ c := by
    intro x hx k hk
    rw [← pow_mul]
    exact pow_le_pow_right₀ hx (by omega)
  have h_le_8557 : (g.β * sc.T ^ 3) ^ c₁ ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ 3 ≤ (g.β * sc.T) ^ 3 := by
      rw [mul_pow]
      have : g.β ≤ g.β ^ 3 := le_self_pow₀ h_le_1699 (by norm_num)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    exact (pow_le_pow_left₀ (by positivity) h1 c₁).trans (h_loc_14487 _ h_loc_8098 c₁ (by omega))
  have hle_120 : sc.T ^ 3 ≤ sc.G := by
    have h1 : sc.T ^ 3 ≤ (g.β * sc.T) ^ 3 :=
      pow_le_pow_left₀ adj_101.le (by nlinarith) 3
    exact h1.trans ((pow_le_pow_right₀ h_loc_8098 (by omega : 3 ≤ c)).trans hE.exi_138)
  have h_le_2983 : sc.e ≤ (sc.T ^ 5)⁻¹ := h_le_1624 5 (by omega)
  set sc' := rescaled_ultrascale sc hle_120 h_le_2983 with h_ne_zero_706
  have hT' : sc'.T = sc.T ^ 3 := rfl
  have lie_bracket_eq_zero_of_ne : sc'.e = sc.e * sc.T ^ 2 := rfl
  have h_loc_6344 : ∀ k, 3 * k + 2 ≤ c → sc.e * sc.T ^ 2 ≤ ((sc.T ^ 3) ^ k)⁻¹ := by
    intro k hk
    have h1 := h_le_1624 (3 * k + 2) (by omega)
    have h2 : (0 : ℝ) < sc.T ^ 2 := by positivity
    calc sc.e * sc.T ^ 2 ≤ (sc.T ^ (3 * k + 2))⁻¹ * sc.T ^ 2 := mul_le_mul_of_nonneg_right h1 h2.le
      _ = ((sc.T ^ 3) ^ k)⁻¹ := by
        rw [pow_add, ← pow_mul, mul_inv]
        field_simp
  have h_loc_11499 : RationalMatrixAlgebraConditions c₁ sc' g := by
    refine ⟨⟨⟨?_, h_mem_1684⟩, ?_, ?_, ?_, ?_, ?_, hlo, ?_, hY⟩, ?_, ?_, ?_⟩
    · exact h_loc_6344 c₁ (by omega)
    · show (g.K : ℝ) ≤ sc.T ^ 3
      exact hK.trans (le_self_pow₀ pol_110 (by norm_num))
    · show Real.exp (g.K * g.η) ≤ sc.T ^ 3
      exact h_loc_12435.trans (le_self_pow₀ pol_110 (by norm_num))
    · show (sc.T ^ 3) ^ c₁ ≤ g.β
      exact (h_loc_14487 _ pol_110 c₁ (by omega)).trans h_loc_22088
    · exact h_le_8557.trans h_le_6179
    · exact h_le_8557.trans h_mem_1573
    · show sc.ω.complex_realization_condition ⌊sc.lo⌋₊ ((sc.T ^ 3) ^ c₁)⁻¹
      intro P hP
      obtain ⟨h1, h2⟩ := h_loc_5707 P hP
      refine ⟨h1, h2.trans ?_⟩
      have hl : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
      have hi : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ 3) ^ c₁)⁻¹ :=
        inv_anti₀ (by positivity) (h_loc_14487 _ pol_110 c₁ (by omega))
      nlinarith
    · exact h_le_8557.trans hE.exi_138
    · show sc.G ^ c₁ ≤ sc.ω.Λ
      have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := by linarith [sc.cubic_splitting_bound]
      exact (pow_le_pow_right₀ continuous_matrix_eq (by omega : c₁ ≤ c)).trans hE.bound_trans_eq
    · obtain ⟨h1, h2, h3⟩ := hE.exists_small_power_specialization
      refine ⟨?_, ?_, ?_⟩
      · show (10 : ℝ) ^ 5000 ≤ sc.T ^ 3
        exact h1.trans (le_self_pow₀ pol_110 (by norm_num))
      · show (sc.n : ℝ) * Real.log sc.Y ≤ (sc.T ^ 3) ^ (1 / 1000 : ℝ)
        exact h2.trans (Real.rpow_le_rpow adj_101.le (le_self_pow₀ pol_110 (by norm_num)) (by norm_num))
      · show sc.e * sc.T ^ 2 ≤ (sc.T ^ 3) ^ (-20 : ℝ)
        rw [Real.rpow_neg (by positivity), show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact h_loc_6344 20 (by omega)
  have h_loc_3008 : CommonModulusApproximation_1 C₁ c₁ sc' g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter := by
    refine { h_loc_18029 with size_const_le_iterate := ?_, theta_pow_le_scale := ?_, eight_le_level := ?_ }
    · exact le_trans (by exact_mod_cast hC) h_loc_18029.size_const_le_iterate
    · show Θ ^ c₁ ≤ sc.T ^ 3
      have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith [h_loc_18029.hundred_le_theta]
      exact ((pow_le_pow_right₀ h_le_5806 (by omega : c₁ ≤ c)).trans h_loc_18029.theta_pow_le_scale).trans (le_self_pow₀ pol_110 (by norm_num))
    · show ((C₁ : ℝ) / ε) ^ r * (sc.T ^ 3) ^ c₁ ≤ N
      have hε := h_loc_18029.ε_pos
      have h1 : ((C₁ : ℝ) / ε) ^ r ≤ ((C : ℝ) / ε) ^ r :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hC) hε.le) r
      have h2 := h_loc_14487 _ pol_110 c₁ (by omega)
      exact le_trans (mul_le_mul h1 h2 (by positivity) (by positivity)) h_loc_18029.eight_le_level
  have hQ' : ∀ i, valuation_range * sc'.T ^ c₁ ≤ Q i := by
    intro i
    show valuation_range * (sc.T ^ 3) ^ c₁ ≤ Q i
    rcases le_or_gt 0 valuation_range with h0 | h0
    · exact (mul_le_mul_of_nonneg_left (h_loc_14487 _ pol_110 c₁ (by omega)) h0).trans (hQ i)
    · have : valuation_range * (sc.T ^ 3) ^ c₁ < 0 := mul_neg_of_neg_of_pos h0 (by positivity)
      exact this.le.trans (Nat.cast_nonneg _)
  have h_le_7962 : ∀ i, Real.log (Q i) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := by
    intro i
    show Real.log (Q i) ≤ (sc.T ^ 3) ^ (1 / 1000 : ℝ) / 2
    have h := Real.rpow_le_rpow adj_101.le (le_self_pow₀ pol_110 (by norm_num) : sc.T ≤ sc.T ^ 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    linarith [h_loc_21966 i]
  have blo_104 : ∀ α : NormalizedWeightCoordinates κ m, ∃ J' : w.InvariantPairApproximation sc' (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α), J'.Y = (J α).Y := by
    intro α
    refine com_125.FlatUltrafilterModel.InvariantPairApproximation.small_range_specialization w (J α) rfl rfl rfl rfl ?_ ?_ le_rfl le_rfl (J α).hat
    · show sc.T ≤ sc.T ^ 3
      exact le_self_pow₀ pol_110 (by norm_num)
    · show sc.e ≤ sc.e * sc.T ^ 2
      exact le_mul_of_one_le_right sc.ramification_index_pos.le (one_le_pow₀ pol_110)
  choose J' hJ' using blo_104
  have extended_function_family : (fun α => (J' α).toEquivariantApproximation.toInv_100) = (fun α => (J α).toEquivariantApproximation.toInv_100) :=
    funext fun α => approximation_eq_of_coordinates_eq (J α) (J' α) (hJ' α)
  have key := hS w sc' g h_loc_11499 ε Θ r κ m N ϖ i₀ kl linear_approximation_filter h_loc_3008 𝓔 hinj valuation_range h_loc_7091 h_loc_15062 Q hQ' h_le_7962 J' B X hBX
  rw [extended_function_family, rescaled_error_eq_prev sc sc' hT'] at key
  rw [dist_comm]
  exact key

end ExtendedRiemannHypothesis_1.Filter.ResidueSetMeasure
