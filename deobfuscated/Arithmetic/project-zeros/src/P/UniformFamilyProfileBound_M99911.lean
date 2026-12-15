module
public import P.AdjointInvariantProjector_M93831
public import P.DistFinsetSumCharacterLe_M33631
public import P.AuxiliaryScaleInequalities_M23600
public import P.FiniteWeightedFiberBound_M01786
public import P.FiniteBallConditionOfLe_M17259
public import P.SiegelUniformizationCoordinate_M48199

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem uniform_family_profile_bound (hH : galois_field_measure_condition) : ∀ c₁ : ℕ, ∃ c₂ c : ℕ, ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (S z : ℝ),
    AdjointInvariantProjector c sc g S z → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ S →
    ∀ (a : σ → ℕ → ℝ → ℝ≥0), (∀ α, g.is_ball_bound (a α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (X : ∀ α, characteristic_locus → ZMod (q α)), siegel_uniformization_1 (fun ω α => X α ω) →
      w.WeightedFiberEstimate (w.invariant_approximation_element J X) (S ^ c₂) (g.β * S ^ c₂) (S ^ c₁)⁻¹ := by
  intro c₁
  obtain ⟨cH, h_mem_1800⟩ := hH (c₁ + 2)
  refine ⟨2 * cH + c₁ + 8, 3 * cH + 4 * c₁ + 60, ?_⟩
  intro w sc g S z hM σ _ _ hσ a ha q _ hq hlq J X hX
  classical
  obtain ⟨⟨h_loc_6344, -⟩, hW⟩ := hM.log_terms_le_fractional_powers
  have h_loc_2220 : (100 : ℝ) ≤ S := hM.one_le_z.trans hM.valuation_bound_of_transcendental_ratio
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_lt_1189 : ∀ k : ℕ, (0 : ℝ) < S ^ k := fun k => pow_pos hS0 k
  have hST : S ≤ sc.T := (le_self_pow₀ hS1 (by omega)).trans hM.pow_le_scale_1
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582⟩ := hW
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ pol_110).trans h3
  have h_le_7717 : 1 ≤ g.β * S := one_le_mul_of_one_le_of_one_le h_le_1699 hS1
  have h_loc_5999 : g.β * S ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hST (by linarith)
  have hpc : (g.β * S) ^ (3 * cH + 4 * c₁ + 60) ≤ (g.β * sc.T) ^ (3 * cH + 4 * c₁ + 60) :=
    pow_le_pow_left₀ (by positivity) h_loc_5999 _
  have hSc : S ^ (3 * cH + 4 * c₁ + 60) ≤ sc.T ^ (3 * cH + 4 * c₁ + 60) := pow_le_pow_left₀ hS0.le hST _
  have h_loc_8291 : AdmissibleScale (3 * cH + 4 * c₁ + 60) sc g S := by
    refine ⟨hM.filtration_mono, hM.exp_le_pow_mul_exp.trans (by linarith), hSc.trans h3, hpc.trans h4, hpc.trans h5, abv_100,
      fun P hP => ?_, h_loc_9582⟩
    obtain ⟨hl, hr⟩ := h7 P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ (3 * cH + 4 * c₁ + 60))⁻¹ ≤ (S ^ (3 * cH + 4 * c₁ + 60))⁻¹ := inv_anti₀ (h_lt_1189 _) hSc
    gcongr
  have hW' : AdmissibleScale cH sc g S := AdmissibleScale.finite_ball_condition_of_le h_loc_8291 hS1 (by omega)
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.exists_computable_growth_exponent P hP).2
  have h_loc_20888 : (S / S⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul, ← pow_two, ← pow_mul]
    calc S ^ (2 * 20) ≤ (g.β * S) ^ (2 * 20) := pow_le_pow_left₀ hS0.le (le_mul_of_one_le_left hS0.le h_le_1699) _
      _ ≤ (g.β * S) ^ (3 * cH + 4 * c₁ + 60) := pow_le_pow_right₀ h_le_7717 (by omega)
      _ ≤ _ := hpc.trans h5
  let sc' : RationalUltrascale :=
    { ω := sc.ω, n := sc.n, T := S, e := S⁻¹, τ := (S⁻¹ / S) ^ 4, G := S, lo := sc.lo, Y := sc.Y,
      exists_computable_growth_exponent := sc.exists_computable_growth_exponent, one_le_parameter := sc.one_le_parameter, log_bound_eq := hM.log_bound_eq.trans hM.valuation_bound_of_transcendental_ratio, hundred_le_thirtieth_power := h_loc_2220,
      cubic_splitting_bound := le_rfl, ramification_index_pos := inv_pos.2 hS0, linear_count_le_log_cube := (one_div S).ge, tau_pos := by positivity,
      tau_eq_1 := le_rfl, bound_trans_eq := h_loc_20888 }
  have h_loc_5174 : AdmissibleScale cH sc' g sc'.T := hW'
  have height_bound_scaled_monomial : ∀ α, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cH ≤ q α := fun α => by
    have hp : (g.β * S) ^ cH ≤ (g.β * sc.T) ^ (3 * cH + 4 * c₁ + 60) :=
      (pow_le_pow_right₀ h_le_7717 (by omega)).trans hpc
    exact (mul_le_mul_of_nonneg_left hp (pow_nonneg hY _)).trans (hq α)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ α, (q α : ℝ) ≤ Real.exp sc'.T := fun α => by
    have tan_101 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    exact (Real.log_le_iff_le_exp tan_101).1 ((hlq α).trans hM.valuation_bound_of_transcendental_ratio)
  have K : ∀ α, w.EquivariantApproximation sc.ω (q α) sc.n (a α) (S ^ cH) (g.β * S ^ cH) (S ^ (c₁ + 2))⁻¹
      (S ^ (4 * (c₁ + 2) + 4))⁻¹ (S ^ (c₁ + 2))⁻¹ := fun α =>
    Classical.choice (h_mem_1800 w sc' g h_loc_5174 (a α) (q α) (J α).concatenate_intervals (ha α) (J α).le_one (height_bound_scaled_monomial α) (parabolic_lie_automorphism_exp_of_nilpotent_ad α))
  have he0 : 0 < sc.e := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 := sc.linear_count_le_log_cube.trans (by rw [div_le_one (by linarith)]; exact pol_110)
  have h_loc_18923 : sc.e ≤ (S ^ (4 * (c₁ + 2) + 4))⁻¹ :=
    calc sc.e ≤ (sc.T ^ (3 * cH + 4 * c₁ + 60))⁻¹ := h_loc_6344
      _ ≤ (S ^ (3 * cH + 4 * c₁ + 60))⁻¹ := inv_anti₀ (h_lt_1189 _) hSc
      _ ≤ (S ^ (4 * (c₁ + 2) + 4))⁻¹ := inv_anti₀ (h_lt_1189 _) (pow_le_pow_right₀ hS1 (by omega))
  have h_le_3157 : sc.τ ≤ (S ^ (4 * (c₁ + 2) + 4))⁻¹ := by
    have hr : sc.e / sc.T ≤ sc.e := div_le_self he0.le pol_110
    have hr0 : 0 ≤ sc.e / sc.T := by positivity
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_eq_1
      _ ≤ sc.e / sc.T := pow_le_of_le_one hr0 (hr.trans he1) (by norm_num)
      _ ≤ sc.e := hr
      _ ≤ _ := h_loc_18923
  have h_le_4587 : sc.e ≤ ((S ^ (c₁ + 2))⁻¹) ^ 2 := by
    rw [inv_pow, ← pow_mul]
    exact h_loc_18923.trans (inv_anti₀ (h_lt_1189 _) (pow_le_pow_right₀ hS1 (by omega)))
  have h_le_3795 : (S ^ (c₁ + 2))⁻¹ ≤ 1 / 10 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by have := le_self_pow₀ hS1 (by omega : c₁ + 2 ≠ 0); linarith)
  have h_le_3985 : (0 : ℝ) < (S ^ (c₁ + 2))⁻¹ := inv_pos.2 (h_lt_1189 _)
  have hR : S ^ cH ≤ sc.G :=
    (pow_le_pow_right₀ hS1 (by omega : cH ≤ 3 * cH + 4 * c₁ + 60)).trans (hM.pow_le_scale_1.trans sc.cubic_splitting_bound)
  have hB : g.β * S ^ cH ≤ sc.G :=
    calc g.β * S ^ cH ≤ (g.β * S) ^ (cH + 1) := by
          rw [mul_pow]
          exact mul_le_mul (le_self_pow₀ h_le_1699 (by omega)) (pow_le_pow_right₀ hS1 (by omega)) (by positivity)
            (by positivity)
      _ ≤ (g.β * S) ^ (3 * cH + 4 * c₁ + 60) := pow_le_pow_right₀ h_le_7717 (by omega)
      _ ≤ (g.β * sc.T) ^ (3 * cH + 4 * c₁ + 60) := hpc
      _ ≤ sc.G := hM.bound_eq_trans
  have h_loc_2770 : ∀ α, siegel_uniformization_1 (X α) := siegel_uniformization_coordinate_3 hX
  have hd : ∀ α, dist ((J α).Y (X α)) ((K α).Y (X α)) ≤ 6 * (S ^ (c₁ + 2))⁻¹ := fun α =>
    PrimeLogarithm.uniform_residue_error_of_radius_le w (J α) (K α) (h_loc_2770 α) h_le_3157 hR hB h_le_3985 h_le_4587 h_le_3795 (h_le_3795.trans (by norm_num))
  obtain ⟨N, h_loc_22791⟩ : ∃ N : ℕ, N = Fintype.card σ + 1 := ⟨_, rfl⟩
  have hN1 : (1 : ℝ) ≤ N := by rw [h_loc_22791]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have hN2 : (N : ℝ) ≤ 2 * S := by rw [h_loc_22791]; push_cast; linarith
  obtain ⟨h_loc_5131, h_le_6175, h_le_4045⟩ := PrimeLogarithm.auxiliary_scale_inequalities (S := S) (A := S ^ cH) (β := g.β) (N := N)
    (Sc := S ^ c₁) (P := S ^ (c₁ + 2)) h_loc_2220 (one_le_pow₀ hS1) h_le_1699 hN1 hN2 (one_le_pow₀ hS1) (pow_add S c₁ 2)
  have h_loc_12922 : 8 * ((N : ℝ) * (S ^ cH + 2)) * (N : ℝ) ^ 3 * ((N : ℝ) * (g.β * S ^ cH) + 2000 * (N : ℝ) *
      ((N : ℝ) * (S ^ cH + 2)) * Real.log (2 * ((N : ℝ) * (S ^ cH + 2)) / (S ^ (c₁ + 2))⁻¹)) / 1 ^ 3 ≤
      sc.ω.Λ := by
    rw [one_pow, div_one]
    refine (mul_le_mul_of_nonneg_left h_le_6175 (by positivity)).trans (h_le_4045.trans ?_)
    calc g.β * ((S ^ cH) ^ 3 * S ^ c₁ * S ^ 14) = g.β * S ^ (3 * cH + c₁ + 14) := by ring
      _ ≤ g.β ^ (3 * cH + 4 * c₁ + 60) * S ^ (3 * cH + 4 * c₁ + 60) :=
          mul_le_mul (le_self_pow₀ h_le_1699 (by omega)) (pow_le_pow_right₀ hS1 (by omega)) (by positivity)
            (by positivity)
      _ = (g.β * S) ^ (3 * cH + 4 * c₁ + 60) := (mul_pow _ _ _).symm
      _ ≤ _ := hpc.trans h5
  obtain ⟨hA, -⟩ := w.finite_weighted_fiber_bound Finset.univ (N := N) (by rw [h_loc_22791, Finset.card_univ]; omega)
    (by omega) (fun α => (K α).Y (X α)) (fun _ => 1) sc.ω (R₀ := S ^ cH) (B₀ := g.β * S ^ cH)
    (e₀ := (S ^ (c₁ + 2))⁻¹) (e₁ := 1) (S := N * (S ^ cH + 2)) (fun α _ => (K α).mean _ (h_loc_2770 α))
    (fun α _ => (K α).approx _ (h_loc_2770 α)) (fun _ _ => le_rfl) (one_le_pow₀ hS1) (by positivity) h_le_3985
    (h_le_3795.trans (by norm_num)) one_pos rfl h_loc_12922
  simp only [one_smul] at hA
  have h_loc_9239 : w.invariant_approximation_element J X = prime_power_fiber_scaling_finset_sum Finset.univ fun α => (J α).Y (X α) := rfl
  have hdist : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (K α).Y (X α)) (w.invariant_approximation_element J X) ≤
      (Fintype.card σ : ℝ) * (6 * (S ^ (c₁ + 2))⁻¹) := by
    rw [h_loc_9239, dist_comm]
    refine (PrimeLogarithm.dist_finset_sum_character_le _ _ _).trans ?_
    refine (Finset.sum_le_sum fun α _ => hd α).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨y, hy, hdy⟩ := hA
  refine ⟨y, hy.mono ?_ ?_, ?_⟩
  · refine h_loc_5131.trans (le_of_eq ?_)
    ring
  · refine h_le_6175.trans (le_of_eq ?_)
    ring
  ·
    have hsplit : (S ^ (c₁ + 2))⁻¹ = (S ^ c₁)⁻¹ * S⁻¹ * S⁻¹ := by
      rw [pow_add, pow_two, mul_inv, mul_inv, mul_assoc]
    have exc_101 : 0 ≤ (S ^ c₁)⁻¹ := (inv_pos.2 (h_lt_1189 _)).le
    have h_le_6181 : S⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_loc_2220
    have analytic_condition_12 : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
    have h_le_6587 : 20 * (N : ℝ) * (S ^ (c₁ + 2))⁻¹ ≤ 40 * S * (S ^ (c₁ + 2))⁻¹ := by
      have := mul_le_mul_of_nonneg_right hN2 h_le_3985.le
      linarith
    have hcd : (Fintype.card σ : ℝ) * (6 * (S ^ (c₁ + 2))⁻¹) ≤ 6 * S * (S ^ (c₁ + 2))⁻¹ := by
      have := mul_le_mul_of_nonneg_right hσ (by positivity : (0 : ℝ) ≤ 6 * (S ^ (c₁ + 2))⁻¹)
      linarith
    have h_loc_3471 : 46 * S * (S ^ (c₁ + 2))⁻¹ = 46 * S⁻¹ * (S ^ c₁)⁻¹ := by
      rw [hsplit]
      calc 46 * S * ((S ^ c₁)⁻¹ * S⁻¹ * S⁻¹) = 46 * (S * S⁻¹) * S⁻¹ * (S ^ c₁)⁻¹ := by ring
        _ = 46 * S⁻¹ * (S ^ c₁)⁻¹ := by rw [analytic_condition_12]; ring
    have hlast : 46 * S⁻¹ * (S ^ c₁)⁻¹ ≤ (S ^ c₁)⁻¹ := by
      have := mul_le_mul_of_nonneg_right h_le_6181 exc_101
      linarith
    calc dist y (w.invariant_approximation_element J X) ≤ dist y (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (K α).Y (X α)) +
          dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (K α).Y (X α)) (w.invariant_approximation_element J X) := dist_triangle _ _ _
      _ ≤ 20 * (N : ℝ) * (S ^ (c₁ + 2))⁻¹ + (Fintype.card σ : ℝ) * (6 * (S ^ (c₁ + 2))⁻¹) :=
          add_le_add hdy hdist
      _ ≤ (S ^ c₁)⁻¹ := by linarith

end ExtendedRiemannHypothesis_1
