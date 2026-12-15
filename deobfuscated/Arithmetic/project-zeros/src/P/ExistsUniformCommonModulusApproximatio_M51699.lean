module
public import P.RationalMatrixAlgebraConditions_M09698
public import P.DomainWeightFiberBound_M34272

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ResidueSums_1.MatrixMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem exists_uniform_common_modulus_approximation : ∃ C₀ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ) (C : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter → C₀ ≤ C →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → ∀ v : marked_geometric_fiber,
      FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N))) ((R : ℝ) / ϖ) (sc.T)⁻¹ := by
  refine ⟨8, 1, ?_⟩
  intro c hc w sc g _ ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter C h_loc_18029 hC 𝓔 hinj valuation_range h_loc_7091 h_loc_15062 R hR1 v
  have hΘ : (100 : ℝ) ≤ Θ := h_loc_18029.hundred_le_theta
  have hm1 : 1 ≤ m := h_loc_18029.one_le_m
  have h_le_2578 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h_loc_10017 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_loc_18029.index_le_radius) h_loc_18029.r_le
  have h_loc_6687 : (κ : ℝ) ≤ Θ := h_loc_18029.kappa_le_theta
  have h_loc_8039 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hϖ : 0 < (ϖ : ℝ) := by
    rw [h_loc_18029.radius_eq_scaled_exp]
    have := g.beta_condition
    positivity
  have h_loc_1703 : (8 : ℝ) ≤ C := by exact_mod_cast hC
  have h_loc_3903 : Real.log sc.T ≤ Θ := by
    have hε0 : 0 < ε := h_loc_18029.ε_pos
    have congruent_one_pow : ε ≤ 1 / 10 := h_loc_18029.epsilon_le_one_div_hundred
    have h_loc_9582 : (1 : ℝ) ≤ (C : ℝ) / ε := by rw [le_div_iff₀ hε0]; linarith
    have hp : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ r := one_le_pow₀ h_loc_9582
    have hme_102 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
    have hN := h_loc_18029.eight_le_level
    have h_le_5949 : sc.T ≤ (N : ℝ) := by
      have : sc.T ^ c ≤ ((C : ℝ) / ε) ^ r * sc.T ^ c := le_mul_of_one_le_left (by positivity) hp
      linarith
    exact (Real.log_le_log adj_101 h_le_5949).trans h_loc_18029.log_le_theta
  set h_loc_22878 : ℝ := max valuation_range 1 with h_loc_16804
  have h1 : 1 ≤ h_loc_22878 := le_max_right _ _
  have hR' : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ h_loc_22878 := fun x α => (h_loc_7091 x α).trans (le_max_left _ _)
  set σ : ℝ := 2 * Θ ^ 2 with h_arg_14565
  have hσ : 1 ≤ σ := by nlinarith
  have h_lt_1193 : (κ : ℝ) * (m + 1) * Real.log (3 * h_loc_22878) ≤ σ ^ 2 := by
    have h_loc_10335 : Real.log h_loc_22878 ≤ Θ ^ 2 := by
      rcases le_total valuation_range 1 with h | h
      · rw [h_loc_16804, max_eq_right h, Real.log_one]; positivity
      · rw [h_loc_16804, max_eq_left h]; exact h_loc_15062
    have h_loc_12444 : Real.log (3 * h_loc_22878) ≤ Θ ^ 2 + 2 := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hlo_200 : 0 ≤ Real.log (3 * h_loc_22878) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul h_loc_6687 (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * h_loc_22878) ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) :=
      mul_le_mul e1 h_loc_12444 hlo_200 (by positivity)
    have f1 : Θ * (Θ + 1) ≤ 2 * Θ ^ 2 := by nlinarith
    have f2 : Θ ^ 2 + 2 ≤ 2 * Θ ^ 2 := by nlinarith
    have spe_100 : Θ * (Θ + 1) * (Θ ^ 2 + 2) ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) :=
      mul_le_mul f1 f2 (by positivity) (by positivity)
    have finite_prime_condition_of_max_valuation_diff : (2 * Θ ^ 2) * (2 * Θ ^ 2) = σ ^ 2 := by rw [h_arg_14565]; ring
    linarith
  have he0 : 0 < (sc.T)⁻¹ := inv_pos.mpr adj_101
  have he1 : (sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  set δ : ℝ := (sc.T)⁻¹ / (4 * m) with h_arg_13908
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [h_arg_13908, div_le_one (by positivity)]; nlinarith
  have h := ExtendedRiemannHypothesis_1.rooted_direction_relation.domain_weight_fiber_bound (w := w) hinj h1 hR' v (bounded_weighted_family_estimate v) hσ h_lt_1193 hδ hδ₁
  have h_loc_8932 : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [bounded_weighted_family_estimate]
  have h_loc_24998 : (0 : ℝ) ≤ ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) := (bounded_weighted_family_estimate v).2
  have hL : Real.log (σ / δ) = Real.log σ + Real.log (4 * m) + Real.log sc.T := by
    have : σ / δ = σ * (4 * m) / (sc.T)⁻¹ := by rw [h_arg_13908]; field_simp
    rw [this, Real.log_div (by positivity) he0.ne', Real.log_mul (by positivity) (by positivity), Real.log_inv]
    ring
  have h_loc_9039 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h_lt_43 : Real.log (4 * m) ≤ 4 * m - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h_le_1332 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have h_le_6344 : 0 ≤ Real.log (4 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have h_ne_zero_849 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have hA : 1 + Real.log (σ / δ) ≤ 3 * Θ ^ 2 := by
    rw [hL]; rw [h_arg_14565] at h_loc_9039; nlinarith
  have hrange : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ := by
    have shifted_commutator_sandwich_eq_zero : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (3 * Θ ^ 2) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have h_ne_zero_861 : 0 ≤ 1 + Real.log (σ / δ) := by rw [hL]; positivity
    have mul_106 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (3 * Θ ^ 2)) :=
      mul_le_mul h_loc_10017 shifted_commutator_sandwich_eq_zero (by positivity) (by positivity)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤
        4 * (Θ * (20 * σ * (3 * Θ ^ 2))) :=
      mul_le_mul h_loc_8932 mul_106 (by positivity) (by norm_num)
    have scaled_product_le_scaled_sq : 4 * (Θ * (20 * σ * (3 * Θ ^ 2))) = 480 * Θ ^ 5 := by rw [h_arg_14565]; ring
    have connected_invariant_open_comparison : 480 * Θ ^ 5 ≤ Θ ^ 8 := by
      have : (480 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 3]
      have h5 : (0 : ℝ) ≤ Θ ^ 5 := by positivity
      calc 480 * Θ ^ 5 ≤ Θ ^ 3 * Θ ^ 5 := mul_le_mul_of_nonneg_right this h5
        _ = Θ ^ 8 := by ring
    have card_orthogonal_set_le : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
      rw [le_div_iff₀ hϖ]
      have ten_101 : Θ ^ 8 ≤ Θ ^ C := pow_le_pow_right₀ (by linarith) hC
      have := mul_le_mul_of_nonneg_right ten_101 hϖ.le
      linarith
    linarith
  have hlo_101 : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * (m * δ) ≤ (sc.T)⁻¹ := by
    have : (m : ℝ) * δ = (sc.T)⁻¹ / 4 := by rw [h_arg_13908]; field_simp
    rw [this]; nlinarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, filtration_level_condition.mono hu hrange, hd.trans hlo_101⟩

end ExtendedRiemannHypothesis_1.Filter.ResidueSums_1.MatrixMeasure_2
