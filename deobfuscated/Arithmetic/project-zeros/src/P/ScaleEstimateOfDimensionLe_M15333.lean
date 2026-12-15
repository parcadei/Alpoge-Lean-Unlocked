module
public import P.ExistsUniformBallExponent_M02168
public import P.DomainWeightFiberBound_M34272

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1.ResidueClasses_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem scale_estimate_of_dimension_le {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {κ m N C : ℕ} [NeZero N] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)}
    {ϖ : ℝ≥0} {R : ℕ} {Θ : ℝ} (hΘ : 100 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (hm1 : 1 ≤ m)
    (hC : 8 ≤ C) (h_loc_16224 : (C : ℝ) ≤ Θ) (hϖ : 0 < (ϖ : ℝ)) (hR : (ϖ : ℝ) * Θ ^ C ≤ R)
    (hinj : Function.Injective (domain_weight_vector 𝓔 N))
    (noe_100 : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) (h_le_5243 : Real.log N ≤ Θ)
    (h_loc_3903 : Real.log sc.T ≤ Θ) (v : marked_geometric_fiber) :
    FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N))) ((R : ℝ) / ϖ) (sc.T)⁻¹ := by
  have h_le_2578 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h_loc_8039 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have h_loc_6797 : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos h_le_3767
  have h_le_5446 : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith)
  obtain ⟨A, h_arg_14139⟩ : ∃ A : ℝ, A = (N : ℝ) * Θ ^ m * Θ ^ (2 * C) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    have h1 : (1 : ℝ) ≤ Θ ^ m := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ Θ ^ (2 * C) := one_le_pow₀ (by linarith)
    rw [h_arg_14139]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 h1) h2
  have hR' : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ A + 1 := by
    intro x α
    refine (noe_100 x α).trans ?_
    have mem_of_coeff_mem : (C : ℝ) ^ m ≤ Θ ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_16224 m
    have h_le_3811 : (κ : ℝ) * m ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul hκ hm (Nat.cast_nonneg _) (by linarith)
    have h_loc_8891 : ((κ : ℝ) * m) ^ C ≤ Θ ^ (2 * C) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h_le_3811 C
    have : (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ≤ A := by
      rw [h_arg_14139]; gcongr
    linarith
  have h1 : (1 : ℝ) ≤ A + 1 := by linarith
  have h_le_2791 : Real.log (3 * (A + 1)) ≤ 4 * Θ ^ 2 := by
    have e1 : 3 * (A + 1) ≤ 6 * A := by linarith
    have e2 : Real.log (3 * (A + 1)) ≤ Real.log (6 * A) := Real.log_le_log (by positivity) e1
    have spe_100 : Real.log (6 * A) = Real.log 6 + Real.log N + m * Real.log Θ + (2 * C : ℕ) * Real.log Θ := by
      rw [h_arg_14139, show (6 : ℝ) * (N * Θ ^ m * Θ ^ (2 * C)) = 6 * N * Θ ^ m * Θ ^ (2 * C) by ring,
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    have finite_prime_condition_of_max_valuation_diff : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have integral_polynomial_hypothesis_of_aux_conditions : (m : ℝ) * Real.log Θ ≤ Θ * Θ := mul_le_mul hm (by linarith) h_le_5446 (by linarith)
    have eval_zero_combination_eq_sq : ((2 * C : ℕ) : ℝ) * Real.log Θ ≤ (2 * Θ) * Θ := by
      push_cast; exact mul_le_mul (by linarith) (by linarith) h_le_5446 (by linarith)
    have h_loc_14860 : Θ + 5 ≤ Θ ^ 2 := by nlinarith only [hΘ]
    linarith
  obtain ⟨σ, h_arg_14565⟩ : ∃ σ : ℝ, σ = 3 * Θ ^ 2 := ⟨_, rfl⟩
  have hσ : 1 ≤ σ := by rw [h_arg_14565]; nlinarith only [hΘ]
  have h_lt_1193 : (κ : ℝ) * (m + 1) * Real.log (3 * (A + 1)) ≤ σ ^ 2 := by
    have hlo_200 : 0 ≤ Real.log (3 * (A + 1)) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hκ (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * (A + 1)) ≤ Θ * (2 * Θ) * (4 * Θ ^ 2) :=
      mul_le_mul e1 h_le_2791 hlo_200 (by positivity)
    have spe_100 : Θ * (2 * Θ) * (4 * Θ ^ 2) ≤ σ ^ 2 := by rw [h_arg_14565]; nlinarith only [pow_pos h_le_3767 4]
    linarith
  have he0 : 0 < (sc.T)⁻¹ := inv_pos.mpr adj_101
  have he1 : (sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  obtain ⟨δ, h_arg_13908⟩ : ∃ δ : ℝ, δ = (sc.T)⁻¹ / (4 * m) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [h_arg_13908]; positivity
  have hδ₁ : δ ≤ 1 := by
    rw [h_arg_13908, div_le_one (by positivity)]; linarith
  have h := ExtendedRiemannHypothesis_1.rooted_direction_relation.domain_weight_fiber_bound (w := w) hinj h1 hR' v (bounded_weighted_family_estimate v) hσ h_lt_1193 hδ hδ₁
  have h_loc_8932 : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [bounded_weighted_family_estimate]
  have h_loc_24998 : (0 : ℝ) ≤ ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) := (bounded_weighted_family_estimate v).2
  have hL : Real.log (σ / δ) = Real.log σ + Real.log (4 * m) + Real.log sc.T := by
    have : σ / δ = σ * (4 * m) / (sc.T)⁻¹ := by rw [h_arg_13908]; field_simp
    rw [this, Real.log_div (by positivity) he0.ne', Real.log_mul (by positivity) (by positivity), Real.log_inv]
    ring
  have h_loc_9039 : Real.log σ ≤ 2 + 2 * Θ := by
    rw [h_arg_14565, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    push_cast; linarith
  have h_lt_43 : Real.log (4 * m) ≤ 4 * m - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h_le_1332 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have h_le_6344 : 0 ≤ Real.log (4 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have h_ne_zero_849 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have hA' : 1 + Real.log (σ / δ) ≤ 8 * Θ := by rw [hL]; linarith
  have hrange : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ := by
    have shifted_commutator_sandwich_eq_zero : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (8 * Θ) :=
      mul_le_mul_of_nonneg_left hA' (by positivity)
    have mul_106 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (8 * Θ)) :=
      mul_le_mul hm shifted_commutator_sandwich_eq_zero (by rw [hL]; positivity) (by positivity)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ 4 * (Θ * (20 * σ * (8 * Θ))) :=
      mul_le_mul h_loc_8932 mul_106 (by rw [hL]; positivity) (by norm_num)
    have scaled_product_le_scaled_sq : 4 * (Θ * (20 * σ * (8 * Θ))) = 1920 * Θ ^ 4 := by rw [h_arg_14565]; ring
    have connected_invariant_open_comparison : 1920 * Θ ^ 4 ≤ Θ ^ 8 := by
      have : (1920 : ℝ) ≤ Θ ^ 4 := (by norm_num : (1920 : ℝ) ≤ 100 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hΘ 4)
      have h4 : (0 : ℝ) ≤ Θ ^ 4 := by positivity
      calc 1920 * Θ ^ 4 ≤ Θ ^ 4 * Θ ^ 4 := mul_le_mul_of_nonneg_right this h4
        _ = Θ ^ 8 := by ring
    have card_orthogonal_set_le : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
      rw [le_div_iff₀ hϖ]
      have ten_101 : Θ ^ 8 ≤ Θ ^ C := pow_le_pow_right₀ (by linarith) hC
      have := mul_le_mul_of_nonneg_right ten_101 hϖ.le
      linarith
    linarith
  have hlo_101 : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * (m * δ) ≤ (sc.T)⁻¹ := by
    have : (m : ℝ) * δ = (sc.T)⁻¹ / 4 := by rw [h_arg_13908]; field_simp
    rw [this]
    calc ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * ((sc.T)⁻¹ / 4) ≤ 4 * ((sc.T)⁻¹ / 4) := mul_le_mul_of_nonneg_right h_loc_8932 (by positivity)
      _ = (sc.T)⁻¹ := by ring
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, filtration_level_condition.mono hu hrange, hd.trans hlo_101⟩

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1.ResidueClasses_1
