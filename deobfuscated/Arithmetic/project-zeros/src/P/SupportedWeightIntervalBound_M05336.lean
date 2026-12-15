module

public import P.WeightedGroupProfile_M39422

@[expose] public section

namespace ExtendedRiemannHypothesis_1.IntegrableSums.WeightedSum

open MeasureTheory

theorem supported_weight_interval_bound {η β a Δ : ℝ} (hη : 0 < η) (h_le_2958 : η ≤ β) (h_arg_4317 : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (h_ne_zero_999 : ∀ k, 0 ≤ ψ k)
    (h_loc_23639 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) (u : ℝ) (hu1 : a + β ≤ u) (hu2 : u ≤ a + Δ - β - η) :
    (1 - β) * weighted_sequence_bound_1 η β ψ ≤ profile_kernel η β a Δ ψ u := by
  have h_ne_zero_1056 : 0 < β := lt_of_lt_of_le hη h_le_2958
  have hu0 : 0 ≤ u := by linarith
  set m := ⌊u / η⌋₊ with hm
  have hm1 : (m : ℝ) * η ≤ u := by
    have h := Nat.floor_le (div_nonneg hu0 hη.le)
    rw [← hm] at h
    calc (m : ℝ) * η ≤ u / η * η := mul_le_mul_of_nonneg_right h hη.le
      _ = u := div_mul_cancel₀ u hη.ne'
  have par_101 : u < ((m : ℝ) + 1) * η := by
    have h := Nat.lt_floor_add_one (u / η)
    rw [← hm] at h
    calc u = u / η * η := (div_mul_cancel₀ u hη.ne').symm
      _ < ((m : ℝ) + 1) * η := mul_lt_mul_of_pos_right h hη
  set K := (Finset.range (⌊β / η⌋₊ + 1)).filter (fun k => ψ k ≠ 0) with hK
  have h_le_2489 : ∀ k ∈ K, ((k : ℝ) + 1) * η ≤ β := by
    intro k hk
    have hk' := (Finset.mem_filter.1 hk).2
    by_contra h
    exact hk' (h_loc_23639 k (lt_of_not_ge h))
  have global_bound_of_local_estimates_1 : ∀ k ∈ K, k < m := by
    intro k hk
    have h1 : ((k : ℝ) + 1) * η < ((m : ℝ) + 1) * η := by linarith [h_le_2489 k hk]
    have h2 := lt_of_mul_lt_mul_right h1 hη.le
    have h3 : (k : ℝ) < m := by linarith
    exact_mod_cast h3
  have hcast : ∀ k ∈ K, ((m - k : ℕ) : ℝ) = m - k := fun k hk => Nat.cast_sub (global_bound_of_local_estimates_1 k hk).le
  have hei_109 : ∀ k ∈ K, (k : ℝ) * η ≤ u - ((m - k : ℕ) : ℝ) * η := by
    intro k hk
    rw [hcast k hk]
    have : ((m : ℝ) - k) * η = m * η - k * η := by ring
    linarith
  have height_linear_forms_le : ∀ k ∈ K, u - ((m - k : ℕ) : ℝ) * η < ((k : ℝ) + 1) * η := by
    intro k hk
    rw [hcast k hk]
    have : ((m : ℝ) - k) * η = m * η - k * η := by ring
    have : ((m : ℝ) + 1) * η = m * η + η := by ring
    have : ((k : ℝ) + 1) * η = k * η + η := by ring
    linarith
  have hcol : ∀ k ∈ K, distance_sq_extrapolation_bound η ψ (m - k) u = ψ k := by
    intro k hk
    have matrix_comparison_of_local_data : (0 : ℝ) ≤ (k : ℝ) * η := mul_nonneg (Nat.cast_nonneg k) hη.le
    unfold distance_sq_extrapolation_bound
    rw [if_pos (by linarith [hei_109 k hk])]
    congr 1
    rw [Nat.floor_eq_iff (div_nonneg (by linarith [hei_109 k hk]) hη.le), le_div_iff₀ hη,
      div_lt_iff₀ hη]
    exact ⟨hei_109 k hk, height_linear_forms_le k hk⟩
  have hmem : ∀ k ∈ K, m - k ∈ admissible_scales η β a Δ := by
    intro k hk
    have h_lt_554 : ((m - k : ℕ) : ℝ) * η ≤ u := by
      have := hei_109 k hk
      have : (0 : ℝ) ≤ (k : ℝ) * η := mul_nonneg (Nat.cast_nonneg k) hη.le
      linarith
    unfold admissible_scales
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_, by linarith⟩
    · have h1 : m ≤ ⌊(a + Δ) / η⌋₊ :=
        Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hη.le)
      have h2 := Nat.floor_le_ceil ((a + Δ) / η)
      omega
    · linarith [height_linear_forms_le k hk, h_le_2489 k hk]
  have hinj : Set.InjOn (fun k => m - k) (K : Set ℕ) := by
    intro shifted_commutator_sandwich_eq_zero val_151 mul_106 valuation_condition_of_analytic_hypotheses h
    have := global_bound_of_local_estimates_1 shifted_commutator_sandwich_eq_zero val_151
    have := global_bound_of_local_estimates_1 mul_106 valuation_condition_of_analytic_hypotheses
    simp only at h
    omega
  have hsub : K.image (fun k => m - k) ⊆ admissible_scales η β a Δ := by
    intro s hs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
    exact hmem k hk
  have house_nonneg_1 : ∀ s ∈ admissible_scales η β a Δ, s ∉ K.image (fun k => m - k) →
      0 ≤ Real.exp ((s : ℝ) * η / 2) * distance_sq_extrapolation_bound η ψ s u := by
    intro s _ _
    refine mul_nonneg (Real.exp_pos _).le ?_
    unfold distance_sq_extrapolation_bound
    split_ifs
    · exact h_ne_zero_999 _
    · exact le_rfl
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub house_nonneg_1
  rw [Finset.sum_image hinj] at hsum
  have h_loc_9611 : weighted_sequence_bound_1 η β ψ = ∑ k ∈ K, ψ k := by
    rw [weighted_sequence_bound_1, hK, Finset.sum_filter_ne_zero]
  unfold profile_kernel
  calc (1 - β) * weighted_sequence_bound_1 η β ψ = ∑ k ∈ K, (1 - β) * ψ k := by rw [h_loc_9611, Finset.mul_sum]
    _ ≤ ∑ k ∈ K, Real.exp (-(u / 2)) *
          (Real.exp (((m - k : ℕ) : ℝ) * η / 2) * distance_sq_extrapolation_bound η ψ (m - k) u) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [hcol k hk, ← mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_right ?_ (h_ne_zero_999 k)
        have h1 := Real.add_one_le_exp (-(u / 2) + ((m - k : ℕ) : ℝ) * η / 2)
        have h2 := height_linear_forms_le k hk
        have h3 := h_le_2489 k hk
        linarith
    _ = Real.exp (-(u / 2)) * ∑ k ∈ K,
          Real.exp (((m - k : ℕ) : ℝ) * η / 2) * distance_sq_extrapolation_bound η ψ (m - k) u := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-(u / 2)) * ∑ s ∈ admissible_scales η β a Δ,
          Real.exp ((s : ℝ) * η / 2) * distance_sq_extrapolation_bound η ψ s u :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le

end ExtendedRiemannHypothesis_1.IntegrableSums.WeightedSum
