module

public import P.WeightedGroupProfile_M39422
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace ExtendedRiemannHypothesis_1.IntegrableSums.WeightedSum

open MeasureTheory

namespace MeasurableWeights

theorem measurable_distance_sq_extrapolation (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (distance_sq_extrapolation_bound η ψ s) := by
  unfold distance_sq_extrapolation_bound
  refine Measurable.ite (measurableSet_Ici : MeasurableSet (Set.Ici ((s : ℝ) * η))) ?_
    measurable_const
  exact (measurable_from_nat (f := ψ)).comp
    (Nat.measurable_floor.comp ((measurable_id.sub_const ((s : ℝ) * η)).div_const η))

theorem distance_extrapolation_nonneg {ψ : ℕ → ℝ} (h_ne_zero_999 : ∀ k, 0 ≤ ψ k) (η : ℝ) (s : ℕ) (u : ℝ) :
    0 ≤ distance_sq_extrapolation_bound η ψ s u := by
  unfold distance_sq_extrapolation_bound
  split_ifs
  · exact h_ne_zero_999 _
  · exact le_rfl

end MeasurableWeights

theorem profile_kernel_measurable_and_bounds {η β a Δ : ℝ} (hη : 0 < η) (h_le_2958 : η ≤ β) (h_arg_4317 : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (h_ne_zero_999 : ∀ k, 0 ≤ ψ k)
    (h_loc_23639 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) :
    Measurable (profile_kernel η β a Δ ψ) ∧
      (∀ u, 0 ≤ profile_kernel η β a Δ ψ u ∧ profile_kernel η β a Δ ψ u ≤ weighted_sequence_bound_1 η β ψ) ∧
      (∀ u, u ∉ Set.Ico a (a + Δ) → profile_kernel η β a Δ ψ u = 0) := by
  refine ⟨?_, fun u => ⟨?_, ?_⟩, fun u hu => ?_⟩
  · unfold profile_kernel
    exact (Real.measurable_exp.comp (measurable_id.div_const 2).neg).mul
      (Finset.measurable_sum _ fun s _ =>
        measurable_const.mul (MeasurableWeights.measurable_distance_sq_extrapolation η ψ s))
  · unfold profile_kernel
    exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun s _ =>
      mul_nonneg (Real.exp_pos _).le (MeasurableWeights.distance_extrapolation_nonneg h_ne_zero_999 η s u))
  · have h_loc_5629 : ∀ s ∈ admissible_scales η β a Δ,
        Real.exp (-(u / 2)) * (Real.exp ((s : ℝ) * η / 2) * distance_sq_extrapolation_bound η ψ s u) ≤
          if (s : ℝ) * η ≤ u then ψ (⌊u / η⌋₊ - s) else 0 := by
      intro s _
      unfold distance_sq_extrapolation_bound
      split_ifs with h
      · have hk : ⌊(u - (s : ℝ) * η) / η⌋₊ = ⌊u / η⌋₊ - s := by
          rw [sub_div, mul_div_cancel_right₀ _ hη.ne', Nat.floor_sub_natCast]
        rw [hk, ← mul_assoc, ← Real.exp_add]
        have he : Real.exp (-(u / 2) + (s : ℝ) * η / 2) ≤ 1 :=
          Real.exp_le_one_iff.2 (by linarith)
        exact mul_le_of_le_one_left (h_ne_zero_999 _) he
      · simp
    calc profile_kernel η β a Δ ψ u
        = ∑ s ∈ admissible_scales η β a Δ,
            Real.exp (-(u / 2)) * (Real.exp ((s : ℝ) * η / 2) * distance_sq_extrapolation_bound η ψ s u) := by
          unfold profile_kernel
          rw [Finset.mul_sum]
      _ ≤ ∑ s ∈ admissible_scales η β a Δ, if (s : ℝ) * η ≤ u then ψ (⌊u / η⌋₊ - s) else 0 :=
          Finset.sum_le_sum h_loc_5629
      _ = ∑ s ∈ (admissible_scales η β a Δ).filter (fun s : ℕ => (s : ℝ) * η ≤ u), ψ (⌊u / η⌋₊ - s) :=
          (Finset.sum_filter _ _).symm
      _ = ∑ k ∈ ((admissible_scales η β a Δ).filter (fun s : ℕ => (s : ℝ) * η ≤ u)).image
            (fun s : ℕ => ⌊u / η⌋₊ - s), ψ k := by
          rw [Finset.sum_image]
          intro x hx y hy hxy
          have hx' := (Finset.mem_filter.1 hx).2
          have hy' := (Finset.mem_filter.1 hy).2
          have hxn : x ≤ ⌊u / η⌋₊ := Nat.le_floor ((le_div_iff₀ hη).2 hx')
          have h_loc_7254 : y ≤ ⌊u / η⌋₊ := Nat.le_floor ((le_div_iff₀ hη).2 hy')
          simp only at hxy
          omega
      _ ≤ weighted_sequence_bound_1 η β ψ := by
          unfold weighted_sequence_bound_1
          rw [← Finset.sum_filter_of_ne (p := fun k => k < ⌊β / η⌋₊ + 1) ?_]
          · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => h_ne_zero_999 k
            intro k hk
            exact Finset.mem_range.2 (Finset.mem_filter.1 hk).2
          · intro k _ hk
            by_contra hlt
            apply hk
            apply h_loc_23639
            have h1 : β / η < k := lt_of_lt_of_le (Nat.lt_floor_add_one _)
              (by exact_mod_cast not_lt.1 hlt)
            have h2 : β < k * η := (div_lt_iff₀ hη).1 h1
            nlinarith
  · unfold profile_kernel
    rw [Finset.sum_eq_zero, mul_zero]
    intro s hs
    simp only [admissible_scales, Finset.mem_filter] at hs
    obtain ⟨-, hs1, det_eq_weight_two_minor⟩ := hs
    rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hu
    unfold distance_sq_extrapolation_bound
    split_ifs with h
    · rcases hu with hu | hu
      · linarith
      · have hfl := Nat.lt_floor_add_one ((u - (s : ℝ) * η) / η)
        have h3 : u - (s : ℝ) * η < ((⌊(u - (s : ℝ) * η) / η⌋₊ : ℝ) + 1) * η :=
          (div_lt_iff₀ hη).1 hfl
        rw [h_loc_23639 _ (by linarith), mul_zero]
    · rw [mul_zero]

end ExtendedRiemannHypothesis_1.IntegrableSums.WeightedSum
