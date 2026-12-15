module

public import P.ExistsLipschitzSequenceProfile_M42408
public import P.EqOfContinuousAtOffThreePoints_M85263

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology NumberField


theorem exists_differentiable_prime_correction {Γ : Type*} [Fintype Γ] [Nonempty Γ] {sh : Γ → ℕ → ℝ}
    (h_loc_20222 : measure_profile_condition sh) {𝒬 : Set ℕ} (coordinate_pairing : reciprocal_sum_power_interval_condition 𝒬) {δ : ℝ} (hδ : 0 < δ) (prime_measure_eq_3 : δ ≤ 1 / 2)
    (h : shift_density_condition sh 𝒬 δ) (c : Γ) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (sh c p * Real.log p : ℂ) * (p : ℂ) ^ (-w) -
        1 / (Fintype.card Γ : ℂ) / (w - 1) := by
  obtain ⟨ℓ, hℓ⟩ := exists_integrable_class_profile h_loc_20222 coordinate_pairing hδ prime_measure_eq_3 h c
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hα : (0 : ℝ) ≤ 1 / Fintype.card Γ := by positivity
  have hα' : (1 : ℝ) / Fintype.card Γ ≤ 1 := by
    rw [div_le_one hn]
    exact_mod_cast Fintype.card_pos
  obtain ⟨u, hu, hu'⟩ := exists_differentiable_transform (h_loc_20222.1 c) (h_loc_20222.finite_place_le_one_of_mem c) hα hα'
    hδ hℓ
  refine ⟨u, hu, fun w hw => ?_⟩
  rw [hu' w hw]
  push_cast
  rfl

end com_125
