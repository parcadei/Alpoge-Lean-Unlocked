module
public import P.ConjugateProjectorIntertwining_M38376
public import P.LipschitzCutoff_M63198
public import P.RationalUltrascale_M24752
public import P.UniformBoundOfMonicFamily_M54104
public import P.LogAbsSubNegLe_M84118
public import P.TwoIntervalWeightBound_M87932

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace com_125

open LogarithmicIntegral_1 in
theorem lipschitz_cutoff_ball_estimate {e : ℝ → ℝ} (he : LipschitzCutoff (1 / 20) e) (g : FiniteSetWithZeroAndFinset) {A m : ℕ} (hA : 1 ≤ A) (hm : 2 ≤ m) {j₀ M a : ℝ} (degree_budget : 0 < j₀) (hM : 8 * j₀ ≤ M)
    (ha : 8 * M ≤ a) (hβ : g.β ≤ j₀ / 3) (hK : 2 * a ≤ g.β * Real.exp (g.K * g.η))
    (hη : g.η ≤ ((m : ℝ) ^ 40)⁻¹) :
    let h₀ : ℝ := ((m : ℝ) ^ 40)⁻¹
    let β' : ℝ := j₀ / 2
    let j₂ : ℤ := ⌊Real.log (M / β') / h₀⌋
    let j₃ : ℤ := ⌊Real.log (a / β') / h₀⌋
    let h_loc_17250 : ℝ → ℝ := log_interval_term e (1 / 20) h₀ β' 0 j₂
    let h_loc_20068 : ℝ → ℝ := log_interval_term e (1 / 20) h₀ β' j₂ j₃
    ∃ (iA is_term_binary_apply : ℕ → ℕ),
      (∀ α < A, iA α ≤ is_term_binary_apply α ∧ is_term_binary_apply α ≤ g.K ∧
        0.8 * M ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) ≤ 1.3 * M * Real.exp g.η ∧
        0.8 * a ≤ g.β * Real.exp (is_term_binary_apply α * g.η) ∧ g.β * Real.exp (is_term_binary_apply α * g.η) ≤ 1.3 * a * Real.exp g.η) ∧
      ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi (0 : ℝ),
          (conjugate_projector_intertwining A α (h_loc_20068 μ) - g.ball_pair_weight (iA α) (is_term_binary_apply α) 0 μ) ^ 2 / μ ≤ 2 + 4 * A * g.η ∧
      A * ∫ μ in Set.Ioi (0 : ℝ), h_loc_20068 μ ≤ ∑ α ∈ Finset.range A, g.β * Real.exp (is_term_binary_apply α * g.η) + 2 * a ∧
      ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi j₀,
          (conjugate_projector_intertwining A (A - 1 - α) (h_loc_17250 μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ ≤
        2 + 2 * A * g.η ∧
      ∀ μ, μ ≤ j₀ / 3 → h_loc_17250 μ = 0 := by
  intro h₀ β' j₂ j₃ h_loc_17250 h_loc_20068
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hh : 0 < h₀ := by show 0 < ((m : ℝ) ^ 40)⁻¹; positivity
  have hh' : h₀ ≤ 1 / 40000 := by
    show ((m : ℝ) ^ 40)⁻¹ ≤ 1 / 40000
    have hlo_139 : (40000 : ℝ) ≤ (m : ℝ) ^ 40 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hm' 40)
    rw [one_div]
    exact inv_anti₀ (by norm_num) hlo_139
  have hβ' : 0 < β' := by show 0 < j₀ / 2; positivity
  have h_loc_14420 : j₀ = 2 * β' := by show j₀ = 2 * (j₀ / 2); ring
  have first_period_eq : 0 < M := by linarith
  have ha0 : 0 < a := by linarith
  have h_lt_389 := g.beta_condition
  have h_mem_1242 := g.inv_sq_pos
  have h_loc_186 := g.scale_eq_4
  have h_le_4759 : Real.exp g.η ≤ 10 / 9 := exp_le_ten_ninths (by linarith)
  have hρ := log_scale_index_mul_le hh
  have h_lt_505 : (0 : ℝ) ≤ (log_scale_index (1 / 20) h₀ : ℝ) := Nat.cast_nonneg _
  have h_loc_13758 : β' * Real.exp (Real.log (M / β')) = M := by
    rw [Real.exp_log (div_pos first_period_eq hβ')]; field_simp
  have h_loc_2332 : β' * Real.exp (Real.log (a / β')) = a := by
    rw [Real.exp_log (div_pos ha0 hβ')]; field_simp
  have hj₂ : (j₂ : ℝ) ≤ Real.log (M / β') / h₀ := Int.floor_le _
  have h_lt_1340 : Real.log (M / β') / h₀ < (j₂ : ℝ) + 1 := Int.lt_floor_add_one _
  have hj₃ : (j₃ : ℝ) ≤ Real.log (a / β') / h₀ := Int.floor_le _
  have h_lt_1253 : Real.log (a / β') / h₀ < (j₃ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hh] at hj₂ hj₃
  rw [div_lt_iff₀ hh, add_mul, one_mul] at h_lt_1340 h_lt_1253
  have h_loc_23854 : 15 / 16 ≤ Real.log (M / β') := by
    have h_lt_382 : (16 : ℝ) ≤ M / β' := by rw [le_div_iff₀ hβ']; linarith
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < M / β' by positivity)
    have h2 : (M / β')⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_lt_382
    linarith
  have h_le_3234 : Real.log (M / β') + 7 / 8 ≤ Real.log (a / β') := by
    have e : a / β' = a / M * (M / β') := by field_simp
    have h_loc_9582 : (8 : ℝ) ≤ a / M := by rw [le_div_iff₀ first_period_eq]; linarith
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < a / M by positivity)
    have h2 : (a / M)⁻¹ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_loc_9582
    rw [e, Real.log_mul (by positivity) (by positivity)]
    linarith
  have weight_difference_bound : j₂ + (log_scale_index (1 / 20) h₀ : ℤ) < j₃ - log_scale_index (1 / 20) h₀ := by
    have : ((j₂ + log_scale_index (1 / 20) h₀ : ℤ) : ℝ) < ((j₃ - log_scale_index (1 / 20) h₀ : ℤ) : ℝ) := by
      push_cast
      by_contra hc
      push Not at hc
      have := mul_le_mul_of_nonneg_right hc hh.le
      rw [sub_mul, add_mul] at this
      linarith
    exact_mod_cast this
  have h_loc_20569 : 0 ≤ j₂ := by
    have : (0 : ℝ) ≤ j₂ := by
      by_contra hc
      push Not at hc
      have := mul_neg_of_neg_of_pos hc hh
      linarith
    exact_mod_cast this
  have hj₂₃ : j₂ ≤ j₃ := by omega
  have h_loc_19753 : ∀ s : ℤ, j₂ - (log_scale_index (1 / 20) h₀ : ℤ) ≤ s → s ≤ j₂ + log_scale_index (1 / 20) h₀ →
      9 / 10 * M ≤ β' * Real.exp (s * h₀) ∧ β' * Real.exp (s * h₀) ≤ 10 / 9 * M := by
    intro s h1 h2
    have h_loc_21736 : (j₂ : ℝ) - (log_scale_index (1 / 20) h₀ : ℝ) ≤ s := by exact_mod_cast h1
    have h2' : (s : ℝ) ≤ (j₂ : ℝ) + (log_scale_index (1 / 20) h₀ : ℝ) := by exact_mod_cast h2
    have m1 := mul_le_mul_of_nonneg_right h_loc_21736 hh.le
    have dot_product_singleton_words := mul_le_mul_of_nonneg_right h2' hh.le
    rw [sub_mul] at m1
    rw [add_mul] at dot_product_singleton_words
    exact exp_window_bounds hβ' h_loc_13758 (by linarith) (by linarith)
  have h_loc_18857 : ∀ s : ℤ, j₃ - (log_scale_index (1 / 20) h₀ : ℤ) ≤ s → s ≤ j₃ + log_scale_index (1 / 20) h₀ →
      9 / 10 * a ≤ β' * Real.exp (s * h₀) ∧ β' * Real.exp (s * h₀) ≤ 10 / 9 * a := by
    intro s h1 h2
    have h_loc_21736 : (j₃ : ℝ) - (log_scale_index (1 / 20) h₀ : ℝ) ≤ s := by exact_mod_cast h1
    have h2' : (s : ℝ) ≤ (j₃ : ℝ) + (log_scale_index (1 / 20) h₀ : ℝ) := by exact_mod_cast h2
    have m1 := mul_le_mul_of_nonneg_right h_loc_21736 hh.le
    have dot_product_singleton_words := mul_le_mul_of_nonneg_right h2' hh.le
    rw [sub_mul] at m1
    rw [add_mul] at dot_product_singleton_words
    exact exp_window_bounds hβ' h_loc_2332 (by linarith) (by linarith)
  have h_loc_23346 : ∀ s t : ℤ, s ≤ t → β' * Real.exp (s * h₀) ≤ β' * Real.exp (t * h₀) := fun s t hst =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hst) hh.le)) hβ'.le
  have hpq : ∀ α : ℕ, ∃ p q : ℤ, α < A → (j₂ - (log_scale_index (1 / 20) h₀ : ℤ) ≤ p ∧
      p ≤ j₂ + log_scale_index (1 / 20) h₀ ∧ j₃ - (log_scale_index (1 / 20) h₀ : ℤ) ≤ q ∧
      q ≤ j₃ + log_scale_index (1 / 20) h₀ ∧ ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * h_loc_20068 μ ↔
        β' * Real.exp (p * h₀) ≤ μ ∧ μ < β' * Real.exp (q * h₀))) := by
    intro α
    by_cases hα : α < A
    · obtain ⟨p, q, h⟩ := exists_log_grid_index he hh hh' hβ' weight_difference_bound hα
      exact ⟨p, q, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hα⟩
  choose p q hpq using hpq
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ α, u α = β' * Real.exp (p α * h₀) := ⟨_, fun _ => rfl⟩
  obtain ⟨v, wed_100⟩ : ∃ v : ℕ → ℝ, ∀ α, v α = β' * Real.exp (q α * h₀) := ⟨_, fun _ => rfl⟩
  have hu1 : ∀ α < A, 9 / 10 * M ≤ u α ∧ u α ≤ 10 / 9 * M := fun α hα => by
    rw [hu]; exact h_loc_19753 _ (hpq α hα).1 (hpq α hα).2.1
  have hv1 : ∀ α < A, 9 / 10 * a ≤ v α ∧ v α ≤ 10 / 9 * a := fun α hα => by
    rw [wed_100]; exact h_loc_18857 _ (hpq α hα).2.2.1 (hpq α hα).2.2.2.1
  have hI : ∀ α < A, ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * h_loc_20068 μ ↔ u α ≤ μ ∧ μ < v α) :=
    fun α hα μ hμ => by rw [hu, wed_100]; exact (hpq α hα).2.2.2.2 μ hμ
  have h_loc_9170 : ∀ α < A, β' * Real.exp (((j₃ - log_scale_index (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ v α :=
    fun α hα => by rw [wed_100]; exact h_loc_23346 _ _ (hpq α hα).2.2.1
  have h_mem_1330 : ∀ α < A, g.β ≤ u α := fun α hα => by linarith [(hu1 α hα).1]
  have huv : ∀ α < A, u α ≤ v α := fun α hα => by linarith [(hu1 α hα).2, (hv1 α hα).1]
  have h_lt_89 : ∀ α < A, 0 < u α := fun α hα => by linarith [h_mem_1330 α hα]
  have h_lt_791 : ∀ α < A, 0 < v α := fun α hα => by linarith [h_mem_1330 α hα, huv α hα]
  obtain ⟨iA, h_loc_1265⟩ : ∃ iA : ℕ → ℕ, ∀ α, iA α = ⌈Real.log (u α / g.β) / g.η⌉₊ := ⟨_, fun _ => rfl⟩
  obtain ⟨is_term_binary_apply, htA⟩ : ∃ is_term_binary_apply : ℕ → ℕ, ∀ α, is_term_binary_apply α = ⌈Real.log (v α / g.β) / g.η⌉₊ := ⟨_, fun _ => rfl⟩
  have hU : ∀ α < A, u α ≤ g.β * Real.exp (iA α * g.η) ∧
      g.β * Real.exp (iA α * g.η) < u α * Real.exp g.η :=
    fun α hα => by rw [h_loc_1265]; exact exists_exp_grid_bracket h_lt_389 (h_mem_1330 α hα) h_mem_1242
  have hV : ∀ α < A, v α ≤ g.β * Real.exp (is_term_binary_apply α * g.η) ∧
      g.β * Real.exp (is_term_binary_apply α * g.η) < v α * Real.exp g.η :=
    fun α hα => by rw [htA]; exact exists_exp_grid_bracket h_lt_389 (le_trans (h_mem_1330 α hα) (huv α hα)) h_mem_1242
  have exists_strip_exp_power : ∀ α < A, iA α ≤ is_term_binary_apply α := fun α hα => by
    rw [h_loc_1265, htA]; exact ceil_log_ratio_mono h_lt_389 (h_lt_89 α hα) (huv α hα) h_mem_1242
  have backward_orbit_weight_2 : ∀ α < A, is_term_binary_apply α ≤ g.K := fun α hα => by
    rw [htA]; exact ceil_log_ratio_le h_lt_389 (h_lt_791 α hα) h_mem_1242 (by linarith [(hv1 α hα).2])
  have hx : ∀ μ, h_loc_20068 μ ∈ Set.Icc 0 1 := log_interval_term_mem_unit he hh hh' j₂ j₃
  have h_loc_5323 : ∀ μ, 0 < μ → 0 < h_loc_20068 μ → h_loc_20068 μ < 1 →
      (β' * Real.exp (((j₂ - log_scale_index (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ ≤ β' * Real.exp (((j₂ + log_scale_index (1 / 20) h₀ : ℤ) : ℝ) * h₀)) ∨
      (β' * Real.exp (((j₃ - log_scale_index (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ ≤ β' * Real.exp (((j₃ + log_scale_index (1 / 20) h₀ : ℤ) : ℝ) * h₀)) := by
    intro μ hμ h0 h1
    rcases uniform_bound_of_monic_family he hh hh' hβ' j₂ j₃ hμ h0 h1 with h | h
    · exact Or.inl ⟨h.1, h.2.le⟩
    · exact Or.inr ⟨h.1, h.2.le⟩
  have hP₁ : 0 < β' * Real.exp (((j₂ - log_scale_index (1 / 20) h₀ : ℤ) : ℝ) * h₀) := by positivity
  have hP₂ : 0 < β' * Real.exp (((j₃ - log_scale_index (1 / 20) h₀ : ℤ) : ℝ) * h₀) := by positivity
  have h_loc_18730 := h_loc_23346 (j₂ - log_scale_index (1 / 20) h₀) (j₂ + log_scale_index (1 / 20) h₀) (by omega)
  have h_loc_12682 := h_loc_23346 (j₃ - log_scale_index (1 / 20) h₀) (j₃ + log_scale_index (1 / 20) h₀) (by omega)
  have h_loc_20834 : ∀ s : ℤ, Real.log (β' * Real.exp (((s + log_scale_index (1 / 20) h₀ : ℤ) : ℝ) * h₀)) -
      Real.log (β' * Real.exp (((s - log_scale_index (1 / 20) h₀ : ℤ) : ℝ) * h₀)) ≤ 1 := by
    intro s
    rw [log_mul_exp_1 hβ', log_mul_exp_1 hβ']
    push_cast
    linarith
  have h_loc_6938 : (0 : ℝ) ≤ A * g.η := by positivity
  refine ⟨iA, is_term_binary_apply, ?_, ?_, ?_, ?_, ?_⟩
  · intro α hα
    have h_loc_960 : (0.8 : ℝ) = 4 / 5 := by norm_num
    have h_loc_12645 : (1.3 : ℝ) = 13 / 10 := by norm_num
    rw [h_loc_960, h_loc_12645]
    have h_le_2281 := mul_le_mul_of_nonneg_right (hu1 α hα).2 (Real.exp_pos g.η).le
    have hae := mul_le_mul_of_nonneg_right (hv1 α hα).2 (Real.exp_pos g.η).le
    have h_le_6424 : 0 ≤ M * Real.exp g.η := by positivity
    have h_le_7474 : 0 ≤ a * Real.exp g.η := by positivity
    refine ⟨exists_strip_exp_power α hα, backward_orbit_weight_2 α hα, ?_, ?_, ?_, ?_⟩
    · linarith [(hu1 α hα).1, (hU α hα).1]
    · linarith [(hU α hα).2]
    · linarith [(hv1 α hα).1, (hV α hα).1]
    · linarith [(hV α hα).2]
  · refine le_trans (measurable_profile_comparison g (φ := h_loc_20068) (measurable_log_interval_term_1 _ _ _ _ _ _) hx h_loc_5323 hP₁ hP₂
      h_loc_18730 h_loc_12682 u v iA is_term_binary_apply hI h_lt_89 h_lt_791 hU hV exists_strip_exp_power) ?_
    linarith [h_loc_20834 j₂, h_loc_20834 j₃]
  · refine threshold_interval_decomposition g hx (fun μ hμ => ?_) (by linarith) (fun μ hμ h0 => ?_) u v is_term_binary_apply hI
      (fun α hα => (hV α hα).1)
    · show log_interval_term e (1 / 20) h₀ β' j₂ j₃ μ = 0
      rw [log_interval_term, if_neg (not_lt.2 hμ)]
    · have h1 := lt_exp_of_log_term_pos he hh hβ' j₂ j₃ hμ h0
      have h2 := (h_loc_18857 (j₃ + log_scale_index (1 / 20) h₀) (by omega) le_rfl).2
      linarith
  · refine le_trans (two_interval_weight_bound g (φ := h_loc_20068) (ψ := h_loc_17250) (measurable_log_interval_term_1 _ _ _ _ _ _) hx
      h_loc_5323 hP₁ hP₂ h_loc_18730 h_loc_12682 u v iA hI h_lt_89 hU degree_budget ?_) ?_
    · intro μ hμ
      have hμ0 : 0 < μ := by linarith
      by_cases hR : μ < β' * Real.exp (((j₃ - log_scale_index (1 / 20) h₀ : ℤ) : ℝ) * h₀)
      · left
        refine ⟨log_scale_interval_bound he hh hh' hβ' h_loc_20569 hj₂₃ hμ0 ?_ hR, fun α hα => lt_of_lt_of_le hR (h_loc_9170 α hα)⟩
        have e1 : Real.exp (((log_scale_index (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ 10 / 9 :=
          exp_le_ten_ninths (by push_cast; linarith)
        have := mul_le_mul_of_nonneg_left e1 hβ'.le
        linarith
      · right
        push Not at hR
        refine ⟨log_term_zero_of_ge he hh hβ' j₂ hμ0 (le_trans (h_loc_23346 _ _ (by omega)) hR), fun α hα => ?_⟩
        have h1 := (hU α hα).2
        have h2 := mul_le_mul (hu1 α hα).2 h_le_4759 (Real.exp_pos _).le (by positivity)
        have h3 := (h_loc_18857 (j₃ - log_scale_index (1 / 20) h₀) le_rfl (by omega)).1
        linarith
    · linarith [h_loc_20834 j₂, h_loc_20834 j₃]
  · intro μ hμ
    refine log_term_zero_of_lt he hh hβ' j₂ ?_
    have e1 : 9 / 10 ≤ Real.exp (((-(log_scale_index (1 / 20) h₀ : ℤ) : ℤ) : ℝ) * h₀) :=
      exp_ge_nine_tenths (by push_cast; linarith)
    have := mul_le_mul_of_nonneg_left e1 hβ'.le
    linarith

end com_125
