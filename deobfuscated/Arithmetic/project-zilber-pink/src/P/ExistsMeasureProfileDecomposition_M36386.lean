module
public import P.BallScaleBound_M18546

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125

namespace IntervalIndicators

theorem sum_adjacent_interval_indicators {x : ℕ → ℝ} (hx : Monotone x) {a b : ℕ} (hab : a ≤ b) (μ : ℝ) :
    ∑ i ∈ Finset.Ico a b, (Set.Ioc (x i) (x (i + 1))).indicator (1 : ℝ → ℝ≥0) μ =
      (Set.Ioc (x a) (x b)).indicator (1 : ℝ → ℝ≥0) μ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih, ← Set.Ioc_union_Ioc_eq_Ioc (hx hab) (hx b.le_succ),
      Set.indicator_union_of_disjoint (Set.Ioc_disjoint_Ioc_of_le le_rfl)]

end IntervalIndicators

namespace Tow_100
variable {g : FiniteSetWithZeroAndFinset} {L : ℕ} (t : Tow_100 g L)

theorem threshold_mono {i j : ℕ} (hij : i ≤ j) (hj : j < L) : t.linear_functional_bound_of_thresholds i ≤ t.linear_functional_bound_of_thresholds j := by
  unfold linear_functional_bound_of_thresholds
  rw [t.flat i (lt_of_le_of_lt hij hj), t.flat j hj]
  exact Nat.sub_le_sub_left (t.anti (by omega)) _

theorem threshold_le_length (i : ℕ) : t.linear_functional_bound_of_thresholds i ≤ t.n :=
  (Nat.sub_le _ _).trans (t.anti (Nat.zero_le i))

theorem exists_threshold_cut (d : ℕ) : ∃ a ≤ L, ∀ i < L, (d < t.linear_functional_bound_of_thresholds i ↔ a ≤ i) := by
  classical
  have h : ∃ i, L ≤ i ∨ d < t.linear_functional_bound_of_thresholds i := ⟨L, Or.inl le_rfl⟩
  refine ⟨Nat.find h, Nat.find_min' h (Or.inl le_rfl), fun i hi => ⟨fun hd => Nat.find_min' h (Or.inr hd),
    fun hai => ?_⟩⟩
  rcases Nat.find_spec h with hL | hd
  · omega
  · exact lt_of_lt_of_le hd (t.threshold_mono hai hi)

end Tow_100

theorem Tow_100.exists_measure_profile_decomposition {g : FiniteSetWithZeroAndFinset} {L : ℕ} (t : Tow_100 g L) {n' : ℕ} (hn : t.n ≤ n')
    (hL : L ≤ g.K) :
    ∃ p : ℕ → ℝ, Monotone p ∧ (∀ d, g.β ≤ p d) ∧ (∀ d, ∃ i ≤ L, p d = g.β * Real.exp (i * g.η)) ∧
      p n' = g.ball_scale_bound L ∧
      t.measure_profile L = ∑ d ∈ Finset.range n', bal_100 (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
  classical
  choose a h_ne_zero_72 ha using t.exists_threshold_cut
  set x : ℕ → ℝ := fun i => g.β * Real.exp (i * g.η) with h_arg_1444
  have hx : Monotone x := fun i j hij =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) g.inv_sq_pos.le)) g.beta_condition.le
  have h_mono_5 : Monotone a := by
    intro d d' hdd'
    by_cases h : a d' < L
    · exact (ha d (a d') h).mp (lt_of_le_of_lt hdd' ((ha d' (a d') h).mpr le_rfl))
    · exact (h_ne_zero_72 d).trans (not_lt.mp h)
  have h_ne_218 : a n' = L := by
    refine le_antisymm (h_ne_zero_72 n') (not_lt.mp fun h => ?_)
    have h1 := (ha n' (a n') h).mpr le_rfl
    have h2 := t.threshold_le_length (a n')
    omega
  have projection_intertwines_matrix : Monotone fun d => x (a d) := hx.comp h_mono_5
  have h_loc_18428 : ∀ i, g.tendsto_centered_value_log i = Set.Ioc (x i) (x (i + 1)) := fun i => by
    simp [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, x]
  refine ⟨fun d => x (a d), projection_intertwines_matrix, fun d => ?_, fun d => ⟨a d, h_ne_zero_72 d, rfl⟩, ?_, ?_⟩
  · simpa [x] using hx (Nat.zero_le (a d))
  · show x (a n') = _
    rw [h_ne_218]
    rfl
  · funext m μ
    have hL' : t.measure_profile L m μ = (Set.Ioc (x (a m)) (x L)).indicator (1 : ℝ → ℝ≥0) μ := by
      simp only [Tow_100.measure_profile]
      rw [← Finset.sum_filter]
      have hs : (Finset.range L).filter (fun i => m < t.linear_functional_bound_of_thresholds i) = Finset.Ico (a m) L := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨hi, hm⟩
          exact ⟨(ha m i hi).mp hm, hi⟩
        · rintro ⟨hai, hi⟩
          exact ⟨hi, (ha m i hi).mpr hai⟩
      rw [hs]
      simp only [h_loc_18428]
      exact IntervalIndicators.sum_adjacent_interval_indicators hx (h_ne_zero_72 m) μ
    rw [hL']
    simp only [Finset.sum_apply, bal_100, ite_apply, Pi.zero_apply]
    rw [← Finset.sum_filter]
    have hs : (Finset.range n').filter (fun d => m < d + 1) = Finset.Ico m n' := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hs]
    by_cases hmn : m ≤ n'
    · rw [IntervalIndicators.sum_adjacent_interval_indicators projection_intertwines_matrix hmn μ, h_ne_218]
    · have ham : a m = L := le_antisymm (h_ne_zero_72 m) (h_ne_218 ▸ h_mono_5 (by omega))
      rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, ham]
      simp

end com_125
