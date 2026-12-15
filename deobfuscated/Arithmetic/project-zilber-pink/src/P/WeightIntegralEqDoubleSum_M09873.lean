module
public import P.LocalExponentSumSubCorrection_M52190
public import P.IntervalIndexUnique_M72478
public import P.ExistsUniformWeightPowerBound_M38826

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators
namespace com_125
namespace ContinuousFieldMeasure

def finite_ball_profile (g : FiniteSetWithZeroAndFinset) (u : ℕ → ℝ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range g.K, u i * (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ) μ

theorem disjoint_of_index_ne (g : FiniteSetWithZeroAndFinset) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.tendsto_centered_value_log i) (g.tendsto_centered_value_log j) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · rw [Set.disjoint_left]
    intro μ hi hj
    have h1 : g.β * Real.exp ((i + 1 : ℝ) * g.η) ≤ g.β * Real.exp ((j : ℝ) * g.η) := by
      have : ((i : ℝ) + 1) ≤ j := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right this g.inv_sq_pos.le)) g.beta_condition.le
    simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hi hj
    linarith [hi.2, hj.1]
  · rw [Set.disjoint_left]
    intro μ hi hj
    have h1 : g.β * Real.exp ((j + 1 : ℝ) * g.η) ≤ g.β * Real.exp ((i : ℝ) * g.η) := by
      have : ((j : ℝ) + 1) ≤ i := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right this g.inv_sq_pos.le)) g.beta_condition.le
    simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hi hj
    linarith [hj.2, hi.1]

theorem interval_indicator_eq (g : FiniteSetWithZeroAndFinset) (i j : ℕ) (μ : ℝ) :
    (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ) μ * (g.tendsto_centered_value_log j).indicator (1 : ℝ → ℝ) μ =
      if i = j then (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ) μ else 0 := by
  split_ifs with h
  · subst h
    by_cases h1 : μ ∈ g.tendsto_centered_value_log i <;> simp [h1]
  · have hd := disjoint_of_index_ne g h
    by_cases h1 : μ ∈ g.tendsto_centered_value_log i
    · have h2 : μ ∉ g.tendsto_centered_value_log j := Set.disjoint_left.mp hd h1
      simp [h1, h2]
    · simp [h1]

theorem ball_profile_mul (g : FiniteSetWithZeroAndFinset) (u v : ℕ → ℝ) (μ : ℝ) :
    finite_ball_profile g u μ * finite_ball_profile g v μ = finite_ball_profile g (fun i => u i * v i) μ := by
  unfold finite_ball_profile
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : ∀ j ∈ Finset.range g.K, u i * (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ) μ *
      (v j * (g.tendsto_centered_value_log j).indicator (1 : ℝ → ℝ) μ) =
      if i = j then u i * v i * (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ) μ else 0 := by
    intro j _
    have := interval_indicator_eq g i j μ
    split_ifs with h
    · subst h
      simp only [ite_true] at this
      calc u i * (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ) μ * (v i * (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ) μ)
          = u i * v i * ((g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ) μ * (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ) μ) := by ring
        _ = u i * v i * (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ) μ := by rw [this]
    · simp only [h, ite_false] at this
      calc u i * (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ) μ * (v j * (g.tendsto_centered_value_log j).indicator (1 : ℝ → ℝ) μ)
          = u i * v j * ((g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ) μ * (g.tendsto_centered_value_log j).indicator (1 : ℝ → ℝ) μ) := by ring
        _ = 0 := by rw [this, mul_zero]
  rw [Finset.sum_congr rfl this]
  simp [Finset.sum_ite_eq, hi]


theorem ball_endpoint_pos (g : FiniteSetWithZeroAndFinset) (i : ℕ) : 0 < g.β * Real.exp ((i : ℝ) * g.η) :=
  mul_pos g.beta_condition (Real.exp_pos _)

theorem exp_endpoint_le_succ (g : FiniteSetWithZeroAndFinset) (i : ℕ) :
    g.β * Real.exp ((i : ℝ) * g.η) ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [g.inv_sq_pos])) g.beta_condition.le

theorem indicator_one_div_eq_indicator_inv (g : FiniteSetWithZeroAndFinset) (i : ℕ) :
    (fun μ : ℝ => (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ) μ / μ) = (g.tendsto_centered_value_log i).indicator (fun μ => μ⁻¹) := by
  ext μ
  by_cases h : μ ∈ g.tendsto_centered_value_log i <;> simp [h]

theorem integrable_inv_interval (g : FiniteSetWithZeroAndFinset) (i : ℕ) : IntegrableOn (fun μ : ℝ => μ⁻¹) (g.tendsto_centered_value_log i) := by
  have hlo := ball_endpoint_pos g i
  have hc : ContinuousOn (fun μ : ℝ => μ⁻¹)
      (Set.Icc (g.β * Real.exp ((i : ℝ) * g.η)) (g.β * Real.exp (((i : ℝ) + 1) * g.η))) := by
    apply ContinuousOn.inv₀ continuousOn_id
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le hlo hx.1)
  have := hc.integrableOn_Icc (μ := volume)
  refine this.mono_set ?_
  intro x hx
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hx
  exact ⟨hx.1.le, hx.2⟩

theorem integrable_indicator_div_on_positive (g : FiniteSetWithZeroAndFinset) (i : ℕ) :
    IntegrableOn (fun μ : ℝ => (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ) μ / μ) (Set.Ioi 0) := by
  rw [indicator_one_div_eq_indicator_inv]
  exact ((integrable_inv_interval g i).integrable_indicator measurableSet_Ioc).integrableOn

theorem integral_indicator_div_eq_eta (g : FiniteSetWithZeroAndFinset) (i : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ) μ / μ = g.η := by
  have hlo := ball_endpoint_pos g i
  have hle := exp_endpoint_le_succ g i
  have hsub : Set.Ioi (0 : ℝ) ∩ g.tendsto_centered_value_log i = g.tendsto_centered_value_log i := by
    apply Set.inter_eq_right.mpr
    intro x hx
    simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hx
    exact lt_trans hlo hx.1
  have hm : MeasurableSet (g.tendsto_centered_value_log i) := by unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log; exact measurableSet_Ioc
  rw [indicator_one_div_eq_indicator_inv, setIntegral_indicator hm, hsub]
  have ht : g.tendsto_centered_value_log i = Set.Ioc (g.β * Real.exp ((i : ℝ) * g.η)) (g.β * Real.exp (((i : ℝ) + 1) * g.η)) := by
    simp [FiniteSetWithZeroAndFinset.tendsto_centered_value_log]
  rw [ht, ← intervalIntegral.integral_of_le hle, integral_inv_of_pos hlo (lt_of_lt_of_le hlo hle)]
  rw [mul_div_mul_left _ _ g.beta_condition.ne', ← Real.exp_sub, Real.log_exp]
  ring

theorem integral_finite_ball_profile_div (g : FiniteSetWithZeroAndFinset) (u : ℕ → ℝ) :
    ∫ μ in Set.Ioi (0 : ℝ), finite_ball_profile g u μ / μ = g.η * ∑ i ∈ Finset.range g.K, u i := by
  have h1 : (fun μ => finite_ball_profile g u μ / μ) =
      fun μ => ∑ i ∈ Finset.range g.K, u i * ((g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ) μ / μ) := by
    ext μ
    simp only [finite_ball_profile, Finset.sum_div, mul_div_assoc]
  rw [h1, integral_finsetSum]
  · simp_rw [integral_const_mul, integral_indicator_div_eq_eta]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro i _
    exact (integrable_indicator_div_on_positive g i).const_mul _


theorem coe_indicator_one (s : Set ℝ) (μ : ℝ) :
    ((s.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) = s.indicator (1 : ℝ → ℝ) μ := by
  by_cases h : μ ∈ s <;> simp [h]

theorem ball_interval_indicator_eq_ite {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) (m : ℕ) (μ : ℝ) :
    ((S.concatenate_intervals m μ : ℝ≥0) : ℝ) = finite_ball_profile g (fun i => if m < S.f i then (S.φ i : ℝ) else 0) μ := by
  unfold ValuativeRankOneBounds.concatenate_intervals finite_ball_profile
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · push_cast; congr 1
  · simp

theorem ball_scale_weight_ratio_bound (g : FiniteSetWithZeroAndFinset) (S : ValuativeRankOneBounds g) (hi s : ℝ) (P : ℕ) (fin_100 : ℝ) (k m : ℕ) (μ : ℝ) :
    ((rank_one_scale_bound g S hi s P fin_100 k m μ : ℝ≥0) : ℝ) =
      finite_ball_profile g (fun i => (((((S.f i - (m + k) : ℕ) : ℝ) * ball_scale_weight g S hi s P i / fin_100).toNNReal : ℝ≥0) : ℝ))
        μ := by
  unfold rank_one_scale_bound finite_ball_profile
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1

theorem exists_nonzero_eval_factor {g : FiniteSetWithZeroAndFinset} (S S' : ValuativeRankOneBounds g) (hi s : ℝ) (P : ℕ) (fin_100 : ℝ) (k n : ℕ) :
    profile_comparison n S.concatenate_intervals (rank_one_scale_bound g S' hi s P fin_100 k) =
      ∑ m ∈ Finset.range n, g.η * ∑ i ∈ Finset.range g.K, (if m < S.f i then (S.φ i : ℝ) else 0) *
        (((((S'.f i - (m + k) : ℕ) : ℝ) * ball_scale_weight g S' hi s P i / fin_100).toNNReal : ℝ≥0) : ℝ) := by
  unfold profile_comparison
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [ball_interval_indicator_eq_ite, ball_scale_weight_ratio_bound, ball_profile_mul]
  exact integral_finite_ball_profile_div g _

theorem weight_integral_eq_double_sum (g : FiniteSetWithZeroAndFinset) (S' : ValuativeRankOneBounds g) (hi s : ℝ) (P : ℕ) (fin_100 : ℝ) (k n : ℕ) :
    weight_family_integral n (rank_one_scale_bound g S' hi s P fin_100 k) =
      ∑ m ∈ Finset.range n, g.η * ∑ i ∈ Finset.range g.K,
        (((((S'.f i - (m + k) : ℕ) : ℝ) * ball_scale_weight g S' hi s P i / fin_100).toNNReal : ℝ≥0) : ℝ) := by
  unfold weight_family_integral
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [ball_scale_weight_ratio_bound]
  exact integral_finite_ball_profile_div g _

theorem sum_tsub_telescope (φ : ℝ) (f n : ℕ) (hf : f ≤ n) (hφ : 2 ≤ f → φ = 1) :
    ∑ m ∈ Finset.range n, ((if m < f then φ else 0) * ((f - (m + 0) : ℕ) : ℝ) - ((f - (m + 1) : ℕ) : ℝ)) =
      φ * f := by
  rcases Nat.lt_or_ge f 2 with h | h
  · interval_cases f
    · simp
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        have : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
        simp [show ¬ b < 1 by omega, show 1 - b = 0 by omega]
      · intro h0
        exfalso; exact h0 (Finset.mem_range.mpr (by omega))
  · rw [hφ h, one_mul]
    have : ∀ m ∈ Finset.range n, ((if m < f then (1 : ℝ) else 0) * ((f - (m + 0) : ℕ) : ℝ) -
        ((f - (m + 1) : ℕ) : ℝ)) = if m < f then 1 else 0 := by
      intro m _
      split_ifs with hm
      · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      · simp [show f - m = 0 by omega, show f - (m + 1) = 0 by omega]
    rw [Finset.sum_congr rfl this, Finset.sum_boole]
    congr 1
    rw [show (Finset.range n).filter (fun m => m < f) = Finset.range f by
      ext m; simp; omega]
    simp


theorem ball_scale_weight_nonneg_1 {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    0 ≤ ball_scale_weight g S hi s P i := by
  unfold ball_scale_weight
  split_ifs
  · exact le_min (ball_endpoint_pos g i).le (div_nonneg hs (Nat.cast_nonneg _))
  · exact le_rfl

theorem ball_interval_term {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    g.η * (ball_scale_weight g S hi s P i * ((S.φ i : ℝ) * S.f i)) =
      if 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η) then
        g.η * S.φ i * min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s else 0 := by
  unfold ball_scale_weight
  by_cases hφ : S.φ i = 0
  · simp [hφ]
  by_cases hf : S.f i = 0
  · simp [hf, min_eq_left hs]
  by_cases hl : 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η)
  · rw [if_pos ⟨hφ, hf, hl⟩, if_pos hl]
    have h_loc_15643 : (0 : ℝ) < S.f i := by exact_mod_cast Nat.pos_of_ne_zero hf
    have : (S.f i : ℝ) * min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i) =
        min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s := by
      rw [mul_min_of_nonneg _ _ h_loc_15643.le, mul_div_cancel₀ _ h_loc_15643.ne']
    calc g.η * (min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i) * ((S.φ i : ℝ) * S.f i))
        = g.η * S.φ i * ((S.f i : ℝ) * min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i)) := by ring
      _ = _ := by rw [this]
  · rw [if_neg (fun h => hl h.2.2), if_neg hl]
    simp

theorem interval_endpoint_difference_bound {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P : ℕ) {fin_100 : ℝ} (h_measurable_7 : 0 < fin_100) (n : ℕ)
    (hf : ∀ i, S.f i ≤ n) :
    S.local_exponent_sum_sub_correction hi s P = fin_100 * (profile_comparison n S.concatenate_intervals (rank_one_scale_bound g S hi s P fin_100 0) -
      weight_family_integral n (rank_one_scale_bound g S hi s P fin_100 1)) := by
  rw [exists_nonzero_eval_factor, weight_integral_eq_double_sum]
  have hnn : ∀ (k m i : ℕ), (((((S.f i - (m + k) : ℕ) : ℝ) * ball_scale_weight g S hi s P i / fin_100).toNNReal : ℝ≥0) : ℝ) =
      ((S.f i - (m + k) : ℕ) : ℝ) * ball_scale_weight g S hi s P i / fin_100 := by
    intro k m i
    exact Real.coe_toNNReal _ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (ball_scale_weight_nonneg_1 S hi hs P i))
      h_measurable_7.le)
  simp_rw [hnn]
  simp only [← mul_sub, ← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold ValuativeRankOneBounds.local_exponent_sum_sub_correction
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ball_interval_term S hi hs P i, ← sum_tsub_telescope (S.φ i : ℝ) (S.f i) n (hf i)
    (fun h => by rw [S.φ_one i h]; simp)]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  field_simp

end ContinuousFieldMeasure
end com_125
