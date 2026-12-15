module
public import P.FiniteBallScaleParameters_M17391

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open com_125.ValuativeRankOneBounds

def measure_scale (m : ℕ) : ℝ := finite_measure_bound_3 (measure_index_bound m) / (96 * measure_threshold (measure_index_bound m))

private theorem measure_index_bounds {m : ℕ} (hm : 12 ≤ m) :
    12 ≤ finite_measure_bound_3 (measure_index_bound m) ∧ finite_measure_bound_3 (measure_index_bound m) ≤ m ∧ 3 * m ≤ 4 * finite_measure_bound_3 (measure_index_bound m) := by
  unfold finite_measure_bound_3 measure_index_bound
  omega

private theorem one_lt_log_measure_bound {m : ℕ} (hm : 12 ≤ m) : 1 < Real.log (finite_measure_bound_3 (measure_index_bound m)) := by
  have h12 : (12 : ℝ) ≤ finite_measure_bound_3 (measure_index_bound m) := by exact_mod_cast (measure_index_bounds hm).1
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have := Real.exp_one_lt_d9
  norm_num at this
  linarith

private theorem one_le_measure_threshold {m : ℕ} (hm : 12 ≤ m) : 1 ≤ measure_threshold (measure_index_bound m) := by
  unfold measure_threshold
  linarith [one_lt_log_measure_bound hm]

private theorem measure_scale_nonneg_of_large {m : ℕ} (hm : 12 ≤ m) : 0 ≤ measure_scale m := by
  unfold measure_scale
  have := one_le_measure_threshold hm
  positivity

private theorem trace_parameter_le_measure_bound (B₁ : ℕ) (c μ : ℝ) (hB : 1 ≤ finite_measure_bound_3 B₁) :
    hom_congruence_of_trace_nondegenerate B₁ c μ ≤ finite_measure_bound_3 B₁ := by
  unfold hom_congruence_of_trace_nondegenerate scale_cutoff_2
  refine max_le hB ?_
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

private theorem sum_range_succ_eq_sum_icc (f : ℕ → ℝ) (A : ℕ) :
    ∑ a ∈ Finset.range A, f (a + 1) = ∑ a ∈ Finset.Icc 1 A, f a := by
  induction A with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

private theorem two_le_measure_index {m : ℕ} (hm : 12 ≤ m) : 2 ≤ measure_index_bound m := by
  unfold measure_index_bound; omega

private theorem measure_bound_sandwich {m : ℕ} (hm : 12 ≤ m) :
    (2 : ℝ) ≤ finite_measure_bound_3 (measure_index_bound m) ∧ (finite_measure_bound_3 (measure_index_bound m) : ℝ) ≤ m := by
  have h1 : 2 ≤ finite_measure_bound_3 (measure_index_bound m) := by unfold finite_measure_bound_3 measure_index_bound; omega
  have h2 : finite_measure_bound_3 (measure_index_bound m) ≤ m := by unfold finite_measure_bound_3 measure_index_bound; omega
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private theorem one_lt_measure_threshold {m : ℕ} (hm : 12 ≤ m) : 1 < measure_threshold (measure_index_bound m) := by
  unfold measure_threshold
  have h2 := (measure_bound_sandwich hm).1
  have hl : Real.log 2 ≤ Real.log (finite_measure_bound_3 (measure_index_bound m)) := Real.log_le_log (by norm_num) h2
  have := Real.log_two_gt_d9
  linarith

private theorem not_mem_ordered_log_balls (g : FiniteSetWithZeroAndFinset) {x : ℝ} {i j : ℕ} (hij : i < j) (hi : x ∈ g.tendsto_centered_value_log i)
    (hj : x ∈ g.tendsto_centered_value_log j) : False := by
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hi hj
  have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hij) g.inv_sq_pos.le
  have h2 : g.β * Real.exp (((i : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((j : ℝ) * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) g.beta_condition.le
  linarith [hi.2, hj.1]

private theorem sum_ball_indicators_le (g : FiniteSetWithZeroAndFinset) {x C : ℝ} (hC : 0 ≤ C) (S : ℕ → ℝ)
    (hS : ∀ i < g.K, x ∈ g.tendsto_centered_value_log i → S i ≤ C) :
    ∑ i ∈ Finset.range g.K, S i * (g.tendsto_centered_value_log i).indicator 1 x ≤ C := by
  by_cases hex : ∃ i ∈ Finset.range g.K, x ∈ g.tendsto_centered_value_log i
  · obtain ⟨i, hi, hx⟩ := hex
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      exact hS i (Finset.mem_range.1 hi) hx
    · intro j _ hji
      have hxj : x ∉ g.tendsto_centered_value_log j := by
        intro hxj
        rcases lt_or_gt_of_ne hji with h' | h'
        · exact not_mem_ordered_log_balls g h' hxj hx
        · exact not_mem_ordered_log_balls g h' hx hxj
      rw [Set.indicator_of_notMem hxj, mul_zero]
  · push Not at hex
    rw [Finset.sum_eq_zero]
    · exact hC
    · intro i hi
      rw [Set.indicator_of_notMem (hex i hi), mul_zero]

variable {g : FiniteSetWithZeroAndFinset} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA is_term_binary_apply : ℕ → ℕ} (h : FiniteBallScaleParameters g L m A k wd r iA is_term_binary_apply)
include h

theorem measure_scale_bounds_1 : (m : ℝ) / (2000 * Real.log m) ≤ measure_scale m ∧ measure_scale m ≤ m := by
  have hm := h.m_ge
  obtain ⟨h12, hle, neg_three_quarters_lt_im⟩ := measure_index_bounds hm
  have h_loc_20456 : (12 : ℝ) ≤ finite_measure_bound_3 (measure_index_bound m) := by exact_mod_cast h12
  have h_loc_23711 : (finite_measure_bound_3 (measure_index_bound m) : ℝ) ≤ m := by exact_mod_cast hle
  have h_loc_18675 : 3 * (m : ℝ) ≤ 4 * finite_measure_bound_3 (measure_index_bound m) := by exact_mod_cast neg_three_quarters_lt_im
  have coefficient_norm_4 := one_lt_log_measure_bound hm
  have h_le_5738 : Real.log (finite_measure_bound_3 (measure_index_bound m)) ≤ Real.log m := Real.log_le_log (by linarith) h_loc_23711
  have hm0 : (0 : ℝ) < m := by linarith
  unfold measure_scale measure_threshold
  constructor
  · have h_le_4430 : 0 < Real.log m := by linarith
    rw [div_le_div_iff₀ (by positivity)  (by positivity)]
    have h1 : (m : ℝ) * (96 * (6 * Real.log (finite_measure_bound_3 (measure_index_bound m)))) ≤
        m * (96 * (6 * Real.log m)) :=   by gcongr
    nlinarith [mul_le_mul_of_nonneg_right h_loc_18675 (by linarith : (0 : ℝ) ≤ Real.log m)]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem profile_weight_sum_lower {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : 2 * g.ball_scale_bound L ≤ μ) :
    A * measure_scale m * real_measure_profile (μ / wd) - 100 * A ≤
      ∑ a ∈ Finset.range A, profile_weight m A wd (r α) a (r α * μ) := by
  have hm := h.m_ge
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast h.cartan_matrix_a_pos_def
  have h_le_8298 : (m : ℝ) ≤ A := by exact_mod_cast h.index_le_bound
  have h_loc_18223 := h.coordinate_weight_pos_1
  have hr := h.mem_iff_sub_const_bounded α hα
  have hr0 : r α ≠ 0 := by have := hr.1; intro h0; rw [h0] at this; norm_num at this
  have hj : 0 < g.ball_scale_bound L := by
    unfold FiniteSetWithZeroAndFinset.ball_scale_bound FiniteSetWithZeroAndFinset.finite_ball_bound; exact mul_pos g.beta_condition (Real.exp_pos _)
  have hy : 0 < μ / wd := div_pos (by linarith) h_loc_18223
  have hB := two_le_measure_index hm
  have hM := measure_bound_sandwich hm
  have h_mem_2487 := one_lt_measure_threshold hm
  have h_loc_24024 := abs_measure_profile_bound (B₁ := measure_index_bound m) (A := A) hB (by have := h.cartan_matrix_a_pos_def; omega) hy
  set M : ℝ := (finite_measure_bound_3 (measure_index_bound m) : ℝ) with h_arg_5284
  set Ω : ℝ := measure_threshold (measure_index_bound m) with h_arg_14319
  set G : ℝ := real_measure_profile (μ / wd) with h_loc_7129
  have h_loc_5629 : ∀ a, profile_weight m A wd (r α) a (r α * μ) =
      depth (finite_measure_bound_3 (measure_index_bound m)) (integral_error_bound (measure_index_bound m) A (a + 1)) (μ / wd) / (μ / wd) := by
    intro a
    unfold profile_weight
    rw [mul_div_mul_left μ wd hr0]
  simp_rw [h_loc_5629]
  rw [sum_range_succ_eq_sum_icc (fun a => depth (finite_measure_bound_3 (measure_index_bound m)) (integral_error_bound (measure_index_bound m) A a) (μ / wd) / (μ / wd)) A]
  set S : ℝ := ∑ a ∈ Finset.Icc 1 A,
    depth (finite_measure_bound_3 (measure_index_bound m)) (integral_error_bound (measure_index_bound m) A a) (μ / wd) / (μ / wd) with h_loc_17124
  have stable_subspace_of_commuting_span : (1 + M * Ω / A) * min 1 (1 / (μ / wd)) ≤ 1 + M * Ω / A :=
    mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have h1 : M / 96 * G - (1 + M * Ω / A) ≤ Ω / A * S := by
    have := (abs_le.mp (h_loc_24024.trans stable_subspace_of_commuting_span)).1
    linarith
  have h_ne_zero_348 : 0 < Ω := by linarith
  have h_ne_zero_861 : (0 : ℝ) < A := by linarith
  have h_loc_14512 : (A : ℝ) / Ω ≤ A := div_le_self h_ne_zero_861.le h_mem_2487.le
  have key : (A : ℝ) * (M / (96 * Ω)) * G - A / Ω - M = (A / Ω) * (M / 96 * G - (1 + M * Ω / A)) := by
    field_simp
    ring
  have grading_compatibility_of_conjugation : S = (A / Ω) * (Ω / A * S) := by field_simp
  have hk : measure_scale m = M / (96 * Ω) := rfl
  rw [hk]
  calc (A : ℝ) * (M / (96 * Ω)) * G - 100 * A ≤ A * (M / (96 * Ω)) * G - A / Ω - M := by linarith
    _ = (A / Ω) * (M / 96 * G - (1 + M * Ω / A)) := key
    _ ≤ (A / Ω) * (Ω / A * S) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = S := grading_compatibility_of_conjugation.symm

theorem tower_scale_sum_upper {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : 2 * g.ball_scale_bound L ≤ μ) :
    ∑ a ∈ Finset.range A, (tower_constants_at h α a hα).real_scale_1 (r α * μ) ≤
      A * measure_scale m * real_measure_profile (μ / wd) + 100 * A := by
  classical
  set B₁ := measure_index_bound m with h_arg_5459
  have hm := h.m_ge
  have hB₁ : 2 ≤ B₁ := by simp only [h_arg_5459, measure_index_bound]; omega
  have hmw : finite_measure_bound_3 B₁ ≤ m := by simp only [h_arg_5459, measure_index_bound, finite_measure_bound_3]; omega
  have h_le_915 : 12 ≤ finite_measure_bound_3 B₁ := by simp only [h_arg_5459, measure_index_bound, finite_measure_bound_3]; omega
  have h_loc_2200 : finite_measure_bound_3 B₁ ≤ A := hmw.trans h.index_le_bound
  have h_loc_5753 : 1 ≤ measure_threshold B₁ := by
    unfold measure_threshold
    have h12 : (12 : ℝ) ≤ finite_measure_bound_3 B₁ := by exact_mod_cast h_le_915
    have he : Real.exp 1 ≤ finite_measure_bound_3 B₁ := by have := Real.exp_one_lt_d9; linarith
    have := Real.log_le_log (Real.exp_pos 1) he
    rw [Real.log_exp] at this
    linarith
  have h_mem_2487 : 0 < measure_threshold B₁ := by linarith
  have hr := h.mem_iff_sub_const_bounded α hα
  have h_loc_24420 : 0 < r α := by linarith [hr.1]
  have hβ := g.beta_condition
  have hη := g.inv_sq_pos
  have degree_budget : g.β ≤ g.ball_scale_bound L := by
    unfold FiniteSetWithZeroAndFinset.ball_scale_bound FiniteSetWithZeroAndFinset.finite_ball_bound
    have : 1 ≤ Real.exp (L * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le)
    nlinarith
  have h_lt_965 : 0 < μ := by linarith
  have hxj : g.ball_scale_bound L < r α * μ := by nlinarith [hr.1]
  have h_loc_8422 : ¬ r α * μ ≤ g.β := by linarith
  have h_ne_zero_861 : (0 : ℝ) < A := by exact_mod_cast h.cartan_matrix_a_pos_def
  have h_loc_18223 := h.coordinate_weight_pos_1
  have hypos : 0 < μ / wd := div_pos h_lt_965 h_loc_18223
  have hne_106 : 0 ≤ real_measure_profile (μ / wd) := real_measure_profile_nonneg_1 hypos
  have integral_extension_eq : real_measure_profile (μ / wd) ≤ 4 := real_measure_profile_le_four_1 hypos
  have h_ne_zero_258 : (0 : ℝ) ≤ finite_measure_bound_3 B₁ := Nat.cast_nonneg _
  have h_loc_12486 : measure_scale m = finite_measure_bound_3 B₁ / (96 * measure_threshold B₁) := rfl
  have h_loc_8506 : 0 ≤ measure_scale m := by rw [h_loc_12486]; positivity
  have h_le_3811 : measure_scale m ≤ m / 96 := by
    rw [h_loc_12486]
    have h_loc_20788 : (finite_measure_bound_3 B₁ : ℝ) ≤ m := by exact_mod_cast hmw
    calc (finite_measure_bound_3 B₁ : ℝ) / (96 * measure_threshold B₁) ≤ finite_measure_bound_3 B₁ / 96 :=
          div_le_div_of_nonneg_left h_ne_zero_258 (by norm_num) (by linarith)
      _ ≤ m / 96 := by linarith
  have analytic_geometry : 0 ≤ A * measure_scale m * real_measure_profile (μ / wd) + 100 * A := by positivity
  simp only [Tow_100.real_scale_1, h_loc_8422, ↓reduceIte]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  refine sum_ball_indicators_le g analytic_geometry _ ?_
  intro i _ hxi
  have h_loc_19918 := hxi
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at h_loc_19918
  have h_loc_11844 : L ≤ i := by
    by_contra hc
    push Not at hc
    have h1 : ((i : ℝ) + 1) * g.η ≤ L * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hc) hη.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) hβ.le
    unfold FiniteSetWithZeroAndFinset.ball_scale_bound FiniteSetWithZeroAndFinset.finite_ball_bound at hxj
    linarith [h_loc_19918.2]
  have hft : ∀ a, ((tower_constants_at h α a hα).exists_common_period_mod_ideal i : ℝ) = finite_ball_iteration_bound g L m A k wd (r α) (is_term_binary_apply α) a i :=
    fun a => rfl
  simp only [hft, finite_ball_iteration_bound, not_lt.2 h_loc_11844, ↓reduceIte, ← h_arg_5459]
  by_cases exists_strip_exp_power : i < is_term_binary_apply α
  · simp only [exists_strip_exp_power, ↓reduceIte]
    set yi := g.β * Real.exp (i * g.η) / (r α * wd) with hyi
    have hrw : 0 < r α * wd := mul_pos h_loc_24420 h_loc_18223
    have h_lt_699 : 0 < yi := div_pos (mul_pos hβ (Real.exp_pos _)) hrw
    have polynomial_descent_of_dehomogenization : μ / wd = r α * μ / (r α * wd) := (mul_div_mul_left μ wd h_loc_24420.ne').symm
    have h_le_6171 : yi ≤ μ / wd := by
      rw [polynomial_descent_of_dehomogenization]; exact div_le_div_of_nonneg_right h_loc_19918.1.le hrw.le
    have filter_le_at_top : μ / wd ≤ Real.exp g.η * yi := by
      rw [polynomial_descent_of_dehomogenization, hyi, mul_div_assoc', ← mul_assoc, mul_comm (Real.exp g.η) g.β, mul_assoc, ← Real.exp_add]
      apply div_le_div_of_nonneg_right _ hrw.le
      have : (i : ℝ) * g.η + g.η = ((i : ℝ) + 1) * g.η := by ring
      rw [add_comm, this]; exact h_loc_19918.2
    have hmono := monotone_mul_measure_profile h_le_6171
    simp only at hmono
    have h_ne_zero_631 : real_measure_profile yi ≤ Real.exp g.η * real_measure_profile (μ / wd) := by
      have h3 : μ / wd * real_measure_profile (μ / wd) ≤ Real.exp g.η * yi * real_measure_profile (μ / wd) :=
        mul_le_mul_of_nonneg_right filter_le_at_top hne_106
      have h4 : yi * real_measure_profile yi ≤ yi * (Real.exp g.η * real_measure_profile (μ / wd)) := by nlinarith
      exact le_of_mul_le_mul_left h4 h_lt_699
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp g.η - 1 ≤ 2 * g.η := by
      have := Real.abs_exp_sub_one_le (x := g.η) (by rw [abs_of_pos hη]; linarith [g.scale_eq_4])
      rw [abs_of_pos hη] at this
      exact (le_abs_self _).trans this
    have h_le_1921 : real_measure_profile yi ≤ real_measure_profile (μ / wd) + 8 * g.η := by
      have : (Real.exp g.η - 1) * real_measure_profile (μ / wd) ≤ (2 * g.η) * 4 :=
        mul_le_mul parabolic_lie_automorphism_exp_of_nilpotent_ad integral_extension_eq hne_106 (by linarith)
      nlinarith
    rw [sum_range_succ_eq_sum_icc (fun a => (hom_congruence_of_trace_nondegenerate B₁ (integral_error_bound B₁ A a) yi : ℝ)) A]
    have hk := (abs_le.1 (measure_profile_approximation hB₁ h_loc_2200 h_lt_699)).2
    set S := ∑ a ∈ Finset.Icc 1 A, (hom_congruence_of_trace_nondegenerate B₁ (integral_error_bound B₁ A a) yi : ℝ) with hS
    have hS1 : S ≤ A / measure_threshold B₁ *
        (finite_measure_bound_3 B₁ / 96 * real_measure_profile yi + 7 * measure_threshold B₁ + 1) := by
      have e : S = A / measure_threshold B₁ * (measure_threshold B₁ / A * S) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e1 : A / measure_threshold B₁ * (finite_measure_bound_3 B₁ / 96 * real_measure_profile yi + 7 * measure_threshold B₁ + 1) =
        A * measure_scale m * real_measure_profile yi + 7 * A + A / measure_threshold B₁ := by
      rw [h_loc_12486]; field_simp
    have e2 : (A : ℝ) / measure_threshold B₁ ≤ A := div_le_self h_ne_zero_861.le h_loc_5753
    have finite_prime_condition_of_max_valuation_diff : measure_scale m * (8 * g.η) ≤ 1 := by
      have := h.order_mul_eta_le_one
      calc measure_scale m * (8 * g.η) ≤ m / 96 * (8 * g.η) :=
            mul_le_mul_of_nonneg_right h_le_3811 (by linarith)
        _ ≤ 1 := by nlinarith
    have integral_polynomial_hypothesis_of_aux_conditions : A * measure_scale m * real_measure_profile yi ≤
        A * measure_scale m * real_measure_profile (μ / wd) + A * (measure_scale m * (8 * g.η)) := by
      have := mul_le_mul_of_nonneg_left h_le_1921 (mul_nonneg h_ne_zero_861.le h_loc_8506)
      linarith
    have eval_zero_combination_eq_sq : A * (measure_scale m * (8 * g.η)) ≤ A * 1 := mul_le_mul_of_nonneg_left finite_prime_condition_of_max_valuation_diff h_ne_zero_861.le
    linarith
  · simp only [exists_strip_exp_power, ↓reduceIte, Nat.cast_zero, Finset.sum_const_zero]
    exact analytic_geometry

theorem finite_count_sum_le : ∑ a ∈ Finset.range A, (finite_count_bound m A k a : ℝ) ≤ 4 * A * measure_scale m + 100 * A := by
  have hm := h.m_ge
  obtain ⟨h12, hle, -⟩ := measure_index_bounds hm
  have hB : 2 ≤ measure_index_bound m := by unfold measure_index_bound; omega
  have h_le_6360 : finite_measure_bound_3 (measure_index_bound m) ≤ A := hle.trans h.index_le_bound
  have h_loc_14745 : (finite_measure_bound_3 (measure_index_bound m) : ℝ) ≤ A := by exact_mod_cast h_le_6360
  have h_mem_2487 := one_le_measure_threshold hm
  have hκ := measure_scale_nonneg_of_large hm
  have h_ne_zero_861 : (0 : ℝ) < A := by exact_mod_cast h.cartan_matrix_a_pos_def
  have hk : (0 : ℝ) < k := by exact_mod_cast h.k_pos
  set μs : ℝ := 1 / (2 * (k : ℝ)) with h_arg_7584
  have hμs : 0 < μs := by positivity
  set f : ℕ → ℝ := fun a => (hom_congruence_of_trace_nondegenerate (measure_index_bound m) (integral_error_bound (measure_index_bound m) A a) μs : ℝ) with hf
  have hsplit : ∑ a ∈ Finset.range A, (finite_count_bound m A k a : ℝ) ≤ f 0 + ∑ a ∈ Finset.Icc 1 A, f a := by
    have hsub : Finset.range A ⊆ insert 0 (Finset.Icc 1 A) := by
      intro a ha
      simp only [Finset.mem_range] at ha
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    calc ∑ a ∈ Finset.range A, (finite_count_bound m A k a : ℝ) = ∑ a ∈ Finset.range A, f a := by
          simp only [hf, finite_count_bound, h_arg_7584]
      _ ≤ ∑ a ∈ insert 0 (Finset.Icc 1 A), f a :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = f 0 + ∑ a ∈ Finset.Icc 1 A, f a := Finset.sum_insert (by simp)
  have eq_zero_of_rat_mul_integral : f 0 ≤ A := by
    have := trace_parameter_le_measure_bound (measure_index_bound m) (integral_error_bound (measure_index_bound m) A 0) μs (by omega)
    have h' : (f 0 : ℝ) ≤ finite_measure_bound_3 (measure_index_bound m) := by simp only [hf]; exact_mod_cast this
    linarith
  have key := measure_profile_approximation hB h_le_6360 hμs
  have hG := real_measure_profile_le_four_1 hμs
  set S := ∑ a ∈ Finset.Icc 1 A, f a with hS
  set Ω := measure_threshold (measure_index_bound m) with h_arg_14319
  have h_ne_zero_348 : 0 < Ω := by linarith
  have h_loc_7700 : Ω / A * S ≤ finite_measure_bound_3 (measure_index_bound m) / 96 * real_measure_profile μs + 7 * Ω + 1 := by
    have := (abs_le.mp key).2
    simp only [hS, hf]
    linarith
  have h_le_7875 : S ≤ A * measure_scale m * real_measure_profile μs + 7 * A + A / Ω := by
    have e1 : S = A / Ω * (Ω / A * S) := by field_simp
    have e2 : A / Ω * (finite_measure_bound_3 (measure_index_bound m) / 96 * real_measure_profile μs + 7 * Ω + 1) =
        A * measure_scale m * real_measure_profile μs + 7 * A + A / Ω := by
      unfold measure_scale
      rw [← h_arg_14319]
      field_simp
    rw [e1, ← e2]
    exact mul_le_mul_of_nonneg_left h_loc_7700 (by positivity)
  have h_loc_14512 : (A : ℝ) / Ω ≤ A := div_le_self h_ne_zero_861.le h_mem_2487
  have h_loc_23369 : (A : ℝ) * measure_scale m * real_measure_profile μs ≤ A * measure_scale m * 4 :=
    mul_le_mul_of_nonneg_left hG (by positivity)
  linarith

end com_125
