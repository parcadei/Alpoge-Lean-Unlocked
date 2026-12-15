module
public import P.LogWindowWeightEqZero_M24022

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.ArithmeticAverages_1

private theorem exp_grid_brackets {β h μ : ℝ} (hβ : 0 < β) (hh : 0 < h) (hμ : 0 < μ) :
    β * Real.exp ((⌊Real.log (μ / β) / h⌋ : ℝ) * h) ≤ μ ∧
      μ < β * Real.exp (((⌊Real.log (μ / β) / h⌋ : ℝ) + 1) * h) := by
  set t := ⌊Real.log (μ / β) / h⌋
  have h1 : (t : ℝ) ≤ Real.log (μ / β) / h := Int.floor_le _
  have h2 : Real.log (μ / β) / h < (t : ℝ) + 1 := Int.lt_floor_add_one _
  have hμβ : 0 < μ / β := div_pos hμ hβ
  constructor
  · have h3 : (t : ℝ) * h ≤ Real.log (μ / β) := by rwa [le_div_iff₀ hh] at h1
    have h4 := Real.exp_le_exp.mpr h3
    rw [Real.exp_log hμβ, le_div_iff₀ hβ] at h4
    linarith [mul_comm β (Real.exp ((t : ℝ) * h))]
  · have h3 : Real.log (μ / β) < ((t : ℝ) + 1) * h := by rwa [div_lt_iff₀ hh] at h2
    have h4 := Real.exp_lt_exp.mpr h3
    rw [Real.exp_log hμβ, div_lt_iff₀ hβ] at h4
    linarith [mul_comm β (Real.exp (((t : ℝ) + 1) * h))]

private theorem log_scale_index_bounds {η h : ℝ} (hη : 0 < η) (hh : 0 < h) :
    η ≤ (log_scale_index η h : ℝ) * h ∧ (log_scale_index η h : ℝ) * h ≤ η + h := by
  have h1 : η / h ≤ (log_scale_index η h : ℝ) := Nat.le_ceil _
  have h2 : (log_scale_index η h : ℝ) < η / h + 1 := Nat.ceil_lt_add_one (by positivity)
  constructor
  · rwa [div_le_iff₀ hh] at h1
  · have h3 : (log_scale_index η h : ℝ) * h < (η / h + 1) * h := mul_lt_mul_of_pos_right h2 hh
    have h4 : (η / h + 1) * h = η + h := by field_simp
    linarith

private theorem exp_neg_le_one_sub_quarter {η : ℝ} (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5) : Real.exp (-η) ≤ 1 - η / 4 := by
  have hpos := Real.exp_pos (-η)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-η) * (1 + η) ≤ 1 := by
    calc Real.exp (-η) * (1 + η) ≤ Real.exp (-η) * Real.exp η := by
          gcongr; linarith [Real.add_one_le_exp η]
      _ = 1 := by rw [← Real.exp_add]; simp
  by_contra eva_108
  push Not at eva_108
  have h1 : (1 - η / 4) * (1 + η) < Real.exp (-η) * (1 + η) := mul_lt_mul_of_pos_right eva_108 (by linarith)
  nlinarith

private theorem scale_value_outside_window {e : ℝ → ℝ} {η h β μ : ℝ} (he : LipschitzCutoff η e) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5)
    (hh : 0 < h) (hβ : 0 < β) (hμ : 0 < μ) {j : ℤ}
    (hj : (log_scale_index η h : ℤ) < |⌊Real.log (μ / β) / h⌋ - j|) :
    e (μ / (β * Real.exp ((j : ℝ) * h))) = 0 := by
  obtain ⟨hlo, hhi⟩ := exp_grid_brackets hβ hh hμ
  set t := ⌊Real.log (μ / β) / h⌋
  by_contra eva_108
  have hx := he.supp _ eva_108
  rw [Set.mem_Ioo] at hx
  have hE : 0 < β * Real.exp ((j : ℝ) * h) := by positivity
  obtain ⟨hρ, -⟩ := log_scale_index_bounds hη hh
  have h_loc_4340 : Real.exp (((t : ℝ) - j) * h) ≤ μ / (β * Real.exp ((j : ℝ) * h)) := by
    rw [le_div_iff₀ hE]
    calc Real.exp (((t : ℝ) - j) * h) * (β * Real.exp ((j : ℝ) * h))
        = β * Real.exp (((t : ℝ) - j) * h + (j : ℝ) * h) := by rw [Real.exp_add]; ring
      _ = β * Real.exp ((t : ℝ) * h) := by rw [show ((t : ℝ) - j) * h + (j : ℝ) * h = (t : ℝ) * h by ring]
      _ ≤ μ := hlo
  have h_loc_152 : μ / (β * Real.exp ((j : ℝ) * h)) < Real.exp (((t : ℝ) - j + 1) * h) := by
    rw [div_lt_iff₀ hE]
    calc μ < β * Real.exp (((t : ℝ) + 1) * h) := hhi
      _ = β * Real.exp (((t : ℝ) - j + 1) * h + (j : ℝ) * h) := by
          rw [show ((t : ℝ) - j + 1) * h + (j : ℝ) * h = ((t : ℝ) + 1) * h by ring]
      _ = Real.exp (((t : ℝ) - j + 1) * h) * (β * Real.exp ((j : ℝ) * h)) := by rw [Real.exp_add]; ring
  rcases lt_abs.mp hj with h1 | h1
  · have h2 : (log_scale_index η h : ℤ) + 1 ≤ t - j := h1
    have h3 : (log_scale_index η h : ℝ) + 1 ≤ (t : ℝ) - j := by exact_mod_cast h2
    have h4 : ((log_scale_index η h : ℝ) + 1) * h ≤ ((t : ℝ) - j) * h := mul_le_mul_of_nonneg_right h3 hh.le
    have h5 := Real.add_one_le_exp (((t : ℝ) - j) * h)
    nlinarith
  · have h2 : t - j + 1 ≤ -(log_scale_index η h : ℤ) := by omega
    have h3 : (t : ℝ) - j + 1 ≤ -(log_scale_index η h : ℝ) := by exact_mod_cast h2
    have h4 : ((t : ℝ) - j + 1) * h ≤ -(log_scale_index η h : ℝ) * h := mul_le_mul_of_nonneg_right h3 hh.le
    have h5 : Real.exp (((t : ℝ) - j + 1) * h) ≤ Real.exp (-η) := Real.exp_le_exp.mpr (by linarith)
    have abv_100 := exp_neg_le_one_sub_quarter hη complex_coordinates
    linarith

private theorem log_scale_support_bounds {e : ℝ → ℝ} {η h β μ : ℝ} (he : LipschitzCutoff η e) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5)
    (hh : 0 < h) (hβ : 0 < β) (hμ : 0 < μ) {j : ℤ}
    (hj : j ∉ Finset.Icc (⌊Real.log (μ / β) / h⌋ - log_scale_index η h) (⌊Real.log (μ / β) / h⌋ + log_scale_index η h)) :
    e (μ / (β * Real.exp ((j : ℝ) * h))) - log_scale_error_1 e h (⌊Real.log (μ / β) / h⌋ - j) = 0 := by
  have h_le_8549 : (log_scale_index η h : ℤ) < |⌊Real.log (μ / β) / h⌋ - j| := by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
    rw [lt_abs]
    omega
  rw [scale_value_outside_window he hη complex_coordinates hh hβ hμ h_le_8549, log_scale_error_eq_zero he hη complex_coordinates hh h_le_8549, sub_zero]

private theorem log_error_sum_estimate {e : ℝ → ℝ} {η h β μ : ℝ} (hμ : 0 < μ) (j₁ j₂ : ℤ) :
    log_interval_term e η h β j₁ j₂ μ =
      (∑ j ∈ Finset.Ico j₁ j₂, log_scale_error_1 e h (⌊Real.log (μ / β) / h⌋ - j)) / log_error_term e η h := by
  simp only [log_interval_term, hμ, ↓reduceIte, log_window_weight]

private theorem scale_value_eq_zero_of_nonpos {e : ℝ → ℝ} {η h β μ : ℝ} (he : LipschitzCutoff η e) (complex_coordinates : η ≤ 1 / 5)
    (hβ : 0 < β) (hμ : μ ≤ 0) (j : ℤ) : e (μ / (β * Real.exp ((j : ℝ) * h))) = 0 := by
  by_contra eva_108
  have h1 := (he.supp _ eva_108).1
  have h2 : μ / (β * Real.exp ((j : ℝ) * h)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hμ (by positivity)
  linarith

private theorem abs_sum_scale_errors_le {e : ℝ → ℝ} {η h β μ : ℝ} (he : LipschitzCutoff η e) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (hβ : 0 < β) (hμ : 0 < μ) (j₁ j₂ : ℤ) :
    |∑ j ∈ Finset.Ico j₁ j₂,
        (e (μ / (β * Real.exp ((j : ℝ) * h))) - log_scale_error_1 e h (⌊Real.log (μ / β) / h⌋ - j))| ≤
      (2 * (log_scale_index η h : ℝ) + 1) * (5 * h / η) := by
  obtain ⟨hlo, hhi⟩ := exp_grid_brackets hβ hh hμ
  set t := ⌊Real.log (μ / β) / h⌋ with ht
  set ρ := log_scale_index η h with hρ
  set D : ℤ → ℝ := fun j => e (μ / (β * Real.exp ((j : ℝ) * h))) - log_scale_error_1 e h (t - j) with hD
  have hsub : ∑ j ∈ Finset.Ico j₁ j₂, D j =
      ∑ j ∈ (Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ)), D j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rfl
    · exact log_scale_support_bounds he hη complex_coordinates hh hβ hμ hj
  have hmem : μ ∈ Set.Icc (β * Real.exp ((t : ℝ) * h)) (β * Real.exp (((t : ℝ) + 1) * h)) := ⟨hlo, hhi.le⟩
  have hcard : ((Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ))).card ≤ 2 * ρ + 1 := by
    calc ((Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ))).card
        ≤ (Finset.Icc (t - ρ) (t + ρ)).card := Finset.card_le_card fun j hj => (Finset.mem_filter.mp hj).2
      _ = 2 * ρ + 1 := by rw [Int.card_Icc]; omega
  change |∑ j ∈ Finset.Ico j₁ j₂, D j| ≤ _
  rw [hsub]
  calc |∑ j ∈ (Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ)), D j|
      ≤ ∑ j ∈ (Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ)), |D j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ (Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ)), 5 * h / η :=
        Finset.sum_le_sum fun j _ => log_interval_pointwise_bound he hη complex_coordinates hh hh' hβ hmem
    _ = ((Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ))).card * (5 * h / η) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (ρ : ℝ) + 1) * (5 * h / η) := by
        gcongr
        exact_mod_cast hcard

theorem abs_log_window_sum_le {e : ℝ → ℝ} {η h β : ℝ} (he : LipschitzCutoff η e) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (hβ : 0 < β) (j₁ j₂ : ℤ) (μ : ℝ) :
    |∑ j ∈ Finset.Ico j₁ j₂, e (μ / (β * Real.exp ((j : ℝ) * h))) / log_error_term e η h - log_interval_term e η h β j₁ j₂ μ| ≤
      550 * h / η := by
  have hS0 : η / (50 * h) ≤ log_error_term e η h := log_error_term_lower_bound he hη complex_coordinates hh hh'
  have h_lt_1189 : 0 < log_error_term e η h := lt_of_lt_of_le (by positivity) hS0
  rcases le_or_gt μ 0 with hμ | hμ
  · have hm : log_interval_term e η h β j₁ j₂ μ = 0 := by simp [log_interval_term, not_lt.mpr hμ]
    simp only [scale_value_eq_zero_of_nonpos he complex_coordinates hβ hμ,         zero_div, Finset.sum_const_zero, hm, sub_zero, abs_zero]
    positivity
  · rw [log_error_sum_estimate hμ, ← Finset.sum_div, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
      abs_of_pos h_lt_1189]
    have key := abs_sum_scale_errors_le he hη complex_coordinates hh hh' hβ hμ j₁ j₂
    obtain ⟨-, h_le_1549⟩ := log_scale_index_bounds hη hh
    have h_lt_190 : h * 15 ≤ η := by nlinarith
    have hnum : 0 ≤ (2 * (log_scale_index η h : ℝ) + 1) * (5 * h / η) := by positivity
    calc _ ≤ (2 * (log_scale_index η h : ℝ) + 1) * (5 * h / η) / log_error_term e η h := by gcongr
      _ ≤ (2 * (log_scale_index η h : ℝ) + 1) * (5 * h / η) / (η / (50 * h)) :=
          div_le_div_of_nonneg_left hnum (by positivity) hS0
      _ ≤ 550 * h / η := by
          rw [div_le_iff₀ (by positivity)]
          have e1 : 550 * h / η * (η / (50 * h)) = 11 := by field_simp; ring
          have e2 : (2 * (log_scale_index η h : ℝ) + 1) * (5 * h / η) = 5 * (2 * ((log_scale_index η h : ℝ) * h) + h) / η := by
            field_simp
          rw [e1, e2, div_le_iff₀ hη]
          nlinarith

theorem log_window_sum_identity {e : ℝ → ℝ} {η h β : ℝ} (he : LipschitzCutoff η e) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (hβ : 0 < β) (j₁ j₂ : ℤ) (μ : ℝ)
    (eva_108 : ∑ j ∈ Finset.Ico j₁ j₂, e (μ / (β * Real.exp ((j : ℝ) * h))) / log_error_term e η h ≠ log_interval_term e η h β j₁ j₂ μ) :
    μ ∈ Set.Icc (β * Real.exp (((j₁ : ℝ) - log_scale_index η h) * h)) (β * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) := by
  rcases le_or_gt μ 0 with hμ | hμ
  · exfalso
    apply eva_108
    have hm : log_interval_term e η h β j₁ j₂ μ = 0 := by simp [log_interval_term, not_lt.mpr hμ]
    simp only [scale_value_eq_zero_of_nonpos he complex_coordinates hβ hμ, zero_div, Finset.sum_const_zero, hm]
  · obtain ⟨hlo, hhi⟩ := exp_grid_brackets hβ hh hμ
    rw [log_error_sum_estimate hμ, ← Finset.sum_div] at eva_108
    have hD : ∑ j ∈ Finset.Ico j₁ j₂,
        (e (μ / (β * Real.exp ((j : ℝ) * h))) - log_scale_error_1 e h (⌊Real.log (μ / β) / h⌋ - j)) ≠ 0 := by
      intro h0
      apply eva_108
      rw [Finset.sum_sub_distrib, sub_eq_zero] at h0
      rw [h0]
    obtain ⟨j, hj, h_le_2821⟩ := Finset.exists_ne_zero_of_sum_ne_zero hD
    have h_le_1637 : j ∈ Finset.Icc (⌊Real.log (μ / β) / h⌋ - log_scale_index η h) (⌊Real.log (μ / β) / h⌋ + log_scale_index η h) := by
      by_contra hnot
      exact h_le_2821 (log_scale_support_bounds he hη complex_coordinates hh hβ hμ hnot)
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_Icc] at h_le_1637
    set t := ⌊Real.log (μ / β) / h⌋
    have h1 : (j₁ : ℝ) - log_scale_index η h ≤ (t : ℝ) := by
      have h3 : j₁ - (log_scale_index η h : ℤ) ≤ t := by omega
      exact_mod_cast h3
    have h2 : (t : ℝ) + 1 ≤ (j₂ : ℝ) + log_scale_index η h := by
      have h3 : t + 1 ≤ j₂ + (log_scale_index η h : ℤ) := by omega
      exact_mod_cast h3
    constructor
    · calc β * Real.exp (((j₁ : ℝ) - log_scale_index η h) * h) ≤ β * Real.exp ((t : ℝ) * h) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h1 hh.le)) hβ.le
        _ ≤ μ := hlo
    · calc μ ≤ β * Real.exp (((t : ℝ) + 1) * h) := hhi.le
        _ ≤ β * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2 hh.le)) hβ.le

end com_125.ArithmeticAverages_1
