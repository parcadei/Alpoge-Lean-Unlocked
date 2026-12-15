module
public import P.LipschitzCutoff_M63198
public import P.LeLogErrorTerm_M28156

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace com_125

variable {e : ℝ → ℝ} {η h : ℝ}

namespace FiniteMeasureBounds_1

theorem exp_neg_lt_one_sub_quarter (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5) : Real.exp (-η) < 1 - η / 4 := by
  have h1 : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
  have h2 : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (-η) := Real.exp_pos _
  nlinarith

end FiniteMeasureBounds_1

open FiniteMeasureBounds_1

theorem log_scale_error_eq_zero (he : LipschitzCutoff η e) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5) (hh : 0 < h) {r : ℤ}
    (hr : (log_scale_index η h : ℤ) < |r|) : log_scale_error_1 e h r = 0 := by
  by_contra eva_108
  have hs := he.supp _ eva_108
  have hρ : η / h ≤ (log_scale_index η h : ℝ) := Nat.le_ceil _
  have h1 : ((log_scale_index η h : ℤ) : ℝ) + 1 ≤ |(r : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast (show (log_scale_index η h : ℤ) + 1 ≤ |r| by omega)
  have h2 : η < |(r : ℝ)| * h := by
    have : η / h < |(r : ℝ)| := by push_cast at h1; linarith
    rwa [div_lt_iff₀ hh] at this
  rcases le_or_gt 0 r with h0 | h0
  · have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast h0
    rw [abs_of_nonneg hr0] at h2
    have h3 : Real.exp η < Real.exp (r * h) := Real.exp_lt_exp.mpr h2
    have h4 : η + 1 ≤ Real.exp η := Real.add_one_le_exp η
    linarith [hs.2]
  · have hr0 : (r : ℝ) < 0 := by exact_mod_cast h0
    rw [abs_of_neg hr0] at h2
    have h3 : Real.exp (r * h) < Real.exp (-η) := Real.exp_lt_exp.mpr (by linarith)
    linarith [hs.1, exp_neg_lt_one_sub_quarter       hη complex_coordinates]

namespace FiniteMeasureBounds_1

theorem sum_log_error_reflect (j₁ j₂ t : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, log_scale_error_1 e h (t - j) = ∑ r ∈ Finset.Ioc (t - j₂) (t - j₁), log_scale_error_1 e h r := by
  apply Finset.sum_nbij' (fun j => t - j) (fun r => t - r)
  · intro j hj; simp only [Finset.mem_Ico, Finset.mem_Ioc] at hj ⊢; omega
  · intro r hr; simp only [Finset.mem_Ico, Finset.mem_Ioc] at hr ⊢; omega
  · intro j _; ring
  · intro r _; ring
  · intro j _; rfl

theorem sum_log_error_symmetric (he : LipschitzCutoff η e) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5) (hh : 0 < h) (s : Finset ℤ) :
    ∑ r ∈ s, log_scale_error_1 e h r =
      ∑ r ∈ s.filter (fun r => -(log_scale_index η h : ℤ) ≤ r ∧ r ≤ log_scale_index η h), log_scale_error_1 e h r := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with hr
  · rfl
  · exact log_scale_error_eq_zero he hη complex_coordinates hh (by rw [lt_abs]; omega)

theorem log_scale_error_sum_bound (he : LipschitzCutoff η e) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ t : ℤ) :
    log_window_weight e η h j₁ j₂ t = (∑ r ∈ (Finset.Ioc (t - j₂) (t - j₁)).filter
      (fun r => -(log_scale_index η h : ℤ) ≤ r ∧ r ≤ log_scale_index η h), log_scale_error_1 e h r) / log_error_term e η h := by
  rw [log_window_weight, sum_log_error_reflect, sum_log_error_symmetric he hη complex_coordinates hh]

theorem log_error_term_nonneg (he : LipschitzCutoff η e) : 0 ≤ log_error_term e η h :=
  Finset.sum_nonneg fun _ _ => he.nonneg _

end FiniteMeasureBounds_1

theorem log_error_term_lower_bound (he : LipschitzCutoff η e) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) :
    η / (50 * h) ≤ log_error_term e η h := by
  set M := ⌊η / (9 * h)⌋₊ with hM
  have hX : 500 ≤ η / h := by rw [le_div_iff₀ hh]; nlinarith
  have h_loc_102 : η / (9 * h) = η / h / 9 := by field_simp
  have h_le_5587 : (M : ℝ) * h ≤ η / 9 := by
    have := Nat.floor_le (show 0 ≤ η / (9 * h) by positivity)
    rw [← hM] at this
    calc (M : ℝ) * h ≤ η / (9 * h) * h := by gcongr
      _ = η / 9 := by field_simp
  have h_le_1913 : η / h / 9 < (M : ℝ) + 1 := by rw [← h_loc_102, hM]; exact Nat.lt_floor_add_one _
  have h_le_4686 : M ≤ log_scale_index η h := by
    refine (Nat.floor_le_floor ?_).trans (Nat.floor_le_ceil _)
    exact div_le_div_of_nonneg_left hη.le hh (by linarith)
  have hsub : Finset.Icc (-(M : ℤ)) M ⊆ Finset.Icc (-(log_scale_index η h : ℤ)) (log_scale_index η h) := by
    intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
  have hei_109 : ∀ r ∈ Finset.Icc (-(M : ℤ)) M, (1 / 8 : ℝ) ≤ log_scale_error_1 e h r := by
    intro r hr
    simp only [Finset.mem_Icc] at hr
    have hr' : |(r : ℝ)| ≤ M := by
      rw [abs_le]; constructor <;> [exact_mod_cast (show -(M : ℤ) ≤ r from hr.1); exact_mod_cast hr.2]
    have h_loc_1577 : |(r : ℝ) * h| ≤ η / 9 := by
      rw [abs_mul, abs_of_pos hh]; exact (mul_le_mul_of_nonneg_right hr' hh.le).trans h_le_5587
    rw [abs_le] at h_loc_1577
    apply he.low
    constructor
    · linarith [Real.add_one_le_exp ((r : ℝ) * h)]
    · have h1 : Real.exp ((r : ℝ) * h) ≤ Real.exp (η / 9) := Real.exp_le_exp.mpr h_loc_1577.2
      have h2 : Real.exp (η / 9) < 1 / (1 - η / 9) :=
        Real.exp_bound_div_one_sub_of_interval' (by positivity) (by linarith)
      have h3 : 1 / (1 - η / 9) ≤ 1 + η / 8 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
  have hcard : ((Finset.Icc (-(M : ℤ)) M).card : ℝ) = 2 * M + 1 := by
    rw [Int.card_Icc]
    have : (M + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    rw [this]; push_cast; ring
  calc η / (50 * h) = η / h / 50 := by field_simp
    _ ≤ (2 * M + 1) * (1 / 8) := by nlinarith
    _ = ((Finset.Icc (-(M : ℤ)) M).card : ℝ) * (1 / 8) := by rw [hcard]
    _ ≤ ∑ r ∈ Finset.Icc (-(M : ℤ)) M, log_scale_error_1 e h r := by
        rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ hei_109
    _ ≤ log_error_term e η h :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => he.nonneg _

theorem log_window_add {j₁ j₂ j₃ : ℤ} (h₁₂ : j₁ ≤ j₂) (h₂₃ : j₂ ≤ j₃) (t : ℤ) :
    log_window_weight e η h j₁ j₂ t + log_window_weight e η h j₂ j₃ t = log_window_weight e η h j₁ j₃ t := by
  rw [log_window_weight, log_window_weight, log_window_weight, ← add_div, ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive j₁ j₂ j₃),
    Finset.Ico_union_Ico_eq_Ico h₁₂ h₂₃]

theorem log_window_weight_mem_unit_interval (he : LipschitzCutoff η e) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100)
    (j₁ j₂ t : ℤ) : log_window_weight e η h j₁ j₂ t ∈ Set.Icc 0 1 := by
  have hS : 0 < log_error_term e η h := lt_of_lt_of_le (by positivity) (log_error_term_lower_bound he hη complex_coordinates hh hh')
  rw [log_scale_error_sum_bound he hη complex_coordinates hh]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => he.nonneg _) hS.le
  · rw [div_le_one hS, log_error_term]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hr ⊢; omega
    · intro _ _ _; exact he.nonneg _

theorem log_window_weight_eq_zero (he : LipschitzCutoff η e) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5) (hh : 0 < h) {j₁ j₂ t : ℤ}
    (ht : t ∉ Set.Ico (j₁ - log_scale_index η h) (j₂ + log_scale_index η h)) : log_window_weight e η h j₁ j₂ t = 0 := by
  rw [log_scale_error_sum_bound he hη complex_coordinates hh]
  rw [Set.mem_Ico] at ht
  have : (Finset.Ioc (t - j₂) (t - j₁)).filter (fun r => -(log_scale_index η h : ℤ) ≤ r ∧ r ≤ log_scale_index η h) = ∅ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
  rw [this, Finset.sum_empty, zero_div]

theorem log_window_weight_eq_one (he : LipschitzCutoff η e) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100)
    {j₁ j₂ t : ℤ} (ht : t ∈ Set.Ico (j₁ + log_scale_index η h) (j₂ - log_scale_index η h)) :
    log_window_weight e η h j₁ j₂ t = 1 := by
  have hS : 0 < log_error_term e η h := lt_of_lt_of_le (by positivity) (log_error_term_lower_bound he hη complex_coordinates hh hh')
  rw [log_scale_error_sum_bound he hη complex_coordinates hh]
  rw [Set.mem_Ico] at ht
  have : (Finset.Ioc (t - j₂) (t - j₁)).filter (fun r => -(log_scale_index η h : ℤ) ≤ r ∧ r ≤ log_scale_index η h) =
      Finset.Icc (-(log_scale_index η h : ℤ)) (log_scale_index η h) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [this]
  exact div_self hS.ne'

theorem log_window_monotone_on_left (he : LipschitzCutoff η e) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ : ℤ) :
    MonotoneOn (log_window_weight e η h j₁ j₂) (Set.Iic (j₂ - log_scale_index η h - 1)) := by
  intro t _ t' ht' htt'
  simp only [Set.mem_Iic] at ht'
  rw [log_scale_error_sum_bound he hη complex_coordinates hh, log_scale_error_sum_bound he hη complex_coordinates hh]
  apply div_le_div_of_nonneg_right _ (log_error_term_nonneg he)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ioc] at hr ⊢; omega
  · intro _ _ _; exact he.nonneg _

theorem log_window_antitone_on_right (he : LipschitzCutoff η e) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ : ℤ) :
    AntitoneOn (log_window_weight e η h j₁ j₂) (Set.Ici (j₁ + log_scale_index η h)) := by
  intro t ht t' _ htt'
  simp only [Set.mem_Ici] at ht
  rw [log_scale_error_sum_bound he hη complex_coordinates hh, log_scale_error_sum_bound he hη complex_coordinates hh]
  apply div_le_div_of_nonneg_right _ (log_error_term_nonneg he)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ioc] at hr ⊢; omega
  · intro _ _ _; exact he.nonneg _

theorem log_interval_pointwise_bound (he : LipschitzCutoff η e) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β μ : ℝ} (hβ : 0 < β) {t j : ℤ}
    (hμ : μ ∈ Set.Icc (β * Real.exp (t * h)) (β * Real.exp ((t + 1) * h))) :
    |e (μ / (β * Real.exp (j * h))) - log_scale_error_1 e h (t - j)| ≤ 5 * h / η :=
  IntegerIntervalBounds.log_window_pointwise_error he hη complex_coordinates hh hh' hβ hμ

theorem scaled_sum_le_log_interval_integral (he : LipschitzCutoff η e) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β : ℝ} (hβ : 0 < β) (j₁ j₂ : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) * (∫ x, e x) / log_error_term e η h ≤
      (∫ μ, log_interval_term e η h β j₁ j₂ μ) + 500 * (β * Real.exp ((j₂ + log_scale_index η h) * h)) * h / η ^ 2 :=
  IntegerIntervalBounds.log_interval_integral_lower_bound he hη complex_coordinates hh hh' hβ j₁ j₂

theorem sum_exp_div_log_error_le (he : LipschitzCutoff η e) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β : ℝ} (hβ : 0 < β) (j₁ j₂ : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) / log_error_term e η h ≤
      100 * (β * Real.exp ((j₂ + log_scale_index η h) * h)) / η :=
  IntegerIntervalBounds.sum_exp_div_log_error_le_1 he hη complex_coordinates hh hh' hβ j₁ j₂

end com_125
