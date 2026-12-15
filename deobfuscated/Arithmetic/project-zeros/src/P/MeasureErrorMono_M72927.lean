module
public import P.CoordinatesOfWeightOperator_M75473

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteNormSum

open ExtendedRiemannHypothesis_1.CutOutInWeight_1

open Classical

theorem measure_error_rescale {h β : ℝ} {r : ℕ} (hh : 0 < h) (b c : ℝ) (l : ℕ) (E : ℝ) :
    measure_error_bound h β r b c l (h * E) = measure_error_bound 1 β r b c l E := by
  unfold measure_error_bound scale_by_seven_fifths
  rw [show 7 / 5 * h * b = h * (7 / 5 * 1 * b) by ring, ← mul_min_of_nonneg _ _ hh.le,
    show 6 * (h * min (7 / 5 * 1 * b) E) - 3 * (7 / 5 * h) * b - 2 * (h * E) =
      h * (6 * min (7 / 5 * 1 * b) E - 3 * (7 / 5 * 1) * b - 2 * E) by ring,
    show ∀ X : ℝ, max 0 (h * X) = h * max 0 X from fun X => by
      rw [mul_max_of_nonneg _ _ hh.le, mul_zero]]
  rw [show ∀ X Y Z : ℝ, 3 * (7 / 5 * h) * X + h * Y * Z = h * (3 * (7 / 5 * 1) * X + Y * Z) from
      fun X Y Z => by ring,
    show 3 * (7 / 5 * h) * (scale_threshold β r : ℝ) = h * (3 * (7 / 5 * 1) * scale_threshold β r) by ring,
    mul_div_mul_left _ _ hh.ne']

theorem interval_index_condition_rescale {h η β : ℝ} (hh : 0 < h) (k : ℤ) : interval_index_condition h η β k ↔ interval_index_condition 1 η β k := by
  simp only [interval_index_condition, scale_by_seven_fifths, is_term_mul, mul_one, one_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩ <;> nlinarith

theorem exponential_index_window_bounds {h η β : ℝ} (hh : 0 < h) (hη : 0 < η) (hβ' : β ≤ 1 / 20) {k : ℤ}
    (hk : interval_index_condition h η β k) :
    0 < k ∧ 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47 ∧ k < integer_threshold η := by
  rw [interval_index_condition_rescale hh] at hk
  simp only [interval_index_condition, scale_by_seven_fifths, is_term_mul, one_mul] at hk
  obtain ⟨h1, h2⟩ := hk
  have e1 : (1.33 : ℝ) ≤ Real.exp (k * η) := by norm_num at h1 ⊢; linarith
  have e2 : Real.exp ((k + 1) * η) ≤ 1.47 := by norm_num at h2 ⊢; linarith
  have matrix_comparison_of_local_data : 0 < (k : ℝ) * η := by
    rw [← Real.one_lt_exp_iff]
    norm_num at e1; linarith
  have h_lt_380 : (0 : ℝ) < k := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  refine ⟨by exact_mod_cast h_lt_380, e1, e2, ?_⟩
  have hlt : ((k : ℝ) + 1) * η < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    norm_num at e2; linarith
  unfold integer_threshold
  rw [Int.lt_ceil, lt_div_iff₀ hη]
  nlinarith

theorem measure_error_mono_2 {h β : ℝ} {r : ℕ} (hh : 0 < h) {l : ℕ} (hl : l ≤ coordinates_of_weight_operator β r) (μ : ℝ) {b b' : ℝ}
    (hb : b ≤ b') : measure_error_bound h β r b (r * b) l μ ≤ measure_error_bound h β r b' (r * b') l μ := by
  have ha : 0 < scale_by_seven_fifths h := by unfold scale_by_seven_fifths; positivity
  unfold measure_error_bound
  apply div_le_div_of_nonneg_right _ (by positivity)
  set a := scale_by_seven_fifths h
  have hab : a * b ≤ a * b' := mul_le_mul_of_nonneg_left hb ha.le
  have hm1 : min (a * b) μ ≤ min (a * b') μ := min_le_min_right _ hab
  have par_101 : min (a * b') μ ≤ min (a * b) μ + a * (b' - b) := by
    rcases le_total (a * b) μ with h1 | h1
    · rw [min_eq_left h1]
      exact (min_le_left _ _).trans (by nlinarith)
    · rw [min_eq_right h1, min_eq_right (h1.trans hab)]
      nlinarith
  have hg : |max 0 (6 * min (a * b') μ - 3 * a * b' - 2 * μ) - max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ)|
      ≤ 3 * (a * (b' - b)) := by
    have habs := abs_max_sub_max_le_abs (6 * min (a * b') μ - 3 * a * b' - 2 * μ)
      (6 * min (a * b) μ - 3 * a * b - 2 * μ) (0 : ℝ)
    rw [max_comm _ (0 : ℝ), max_comm _ (0 : ℝ)] at habs
    refine habs.trans ?_
    rw [abs_le]
    constructor <;> nlinarith
  obtain ⟨hg1, hg2⟩ := abs_le.1 hg
  have hl' : (l : ℝ) ≤ coordinates_of_weight_operator β r := by exact_mod_cast hl
  have hd : 0 ≤ a * (b' - b) := mul_nonneg ha.le (sub_nonneg.2 hb)
  set M := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ)
  set M' := max 0 (6 * min (a * b') μ - 3 * a * b' - 2 * μ)
  rcases le_total 0 ((coordinates_of_weight_operator β r : ℝ) / 2 - l) with hs | hs
  · have := mul_nonneg (by linarith : 0 ≤ M' - M + 3 * (a * (b' - b))) hs
    have := mul_nonneg hd (by positivity : (0 : ℝ) ≤ r + l)
    nlinarith
  · have := mul_nonneg (by linarith : 0 ≤ 3 * (a * (b' - b)) - (M' - M)) (neg_nonneg.2 hs)
    have := mul_nonneg hd (by linarith : (0 : ℝ) ≤ r + coordinates_of_weight_operator β r - l + r)
    nlinarith

theorem antitone_projected_weight {h η β : ℝ} {r : ℕ} (hh : 0 < h) {l : ℕ} (hl : l ≤ coordinates_of_weight_operator β r) (k : ℤ) :
    Antitone fun ν => projections_preserve_neg_eigenspace h η β r l ν k := by
  intro ν ν' hνν'
  simp only [projections_preserve_neg_eigenspace]
  split_ifs with hI
  · apply Real.toNNReal_le_toNNReal
    apply sub_le_sub_right
    apply measure_error_mono_2 hh hl
    apply max_le_max le_rfl
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (by exact_mod_cast hνν') (Nat.cast_nonneg _)
  · exact le_rfl

theorem iterated_measure_bound_nonneg_1 {β : ℝ} (h_lt_1299 : β ≤ 4) (r : ℕ) : 0 ≤ iterated_measure_bound β r := by
  unfold iterated_measure_bound
  exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)

theorem projected_weight_eq_zero {h η β : ℝ} {r : ℕ} (hh : 0 < h) (h_lt_1299 : β ≤ 4) (l : ℕ) {ν : ℕ} (hν : r ≤ ν)
    (k : ℤ) : projections_preserve_neg_eigenspace h η β r l ν k = 0 := by
  simp only [projections_preserve_neg_eigenspace]
  split_ifs with hI
  · rw [Real.toNNReal_eq_zero]
    have hθ := iterated_measure_bound_nonneg_1 h_lt_1299 r
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      have h0 : scale_threshold β 0 = 0 := by simp [scale_threshold, coordinates_of_weight_operator]
      simpa [measure_error_bound, h0] using hθ
    · have hμ : 0 < is_term_mul h η k := by unfold is_term_mul; positivity
      have hb : max 0 (1 - (ν : ℝ) /     r) = 0 := by
        apply max_eq_left
        rw [sub_nonpos, one_le_div (by   exact_mod_cast hr)]
        exact_mod_cast hν
      rw [hb]
      have hz : measure_error_bound h β r 0 (r * 0) l (is_term_mul h η k) = 0 := by
        unfold measure_error_bound
        simp only [mul_zero, zero_div,   add_zero, min_eq_left hμ.le, zero_sub]
        rw [max_eq_left (by linarith)]
        simp
      linarith
  · rfl

theorem projection_weight_le_one {h η β : ℝ} {r : ℕ} (hh : 0 < h) (h_le_7790 : β ≤ 3) (hr : 1 ≤ r)
    (l ν : ℕ) (k : ℤ) : projections_preserve_neg_eigenspace h η β r l ν k ≤ 1 := by
  simp only [projections_preserve_neg_eigenspace]
  split_ifs with hI
  · rw [Real.toNNReal_le_one]
    have ha : 0 < scale_by_seven_fifths h := by unfold scale_by_seven_fifths; positivity
    have hμ : 0 < is_term_mul h η k := by unfold is_term_mul; positivity
    have h_loc_9494 : is_term_mul h η k ≤ scale_by_seven_fifths h * (1 + β) := hI.2
    have hρ : (0 : ℝ) < scale_threshold β r := by
      unfold scale_threshold; have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      push_cast; positivity
    set a := scale_by_seven_fifths h
    set μ := is_term_mul h η k
    set b := max 0 (1 - (ν : ℝ) / r)
    have analytic_polynomial_condition_of_special_linear : 0 ≤ b := le_max_left _ _
    have hb1 : b ≤ 1 := max_le zero_le_one (by
      have : 0 ≤ (ν : ℝ) / r := by positivity
      linarith)
    have hA : 0 < 3 * a * scale_threshold β r := by positivity
    have h_loc_5377 : iterated_measure_bound β r * (3 * a * scale_threshold β r) = (2 - β / 2) * coordinates_of_weight_operator β r * a := by
      unfold iterated_measure_bound; field_simp
    set M := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ)
    have first_period_eq : 0 ≤ M := le_max_left _ _
    have h_le_405 : M ≤ μ := by
      apply max_le hμ.le
      rcases le_total (a * b) μ with h1 | h1
      · rw [min_eq_left h1]; linarith
      · rw [min_eq_right h1]; linarith
    have hlo_200 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    have hr' : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
    have h_loc_5812 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have h1 : M * ((coordinates_of_weight_operator β r : ℝ) / 2 - l) ≤ M * ((coordinates_of_weight_operator β r : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) first_period_eq
    have h2 : M * ((coordinates_of_weight_operator β r : ℝ) / 2) ≤ μ * ((coordinates_of_weight_operator β r : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right h_le_405 (by positivity)
    have h3 : μ * ((coordinates_of_weight_operator β r : ℝ) / 2) ≤ a * (1 + β) * ((coordinates_of_weight_operator β r : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right h_loc_9494 (by positivity)
    have h4 : 3 * a * (r * b + coordinates_of_weight_operator β r * b / 2) ≤ 3 * a * (r + coordinates_of_weight_operator β r / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    have h5 : 0 ≤ (3 - β) * (a * coordinates_of_weight_operator β r) := mul_nonneg (by linarith) (by positivity)
    have abv_100 : 0 ≤ a * r := by positivity
    unfold measure_error_bound
    rw [sub_le_iff_le_add, div_le_iff₀ hA, add_mul, h_loc_5377]
    unfold scale_threshold
    push_cast
    nlinarith
  · exact zero_le_one

theorem interval_index_of_projection_ne_zero {h η β : ℝ} {r l ν : ℕ} {k : ℤ} (eva_108 : projections_preserve_neg_eigenspace h η β r l ν k ≠ 0) : interval_index_condition h η β k := by
  by_contra hI
  exact eva_108 (by simp [projections_preserve_neg_eigenspace, hI])

theorem predicate_iff_lt_filter_card {r : ℕ} {p : ℕ → Prop} [DecidablePred p]
    (h_loc_3218 : ∀ ν ν', ν' ≤ ν → p ν → p ν') (hlt : ∀ ν, p ν → ν < r) (ν : ℕ) :
    p ν ↔ ν < ((Finset.range r).filter p).card := by
  constructor
  · intro hc
    have hsub : Finset.range (ν + 1) ⊆ (Finset.range r).filter p := by
      intro ν' hν'
      rw [Finset.mem_range] at hν'
      have := h_loc_3218 ν ν' (Nat.lt_succ_iff.1 hν') hc
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hlt _ this), this⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega
  · intro hν
    by_contra hc
    have hsub : (Finset.range r).filter p ⊆ Finset.range ν := by
      intro ν' hν'
      rw [Finset.mem_range]
      by_contra has_independent_restrictions
      exact hc (h_loc_3218 ν' ν (not_lt.1 has_independent_restrictions) (Finset.mem_filter.1 hν').2)
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega


end ExtendedRiemannHypothesis_1.FiniteNormSum
