module
public import P.FiniteFamilyType_M31606

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate

open com_125 ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.CutOutInWeight_1

theorem scale_term_eq_mul_unit (h η : ℝ) (k : ℤ) : is_term_mul h η k = h * is_term_mul 1 η k := by
  simp [is_term_mul]

theorem measure_error_rescale_1 {h : ℝ} (hh : 0 < h) (β : ℝ) (r : ℕ) (b c : ℝ) (l : ℕ) (t : ℝ) :
    measure_error_bound h β r b c l (h * t) = measure_error_bound 1 β r b c l t := by
  unfold measure_error_bound scale_by_seven_fifths
  have h1 : min (7 / 5 * h * b) (h * t) = h * min (7 / 5 * 1 * b) t := by
    rw [mul_min_of_nonneg _ _ hh.le]; ring_nf
  have h2 : max 0 (6 * (h * min (7 / 5 * 1 * b) t) - 3 * (7 / 5 * h) * b - 2 * (h * t)) =
      h * max 0 (6 * min (7 / 5 * 1 * b) t - 3 * (7 / 5 * 1) * b - 2 * t) := by
    rw [mul_max_of_nonneg _ _ hh.le]; ring_nf
  rw [h1, h2]
  rcases eq_or_ne ((scale_threshold β r : ℕ) : ℝ) 0 with hρ | hρ
  · simp [hρ]
  · rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero three_ne_zero (mul_ne_zero (by norm_num) hh.ne')) hρ)
      (mul_ne_zero (by norm_num) hρ)]
    ring

theorem interval_index_scale_iff {h : ℝ} (hh : 0 < h) (η β : ℝ) (k : ℤ) : interval_index_condition h η β k ↔ interval_index_condition 1 η β k := by
  unfold interval_index_condition scale_by_seven_fifths is_term_mul
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

theorem projection_eq_unit_scale {h : ℝ} (hh : 0 < h) (η β : ℝ) (r l : ℕ) : projections_preserve_neg_eigenspace h η β r l = projections_preserve_neg_eigenspace 1 η β r l := by
  funext ν k
  unfold projections_preserve_neg_eigenspace
  rw [scale_term_eq_mul_unit h η k, measure_error_rescale_1 hh]
  by_cases hk : interval_index_condition 1 η β k
  · simp only [(interval_index_scale_iff hh η β k).2 hk, hk, ↓reduceIte]
  · have hk' : ¬interval_index_condition h η β k := fun h' => hk ((interval_index_scale_iff hh η β k).1 h')
    simp only [hk', hk, ↓reduceIte]

theorem measure_error_mono_2 {h : ℝ} (hh : 0 < h) (β : ℝ) (r : ℕ) {l : ℕ} (hl : l ≤ coordinates_of_weight_operator β r) {b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) (μ : ℝ) :
    measure_error_bound h β r b₁ (r * b₁) l μ ≤ measure_error_bound h β r b₂ (r * b₂) l μ := by
  unfold measure_error_bound
  have ha : 0 < scale_by_seven_fifths h := by unfold scale_by_seven_fifths; positivity
  set a := scale_by_seven_fifths h
  have hl' : (l : ℝ) ≤ coordinates_of_weight_operator β r := by exact_mod_cast hl
  have hlo_200 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hd : |(coordinates_of_weight_operator β r : ℝ) / 2 - l| ≤ (coordinates_of_weight_operator β r : ℝ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hab : a * b₁ ≤ a * b₂ := mul_le_mul_of_nonneg_left hb ha.le
  have m1 : min (a * b₁) μ ≤ min (a * b₂) μ := min_le_min_right _ hab
  have dot_product_singleton_words : min (a * b₂) μ ≤ min (a * b₁) μ + (a * b₂ - a * b₁) := by
    rcases min_cases (a * b₁) μ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;>
      linarith [min_le_left (a * b₂) μ, min_le_right (a * b₂) μ]
  have hg : |(6 * min (a * b₂) μ - 3 * a * b₂ - 2 * μ) - (6 * min (a * b₁) μ - 3 * a * b₁ - 2 * μ)| ≤
      3 * (a * b₂ - a * b₁) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hG : |max 0 (6 * min (a * b₂) μ - 3 * a * b₂ - 2 * μ) - max 0 (6 * min (a * b₁) μ - 3 * a * b₁ - 2 * μ)| ≤
      3 * (a * b₂ - a * b₁) := by
    rw [max_comm 0, max_comm 0]; exact (abs_max_sub_max_le_abs _ _ _).trans hg
  have hP := neg_abs_le ((max 0 (6 * min (a * b₂) μ - 3 * a * b₂ - 2 * μ) -
      max 0 (6 * min (a * b₁) μ - 3 * a * b₁ - 2 * μ)) * ((coordinates_of_weight_operator β r : ℝ) / 2 - l))
  rw [abs_mul] at hP
  have h3 := mul_le_mul hG hd (abs_nonneg _) (by linarith)
  have h0 : 0 ≤ a * r * (b₂ - b₁) := mul_nonneg (mul_nonneg ha.le (Nat.cast_nonneg r)) (by linarith)
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem iterated_measure_bound_nonneg_1 {β : ℝ} (hβ : β ≤ 4) (r : ℕ) : 0 ≤ iterated_measure_bound β r := by
  unfold iterated_measure_bound
  exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)


theorem measure_error_bound_le_one {h : ℝ} (hh : 0 < h) (β : ℝ) (r : ℕ) {l : ℕ} (hl : l ≤ coordinates_of_weight_operator β r) {b : ℝ}
    (hb1 : b ≤ 1) (μ : ℝ) : measure_error_bound h β r b (r * b) l μ ≤ 1 := by
  unfold measure_error_bound
  have ha : 0 < scale_by_seven_fifths h := by unfold scale_by_seven_fifths; positivity
  set a := scale_by_seven_fifths h
  have hl' : (l : ℝ) ≤ coordinates_of_weight_operator β r := by exact_mod_cast hl
  have hlo_200 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hlo_118 : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hg : 6 * min (a * b) μ - 3 * a * b - 2 * μ ≤ a * b := by
    rcases min_cases (a * b) μ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  have hab : a * b ≤ a := mul_le_of_le_one_right ha.le hb1
  have hG : max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) ≤ a :=
    max_le ha.le (hg.trans hab)
  have hne_106 : 0 ≤ max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) := le_max_left _ _
  have hd : max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) * ((coordinates_of_weight_operator β r : ℝ) / 2 - l) ≤
      a * ((coordinates_of_weight_operator β r : ℝ) / 2) :=
    (mul_le_mul_of_nonneg_left (by linarith) hne_106).trans (mul_le_mul_of_nonneg_right hG (by positivity))
  have e1 : a * r * b ≤ a * r := mul_le_of_le_one_right (by positivity) hb1
  have e2 : a * (coordinates_of_weight_operator β r : ℝ) * b ≤ a * coordinates_of_weight_operator β r := mul_le_of_le_one_right (by positivity) hb1
  have hρ : ((scale_threshold β r : ℕ) : ℝ) = coordinates_of_weight_operator β r + 2 * r := by simp [scale_threshold]
  apply div_le_one_of_le₀ _ (by positivity)
  rw [hρ]
  nlinarith [mul_nonneg ha.le hlo_118, mul_nonneg ha.le hr0]

theorem projection_weight_le_one {h : ℝ} (hh : 0 < h) (η : ℝ) {β : ℝ} (hβ : β ≤ 4) (r : ℕ) {l : ℕ} (hl : l ≤ coordinates_of_weight_operator β r)
    (ν : ℕ) (k : ℤ) : projections_preserve_neg_eigenspace h η β r l ν k ≤ 1 := by
  unfold projections_preserve_neg_eigenspace
  split_ifs
  · rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_one]
    have hb1 : max 0 (1 - (ν : ℝ) / r) ≤ 1 :=
      max_le (by norm_num) (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have := measure_error_bound_le_one hh β r hl hb1 (is_term_mul h η k)
    linarith [iterated_measure_bound_nonneg_1 hβ r]
  · exact zero_le_one

theorem antitone_projected_weight {h : ℝ} (hh : 0 < h) (η β : ℝ) (r : ℕ) {l : ℕ} (hl : l ≤ coordinates_of_weight_operator β r) (k : ℤ) :
    Antitone fun ν => projections_preserve_neg_eigenspace h η β r l ν k := by
  intro ν₁ ν₂ hν
  simp only [projections_preserve_neg_eigenspace]
  split_ifs
  · apply Real.toNNReal_le_toNNReal
    apply sub_le_sub_right
    apply measure_error_mono_2 hh β r hl
    apply max_le_max le_rfl
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (by exact_mod_cast hν) (Nat.cast_nonneg _)
  · exact le_rfl

theorem projected_weight_eq_zero {h : ℝ} (hh : 0 < h) (η : ℝ) {β : ℝ} (hβ : β ≤ 4) (r l : ℕ) {ν : ℕ} (hν : r ≤ ν)
    (k : ℤ) : projections_preserve_neg_eigenspace h η β r l ν k = 0 := by
  unfold projections_preserve_neg_eigenspace
  split_ifs
  · rw [Real.toNNReal_eq_zero, sub_nonpos]
    have hθ := iterated_measure_bound_nonneg_1 hβ r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h0 : scale_threshold β 0 = 0 := by simp [scale_threshold, coordinates_of_weight_operator]
      simp [measure_error_bound, h0, hθ]
    · have hb : max 0 (1 - (ν : ℝ) / r) = 0 := by
        apply max_eq_left
        rw [sub_nonpos, le_div_iff₀ (by exact_mod_cast hr), one_mul]
        exact_mod_cast hν
      rw [hb]
      have hμ : 0 < is_term_mul h η k := by unfold is_term_mul; exact mul_pos hh (Real.exp_pos _)
      have hz : measure_error_bound h β r 0 (r * 0) l (is_term_mul h η k) = 0 := by
        unfold measure_error_bound
        rw [mul_zero, mul_zero, mul_zero, min_eq_left hμ.le, max_eq_left (by linarith)]
        simp
      rw [hz]; exact hθ
  · rfl

theorem interval_of_projection_ne_zero {h η β : ℝ} {r l ν : ℕ} {k : ℤ} (hP : projections_preserve_neg_eigenspace h η β r l ν k ≠ 0) : interval_index_condition h η β k := by
  by_contra hk
  exact hP (by simp only [projections_preserve_neg_eigenspace, hk, ↓reduceIte])

theorem exp_interval_bounds {η β : ℝ} (hβ : β ≤ 1 / 20) {k : ℤ} (hk : interval_index_condition 1 η β k) :
    1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47 := by
  obtain ⟨h1, h2⟩ := hk
  simp only [scale_by_seven_fifths, is_term_mul] at h1 h2
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

theorem nonneg_of_one_lt_exp_mul {η : ℝ} (hη : 0 < η) {k : ℤ} (h1 : 1 < Real.exp (k * η)) : 0 ≤ k := by
  by_contra hk
  rw [not_le] at hk
  have h2 : (k : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk.le) hη.le
  have h3 := Real.exp_le_one_iff.mpr h2
  linarith

theorem lt_threshold_of_exp_lt_two {η : ℝ} (hη : 0 < η) {k : ℤ} (h2 : Real.exp ((k + 1) * η) < 2) : k < integer_threshold η := by
  unfold integer_threshold
  have h3 : ((k : ℝ) + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2
  have h4 : (k : ℝ) + 1 < Real.log 2 / η := (lt_div_iff₀ hη).mpr h3
  exact Int.lt_ceil.mpr (by linarith)

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate
