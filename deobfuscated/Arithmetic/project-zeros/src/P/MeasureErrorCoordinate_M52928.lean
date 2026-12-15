module
public import P.CoordinatesOfWeightOperator_M75473

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

namespace FiniteWeights_7

theorem positive_part_min_le {A b μ : ℝ} (h_loc_23078 : 0 ≤ A * b) :
    max 0 (6 * min (A * b) μ - 3 * A * b - 2 * μ) ≤ A * b := by
  apply max_le h_loc_23078
  rcases le_total (A * b) μ with hm | hm
  · rw [min_eq_left hm]; linarith
  · rw [min_eq_right hm]; linarith

theorem abs_tent_sub_le {A b₁ b₂ μ : ℝ} (hA : 0 ≤ A) (hb : b₁ ≤ b₂) :
    |max 0 (6 * min (A * b₂) μ - 3 * A * b₂ - 2 * μ) - max 0 (6 * min (A * b₁) μ - 3 * A * b₁ - 2 * μ)|
      ≤ 3 * A * (b₂ - b₁) := by
  have h_loc_23078 : A * b₁ ≤ A * b₂ := mul_le_mul_of_nonneg_left hb hA
  rw [abs_le]
  constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith

theorem scale_by_seven_fifths_pos (hh : 0 < h) : 0 < scale_by_seven_fifths h := by unfold scale_by_seven_fifths; positivity

theorem scale_threshold_pos (hr : 1 ≤ r) : (0 : ℝ) < scale_threshold β r := by
  have : 0 < scale_threshold β r := by unfold scale_threshold; omega
  exact_mod_cast this

theorem scale_term_pos (hh : 0 < h) (k : ℤ) : 0 < is_term_mul h η k := mul_pos hh (Real.exp_pos _)

theorem iterated_measure_bound_nonneg_1 (hN : FiniteScaleParameters h η β r k₀) : 0 ≤ iterated_measure_bound β r := by
  have := hN.beta_le_one_twentieth
  unfold iterated_measure_bound
  exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)

theorem measure_error_mono_2 (hh : 0 < h) (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ coordinates_of_weight_operator β r) (μ : ℝ) {b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) : measure_error_bound h β r b₁ (r * b₁) l μ ≤ measure_error_bound h β r b₂ (r * b₂) l μ := by
  have ha := scale_by_seven_fifths_pos hh
  have hD : 0 < 3 * scale_by_seven_fifths h * (scale_threshold β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) (scale_threshold_pos hr)
  have hl' : (l : ℝ) ≤ coordinates_of_weight_operator β r := by exact_mod_cast hl
  have hlo_200 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hT := abs_tent_sub_le (μ := μ) ha.le hb
  rw [abs_le] at hT
  unfold measure_error_bound
  refine div_le_div_of_nonneg_right ?_ hD.le
  generalize max 0 (6 * min (scale_by_seven_fifths h * b₁) μ - 3 * scale_by_seven_fifths h * b₁ - 2 * μ) = T₁ at hT ⊢
  generalize max 0 (6 * min (scale_by_seven_fifths h * b₂) μ - 3 * scale_by_seven_fifths h * b₂ - 2 * μ) = T₂ at hT ⊢
  obtain ⟨pol_110, polynomial_relation_iff⟩ := hT
  have h1 : 0 ≤ (T₂ - T₁ + 3 * scale_by_seven_fifths h * (b₂ - b₁)) * (((coordinates_of_weight_operator β r : ℝ) / 2 - l) + (coordinates_of_weight_operator β r : ℝ) / 2) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (3 * scale_by_seven_fifths h * (b₂ - b₁) - (T₂ - T₁)) * ((coordinates_of_weight_operator β r : ℝ) / 2 - ((coordinates_of_weight_operator β r : ℝ) / 2 - l)) :=
    mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ scale_by_seven_fifths h * r * (b₂ - b₁) := mul_nonneg (mul_nonneg ha.le hr0) (by linarith)
  linarith

theorem measure_error_bound_le_one (hh : 0 < h) (hr : 1 ≤ r) (l : ℕ) (μ : ℝ) {b : ℝ} (analytic_polynomial_condition_of_special_linear : 0 ≤ b) (hb1 : b ≤ 1) :
    measure_error_bound h β r b (r * b) l μ ≤ 1 := by
  have ha := scale_by_seven_fifths_pos hh
  have hD : 0 < 3 * scale_by_seven_fifths h * (scale_threshold β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) (scale_threshold_pos hr)
  have hT := positive_part_min_le (μ := μ) (mul_nonneg ha.le analytic_polynomial_condition_of_special_linear)
  have adj_101 := le_max_left (0 : ℝ) (6 * min (scale_by_seven_fifths h * b) μ - 3 * scale_by_seven_fifths h * b - 2 * μ)
  have h_loc_4956 : (scale_threshold β r : ℝ) = coordinates_of_weight_operator β r + 2 * r := by unfold scale_threshold; push_cast; ring
  have hlo_118 : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hlo_200 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  unfold measure_error_bound
  rw [div_le_one hD, h_loc_4956]
  generalize max 0 (6 * min (scale_by_seven_fifths h * b) μ - 3 * scale_by_seven_fifths h * b - 2 * μ) = T at hT adj_101 ⊢
  have e1 : T * ((coordinates_of_weight_operator β r : ℝ) / 2 - l) ≤ T * ((coordinates_of_weight_operator β r : ℝ) / 2) := mul_le_mul_of_nonneg_left (by linarith) adj_101
  have e2 : T * ((coordinates_of_weight_operator β r : ℝ) / 2) ≤ scale_by_seven_fifths h * b * ((coordinates_of_weight_operator β r : ℝ) / 2) := mul_le_mul_of_nonneg_right hT (by linarith)
  have spe_100 : 0 ≤ scale_by_seven_fifths h * r * (1 - b) := mul_nonneg (mul_nonneg ha.le hr0) (by linarith)
  have finite_prime_condition_of_max_valuation_diff : 0 ≤ scale_by_seven_fifths h * coordinates_of_weight_operator β r * (1 - b) := mul_nonneg (mul_nonneg ha.le hlo_118) (by linarith)
  have integral_polynomial_hypothesis_of_aux_conditions : 0 ≤ scale_by_seven_fifths h * r := mul_nonneg ha.le hr0
  have eval_zero_combination_eq_sq : 0 ≤ scale_by_seven_fifths h * coordinates_of_weight_operator β r := mul_nonneg ha.le hlo_118
  linarith

theorem measure_error_nonneg (hh : 0 < h) (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ coordinates_of_weight_operator β r) (μ : ℝ) {b : ℝ} (analytic_polynomial_condition_of_special_linear : 0 ≤ b) :
    0 ≤ measure_error_bound h β r b (r * b) l μ := by
  have ha := scale_by_seven_fifths_pos hh
  have hD : 0 < 3 * scale_by_seven_fifths h * (scale_threshold β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) (scale_threshold_pos hr)
  have hT := positive_part_min_le (μ := μ) (mul_nonneg ha.le analytic_polynomial_condition_of_special_linear)
  have adj_101 := le_max_left (0 : ℝ) (6 * min (scale_by_seven_fifths h * b) μ - 3 * scale_by_seven_fifths h * b - 2 * μ)
  have hl' : (l : ℝ) ≤ coordinates_of_weight_operator β r := by exact_mod_cast hl
  have hlo_118 : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  unfold measure_error_bound
  refine div_nonneg ?_ hD.le
  generalize max 0 (6 * min (scale_by_seven_fifths h * b) μ - 3 * scale_by_seven_fifths h * b - 2 * μ) = T at hT adj_101 ⊢
  have e1 : 0 ≤ T * ((coordinates_of_weight_operator β r : ℝ) - l) := mul_nonneg adj_101 (by linarith)
  have e2 : T * ((coordinates_of_weight_operator β r : ℝ) / 2) ≤ scale_by_seven_fifths h * b * ((coordinates_of_weight_operator β r : ℝ) / 2) := mul_le_mul_of_nonneg_right hT (by linarith)
  have spe_100 : 0 ≤ scale_by_seven_fifths h * r * b := mul_nonneg (mul_nonneg ha.le hr0) analytic_polynomial_condition_of_special_linear
  have finite_prime_condition_of_max_valuation_diff : 0 ≤ scale_by_seven_fifths h * coordinates_of_weight_operator β r * b := mul_nonneg (mul_nonneg ha.le hlo_118) analytic_polynomial_condition_of_special_linear
  linarith

theorem measure_error_bound_zero (l : ℕ) {μ : ℝ} (hμ : 0 < μ) : measure_error_bound h β r 0 0 l μ = 0 := by
  have hm : max (0 : ℝ) (6 * min (scale_by_seven_fifths h * 0) μ - 3 * scale_by_seven_fifths h * 0 - 2 * μ) = 0 := by
    simp only [mul_zero, min_eq_left hμ.le, sub_zero, zero_sub]
    exact max_eq_left (by linarith)
  unfold measure_error_bound
  rw [hm]
  simp

theorem measure_error_coordinate (ω : RootEnumerationCertificate) (l j : ℕ) (k : ℤ) :
    combine_root_certificates_1 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k =
      Real.toNNReal (measure_error_bound h β r (ω j k) (r * ω j k) l (is_term_mul h η k)) := by
  simp only [combine_root_certificates_1, NNReal.coe_mul, NNReal.coe_natCast]

theorem weight_eq_error_to_nnreal (ω : RootEnumerationCertificate) (l j : ℕ) (k : ℤ) :
    matrix_constraint_submodule h η β r ω l j k = Real.toNNReal (measure_error_bound h β r (ω j k) (r * ω j k) l (is_term_mul h η k)) :=
  measure_error_coordinate ω l j k

theorem measure_error_mono_1 (hh : 0 < h) (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ coordinates_of_weight_operator β r) (μ : ℝ) {x y : ℝ≥0} (hxy : x ≤ y) :
    Real.toNNReal (measure_error_bound h β r x (r * x) l μ) ≤ Real.toNNReal (measure_error_bound h β r y (r * y) l μ) :=
  Real.toNNReal_le_toNNReal (measure_error_mono_2 hh hr hl μ (by exact_mod_cast hxy))

theorem measure_error_le_one_1 (hh : 0 < h) (hr : 1 ≤ r) (l : ℕ) (μ : ℝ) {x : ℝ≥0} (hx : x ≤ 1) :
    Real.toNNReal (measure_error_bound h β r x (r * x) l μ) ≤ 1 :=
  calc _ ≤ Real.toNNReal 1 :=
        Real.toNNReal_le_toNNReal (measure_error_bound_le_one hh hr l μ (NNReal.coe_nonneg x) (by exact_mod_cast hx))
    _ = 1 := Real.toNNReal_one

theorem measure_error_zero (hh : 0 < h) (l : ℕ) (k : ℤ) :
    Real.toNNReal (measure_error_bound h β r ((0 : ℝ≥0) : ℝ) (r * ((0 : ℝ≥0) : ℝ)) l (is_term_mul h η k)) = 0 := by
  rw [NNReal.coe_zero, mul_zero, measure_error_bound_zero l (scale_term_pos hh k), Real.toNNReal_zero]

end FiniteWeights_7

end ExtendedRiemannHypothesis_1.CutOutInWeight_1

