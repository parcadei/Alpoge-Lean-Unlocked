module
public import P.CoordinatesOfWeightOperator_M75473
public import P.NonnegativeBoundProfile_M19487

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeScaleEstimates

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1 ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem exp_grid_brackets (hh : 0 < h) (hη : 0 < η) {μ : ℝ} (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  have h_loc_12434 : 0 < μ / h := div_pos hμ hh
  set x := Real.log (μ / h) / η with hx
  constructor
  · have h1 : (((⌈x⌉ - 1 : ℤ) : ℝ)) < x := by
      push_cast; linarith [Int.ceil_lt_add_one x]
    have h2 : (((⌈x⌉ - 1 : ℤ) : ℝ)) * η < Real.log (μ / h) := by
      rw [hx] at h1; exact (lt_div_iff₀ hη).mp h1
    have h3 : Real.exp ((((⌈x⌉ - 1 : ℤ) : ℝ)) * η) < μ / h :=
      calc Real.exp ((((⌈x⌉ - 1 : ℤ) : ℝ)) * η) < Real.exp (Real.log (μ / h)) :=
          Real.exp_lt_exp.mpr h2
        _ = μ / h := Real.exp_log h_loc_12434
    rw [lt_div_iff₀ hh, mul_comm] at h3
    exact h3
  · have h1 : x ≤ (((⌈x⌉ - 1 : ℤ) : ℝ)) + 1 := by push_cast; linarith [Int.le_ceil x]
    have h2 : Real.log (μ / h) ≤ ((((⌈x⌉ - 1 : ℤ) : ℝ)) + 1) * η := by
      rw [hx] at h1; exact (div_le_iff₀ hη).mp h1
    have h3 : μ / h ≤ Real.exp (((((⌈x⌉ - 1 : ℤ) : ℝ)) + 1) * η) :=
      calc μ / h = Real.exp (Real.log (μ / h)) := (Real.exp_log h_loc_12434).symm
        _ ≤ _ := Real.exp_le_exp.mpr h2
    rw [div_le_iff₀ hh, mul_comm] at h3
    exact h3

theorem not_interval_index_of_not_mem (hN : FiniteScaleParameters h η β r k₀) {k : ℤ} {μ : ℝ}
    (hk : h * Real.exp (k * η) < μ)
    (hμ : μ ∉ real_parameter_region (scale_by_seven_fifths h)) : ¬ interval_index_condition h η β k := by
  rintro ⟨h1, -⟩
  simp only [real_parameter_region, Set.mem_ofPred_eq, not_le] at hμ
  have hh := hN.h_pos
  have hβ := hN.beta_le_one_twentieth
  unfold scale_by_seven_fifths at h1 hμ
  norm_num at hμ
  nlinarith

theorem measure_error_mono_2 (hN : FiniteScaleParameters h η β r k₀) {l : ℕ} (hl : l ≤ coordinates_of_weight_operator β r) {μ b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) :
    measure_error_bound h β r b₁ (r * b₁) l μ ≤ measure_error_bound h β r b₂ (r * b₂) l μ := by
  have ha : 0 < scale_by_seven_fifths h := by unfold scale_by_seven_fifths; linarith [hN.h_pos]
  have hρ : (0 : ℝ) < scale_threshold β r := by
    have := hN.one_le_rank; unfold scale_threshold; positivity
  unfold measure_error_bound
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hab : scale_by_seven_fifths h * b₁ ≤ scale_by_seven_fifths h * b₂ := mul_le_mul_of_nonneg_left hb ha.le
  have hm1 : min (scale_by_seven_fifths h * b₁) μ ≤ min (scale_by_seven_fifths h * b₂) μ := min_le_min_right _ hab
  have par_101 : min (scale_by_seven_fifths h * b₂) μ ≤ min (scale_by_seven_fifths h * b₁) μ + (scale_by_seven_fifths h * b₂ - scale_by_seven_fifths h * b₁) := by
    rcases le_total (scale_by_seven_fifths h * b₁) μ with h' | h'
    · rw [min_eq_left h']; linarith [min_le_left (scale_by_seven_fifths h * b₂) μ]
    · rw [min_eq_right h']; linarith [min_le_right (scale_by_seven_fifths h * b₂) μ]
  have hg : |max 0 (6 * min (scale_by_seven_fifths h * b₂) μ - 3 * scale_by_seven_fifths h * b₂ - 2 * μ) -
      max 0 (6 * min (scale_by_seven_fifths h * b₁) μ - 3 * scale_by_seven_fifths h * b₁ - 2 * μ)| ≤
        3 * (scale_by_seven_fifths h * b₂ - scale_by_seven_fifths h * b₁) := by
    rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
    refine (abs_max_sub_max_le_abs _ _ (0 : ℝ)).trans ?_
    rw [abs_le]; constructor <;> linarith
  have hl' : (l : ℝ) ≤ coordinates_of_weight_operator β r := by exact_mod_cast hl
  have hs : |(coordinates_of_weight_operator β r : ℝ) / 2 - l| ≤ coordinates_of_weight_operator β r / 2 := by
    rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hp : -(3 * (scale_by_seven_fifths h * b₂ - scale_by_seven_fifths h * b₁) * ((coordinates_of_weight_operator β r : ℝ) / 2)) ≤
      (max 0 (6 * min (scale_by_seven_fifths h * b₂) μ - 3 * scale_by_seven_fifths h * b₂ - 2 * μ) -
        max 0 (6 * min (scale_by_seven_fifths h * b₁) μ - 3 * scale_by_seven_fifths h * b₁ - 2 * μ)) *
        ((coordinates_of_weight_operator β r : ℝ) / 2 - l) := by
    refine le_trans ?_ (neg_abs_le _)
    rw [abs_mul, neg_le_neg_iff]
    exact mul_le_mul hg hs (abs_nonneg _) (by linarith)
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hδ : 0 ≤ 3 * scale_by_seven_fifths h * r * (b₂ - b₁) :=
    mul_nonneg (mul_nonneg (by linarith) hr) (by linarith)
  nlinarith

theorem measure_error_bound_le_one (hN : FiniteScaleParameters h η β r k₀) {l : ℕ} (hl : l ≤ coordinates_of_weight_operator β r) {μ b : ℝ} (hμ : 0 ≤ μ)
    (analytic_polynomial_condition_of_special_linear : 0 ≤ b) (hb1 : b ≤ 1) : measure_error_bound h β r b (r * b) l μ ≤ 1 := by
  have ha : 0 < scale_by_seven_fifths h := by unfold scale_by_seven_fifths; linarith [hN.h_pos]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_rank
  have hρ : ((scale_threshold β r : ℕ) : ℝ) = coordinates_of_weight_operator β r + 2 * r := by unfold scale_threshold; push_cast; ring
  have hw : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
  have h_lt_505 : (0 : ℝ) < scale_threshold β r := by rw [hρ]; positivity
  unfold measure_error_bound
  rw [div_le_one (by positivity)]
  have hg0 : 0 ≤ max 0 (6 * min (scale_by_seven_fifths h * b) μ - 3 * scale_by_seven_fifths h * b - 2 * μ) := le_max_left _ _
  have hg : max 0 (6 * min (scale_by_seven_fifths h * b) μ - 3 * scale_by_seven_fifths h * b - 2 * μ) ≤ 3 * scale_by_seven_fifths h * b := by
    apply max_le (by positivity)
    linarith [min_le_left (scale_by_seven_fifths h * b) μ]
  have hl' : (l : ℝ) ≤ coordinates_of_weight_operator β r := by exact_mod_cast hl
  have hs : (coordinates_of_weight_operator β r : ℝ) / 2 - l ≤ coordinates_of_weight_operator β r / 2 := by
    linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hp : max 0 (6 * min (scale_by_seven_fifths h * b) μ - 3 * scale_by_seven_fifths h * b - 2 * μ) * ((coordinates_of_weight_operator β r : ℝ) / 2 - l) ≤
      3 * scale_by_seven_fifths h * b * ((coordinates_of_weight_operator β r : ℝ) / 2) := by
    calc _ ≤ max 0 (6 * min (scale_by_seven_fifths h * b) μ - 3 * scale_by_seven_fifths h * b - 2 * μ) * ((coordinates_of_weight_operator β r : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hs hg0
      _ ≤ _ := mul_le_mul_of_nonneg_right hg (by positivity)
  rw [hρ]
  have h1 : scale_by_seven_fifths h * b * ((r : ℝ) + coordinates_of_weight_operator β r) ≤ scale_by_seven_fifths h * ((r : ℝ) + coordinates_of_weight_operator β r) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  nlinarith

theorem scale_root_certificate_le_one (i j : ℕ) (k : ℤ) : matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k ≤ 1 := by
  unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 matrix_family_prime_weight_condition.exists_integral_adjoint_separator
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  all_goals simp

theorem scale_root_le_prev (i j : ℕ) (k : ℤ) :
    matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i (j + 1) k ≤ matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k := by
  unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 matrix_family_prime_weight_condition.exists_integral_adjoint_separator
  split_ifs
  · apply Real.toNNReal_le_toNNReal
    have : ((i : ℝ) + j) / r ≤ ((i : ℝ) + (j + 1 : ℕ)) / r :=
      div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg _)
    linarith
  all_goals first | exact le_rfl | exact zero_le | (exfalso; omega)

theorem scale_root_certificate_eq_zero_of_le {i j : ℕ} (hr : 1 ≤ r) (hj : r ≤ j) (k : ℤ) :
    matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k = 0 := by
  unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 matrix_family_prime_weight_condition.exists_integral_adjoint_separator
  split_ifs
  · rw [Real.toNNReal_eq_zero]
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have : (1 : ℝ) ≤ ((i : ℝ) + j) / r := by
      rw [le_div_iff₀ hr0]
      have : (r : ℝ) ≤ j := by exact_mod_cast hj
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    linarith
  all_goals first | rfl | (exfalso; omega)

theorem subset_polynomial_antitone (hN : FiniteScaleParameters h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ coordinates_of_weight_operator β r) (j : ℕ)
    (k : ℤ) : subset_polynomial h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) l (j + 1) k ≤
      subset_polynomial h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) l j k := by
  unfold subset_polynomial
  split_ifs
  · unfold combine_root_certificates_1
    apply Real.toNNReal_le_toNNReal
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    exact measure_error_mono_2 hN hl (NNReal.coe_le_coe.mpr (scale_root_le_prev i j k))
  all_goals first | exact le_rfl | exact zero_le | (exfalso; omega)

theorem subset_polynomial_upper_bound (hN : FiniteScaleParameters h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ coordinates_of_weight_operator β r) (j : ℕ)
    (k : ℤ) :
    subset_polynomial h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) l j k ≤
      1 + Real.toNNReal ((2 - 4 / 5 * β) * coordinates_of_weight_operator β r / (3 * scale_threshold β r)) := by
  unfold subset_polynomial
  split_ifs
  · unfold combine_root_certificates_1
    refine le_trans ?_ le_self_add
    rw [Real.toNNReal_le_one]
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    exact measure_error_bound_le_one hN hl (by unfold is_term_mul; exact (mul_pos hN.h_pos (Real.exp_pos _)).le)
      (NNReal.coe_nonneg _) (by exact_mod_cast scale_root_certificate_le_one i j k)
  · exact le_add_self
  all_goals exact zero_le

theorem subset_polynomial_eq_zero (hN : FiniteScaleParameters h η β r k₀) (i l : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    subset_polynomial h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) l j k = 0 := by
  unfold subset_polynomial
  split_ifs
  · unfold combine_root_certificates_1
    simp only [scale_root_certificate_eq_zero_of_le hN.one_le_rank hj, mul_zero, NNReal.coe_zero, Real.toNNReal_eq_zero]
    have hμ : 0 < is_term_mul h η k := mul_pos hN.h_pos (Real.exp_pos _)
    unfold measure_error_bound
    simp only [mul_zero, min_eq_left hμ.le]
    rw [max_eq_left (by linarith : 0 - 0 - 2 * is_term_mul h η k ≤ 0)]
    simp
  all_goals first | rfl | (exfalso; omega)

theorem measurable_concatenated_intervals (P : RootEnumerationCertificate) (j : ℕ) : Measurable (P.concatenate_intervals h η j) := by
  unfold RootEnumerationCertificate.concatenate_intervals
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
  exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
    ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η).ceil

theorem concatenated_point_upper_bound {P : RootEnumerationCertificate} {B : ℝ≥0} (hP : ∀ j k, P j k ≤ B) (j : ℕ) (μ : ℝ) :
    P.concatenate_intervals h η j μ ≤ B := by
  unfold RootEnumerationCertificate.concatenate_intervals
  split_ifs
  · exact hP _ _
  · exact zero_le

theorem concatenated_intervals_antitone {P : RootEnumerationCertificate} (hP : ∀ j k, P (j + 1) k ≤ P j k) (j : ℕ) (μ : ℝ) :
    P.concatenate_intervals h η (j + 1) μ ≤ P.concatenate_intervals h η j μ := by
  unfold RootEnumerationCertificate.concatenate_intervals
  split_ifs
  · exact hP _ _
  · exact le_rfl

theorem concatenate_eq_zero {P : RootEnumerationCertificate} {j : ℕ} (hP : ∀ k, P j k = 0) : P.concatenate_intervals h η j = 0 := by
  funext μ
  unfold RootEnumerationCertificate.concatenate_intervals
  split_ifs
  · exact hP _
  · rfl

theorem scale_sign_order_condition (hN : FiniteScaleParameters h η β r k₀) {n : ℕ} (hrn : r ≤ n) (i : ℕ) :
    PrimeMeasureTheory.sign_order_condition_1 (r := coordinates_of_weight_operator β r) n fun l j μ => (Real.toNNReal (3 * scale_by_seven_fifths h * scale_threshold β r) * (subset_polynomial h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) l).concatenate_intervals h η j μ +
        (if j < r then (scale_window h η k₀).indicator (fun _ => Real.toNNReal (30 * scale_by_seven_fifths h * scale_threshold β r * η)) μ else 0)) := by
  intro l
  have hl : (l : ℕ) ≤ coordinates_of_weight_operator β r := Nat.lt_succ_iff.mp l.is_lt
  have h_mem_156 : MeasurableSet (scale_window h η k₀) :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  refine ⟨fun j => ?_, ⟨Real.toNNReal (3 * scale_by_seven_fifths h * scale_threshold β r) *
      (1 + Real.toNNReal ((2 - 4 / 5 * β) * coordinates_of_weight_operator β r / (3 * scale_threshold β r))) +
      Real.toNNReal (30 * scale_by_seven_fifths h * scale_threshold β r * η), fun j μ => ?_⟩, fun j μ => ?_, fun m hm => ?_⟩
  · refine (measurable_const.mul (measurable_concatenated_intervals _ j)).add ?_
    by_cases hj : j < r
    · simp only [hj, ↓reduceIte]
      exact measurable_const.indicator h_mem_156
    · simp only [hj, ↓reduceIte]
      exact measurable_const
  · refine add_le_add (mul_le_mul_of_nonneg_left
      (concatenated_point_upper_bound (fun j k => subset_polynomial_upper_bound hN i hl j k) j μ) zero_le) ?_
    split_ifs
    · exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le)
    · exact zero_le
  · refine add_le_add (mul_le_mul_of_nonneg_left
      (concatenated_intervals_antitone (fun j k => subset_polynomial_antitone hN i hl j k) j μ) zero_le) ?_
    split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; omega)
  · funext μ
    have hm' : r ≤ m := hrn.trans hm
    simp [concatenate_eq_zero (fun k => subset_polynomial_eq_zero hN i l hm' k), Nat.not_lt.mpr hm']

theorem concatenated_intervals_zero_off_support (hN : FiniteScaleParameters h η β r k₀) (i : ℕ) (l : Fin (coordinates_of_weight_operator β r + 1)) (j : ℕ) {μ : ℝ}
    (hμ : μ ∉ real_parameter_region (scale_by_seven_fifths h)) : (Real.toNNReal (3 * scale_by_seven_fifths h * scale_threshold β r) * (subset_polynomial h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) l).concatenate_intervals h η j μ +
        (if j < r then (scale_window h η k₀).indicator (fun _ => Real.toNNReal (30 * scale_by_seven_fifths h * scale_threshold β r * η)) μ else 0)) = (Real.toNNReal (3 * scale_by_seven_fifths h * scale_threshold β r) * (subset_polynomial h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) (0 : Fin (coordinates_of_weight_operator β r + 1))).concatenate_intervals h η j μ +
        (if j < r then (scale_window h η k₀).indicator (fun _ => Real.toNNReal (30 * scale_by_seven_fifths h * scale_threshold β r * η)) μ else 0)) := by
  have hst : (subset_polynomial h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) l).concatenate_intervals h η j μ =
      (subset_polynomial h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) ((0 : Fin (coordinates_of_weight_operator β r + 1)) : ℕ)).concatenate_intervals h η j μ := by
    unfold RootEnumerationCertificate.concatenate_intervals
    split_ifs with h0
    · have hni := not_interval_index_of_not_mem hN (exp_grid_brackets hN.h_pos hN.inv_sq_pos h0).1 hμ
      unfold subset_polynomial
      simp only [hni, ↓reduceIte]
    · rfl
  rw [hst]

theorem scale_coordinate_error_bound (hN : FiniteScaleParameters h η β r k₀) (i j : ℕ) {μ : ℝ} (hμ : μ ∉ real_parameter_region (scale_by_seven_fifths h)) (hj : j < r)
    (hc : (coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i)).concatenate_intervals h η 0 μ ≠ 0) :
    3 * scale_by_seven_fifths h * ((2 * r : ℝ) + coordinates_of_weight_operator β r / 2) + μ * coordinates_of_weight_operator β r / 2 ≤
      (((Real.toNNReal (3 * scale_by_seven_fifths h * scale_threshold β r) * (subset_polynomial h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) (0 : Fin (coordinates_of_weight_operator β r + 1))).concatenate_intervals h η j μ +
        (if j < r then (scale_window h η k₀).indicator (fun _ => Real.toNNReal (30 * scale_by_seven_fifths h * scale_threshold β r * η)) μ else 0)) : ℝ≥0) : ℝ) := by
  have hh := hN.h_pos
  have hβ := hN.beta_le_one_twentieth
  have h_ne_zero_1056 := hN.beta_condition
  have hμ0 : 0 < μ := by
    by_contra h0
    apply hc
    unfold RootEnumerationCertificate.concatenate_intervals
    simp only [h0, ↓reduceIte]
  obtain ⟨hlo, hhi⟩ := exp_grid_brackets hh hN.inv_sq_pos hμ0
  have hni := not_interval_index_of_not_mem hN hlo hμ
  have hw : determinant_equation_bound η k₀ (⌈Real.log (μ / h) / η⌉ - 1) := by
    by_contra hw
    apply hc
    unfold RootEnumerationCertificate.concatenate_intervals
    simp only [hμ0, ↓reduceIte]
    unfold coordinate_field_const
    simp only [hni, hw, ↓reduceIte]
  have hmem : μ ∈ scale_window h η k₀ := by
    obtain ⟨val_151, valuation_condition_of_analytic_hypotheses⟩ := hw
    refine ⟨lt_of_le_of_lt ?_ hlo, hhi.trans ?_⟩
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by exact_mod_cast val_151) hN.inv_sq_pos.le)) hh.le
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right ?_ hN.inv_sq_pos.le)) hh.le
      have := Int.add_one_le_iff.mpr valuation_condition_of_analytic_hypotheses
      exact_mod_cast this
  have hst :
      (subset_polynomial h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) ((0 : Fin (coordinates_of_weight_operator β r + 1)) : ℕ)).concatenate_intervals h η j μ =
      Real.toNNReal ((2 - 4 / 5 * β) * coordinates_of_weight_operator β r / (3 * scale_threshold β r)) := by
    unfold RootEnumerationCertificate.concatenate_intervals
    simp only [hμ0, ↓reduceIte]
    unfold subset_polynomial
    simp only [hni, hw, hj, ↓reduceIte]
  rw [hst, Set.indicator_of_mem hmem]
  simp only [hj, ↓reduceIte]
  have ha : 0 < scale_by_seven_fifths h := by unfold scale_by_seven_fifths; linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_rank
  have hw0 : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
  have h_lt_505 : (0 : ℝ) < scale_threshold β r := by unfold scale_threshold; push_cast; positivity
  rw [NNReal.coe_add, NNReal.coe_mul,
    Real.coe_toNNReal _ (mul_pos (mul_pos (by norm_num) ha) h_lt_505).le,
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg (by linarith) hw0) (by positivity)),
    Real.coe_toNNReal _ (mul_pos (mul_pos (mul_pos (by norm_num) ha) h_lt_505) hN.inv_sq_pos).le]
  have e1 : 3 * scale_by_seven_fifths h * (scale_threshold β r : ℝ) * ((2 - 4 / 5 * β) * coordinates_of_weight_operator β r / (3 * scale_threshold β r)) =
      scale_by_seven_fifths h * (2 - 4 / 5 * β) * coordinates_of_weight_operator β r := by
    field_simp
  rw [e1]
  have hr' : (1200 : ℝ) * r ≤ coordinates_of_weight_operator β r := by
    have h1 : 60 * (r : ℝ) / β ≤ coordinates_of_weight_operator β r := Nat.le_ceil _
    have h2 : 1200 * (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ h_ne_zero_1056]
      nlinarith
    linarith
  have hμ' : μ < 19 / 25 * scale_by_seven_fifths h := by
    simp only [real_parameter_region, Set.mem_ofPred_eq, not_le] at hμ
    norm_num at hμ
    linarith
  have H1 : μ * coordinates_of_weight_operator β r ≤ 19 / 25 * scale_by_seven_fifths h * coordinates_of_weight_operator β r := mul_le_mul_of_nonneg_right hμ'.le hw0
  have H2 : scale_by_seven_fifths h * coordinates_of_weight_operator β r * β ≤ scale_by_seven_fifths h * coordinates_of_weight_operator β r * (1 / 20) :=
    mul_le_mul_of_nonneg_left hβ (mul_nonneg ha.le hw0)
  have binary_cubic_covariant : scale_by_seven_fifths h * (1200 * r) ≤ scale_by_seven_fifths h * coordinates_of_weight_operator β r := mul_le_mul_of_nonneg_left hr' ha.le
  have valuation_absolute_value_bound_2 : 0 ≤ 30 * scale_by_seven_fifths h * scale_threshold β r * η :=
    (mul_pos (mul_pos (mul_pos (by norm_num) ha) h_lt_505) hN.inv_sq_pos).le
  have polynomial_descent_property : 0 ≤ scale_by_seven_fifths h * r := mul_nonneg ha.le (by linarith)
  nlinarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeScaleEstimates
