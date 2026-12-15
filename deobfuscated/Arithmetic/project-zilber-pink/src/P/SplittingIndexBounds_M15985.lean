module
public import P.MulVolumeBallLeLintegralOfCircleAverag_M85265

@[expose] public section

noncomputable section
namespace com_125.analytic_differentiability_condition_24

open scoped BigOperators

variable {e al normalized_coordinate_ratio : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

theorem positive_part_sq (u : ℝ) : max u 0 ^ 2 = max u 0 * u := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu]; ring
  · rw [max_eq_left hu]; ring

theorem positive_part_sub_le (a b : ℝ) : max a 0 - max b 0 ≤ max (a - b) 0 := by
  have h1 : a ≤ max (a - b) 0 + max b 0 := by linarith [le_max_left (a - b) 0, le_max_left b 0]
  have h2 : (0 : ℝ) ≤ max (a - b) 0 + max b 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  linarith [max_le h1 h2]

theorem splitting_index_add_three_le (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) : i₀ + 3 ≤ n := by
  have he := h.ramification_index_pos
  have hp : (0 : ℝ) < 1 / (2 * e) := by positivity
  have : (i₀ : ℝ) + 3 ≤ n := by linarith [h.measure_eq_of_bound]
  exact_mod_cast this

theorem term_eq_zero_of_ge : T e al normalized_coordinate_ratio ω 0 = min (absolute_constant al normalized_coordinate_ratio) (ω 0 + 1 - exists_rational_intertwiner_of_weight_vanishing e) := rfl

theorem coordinate_ratio_succ (i : ℕ) : T e al normalized_coordinate_ratio ω (i + 1) =
    max 0 (min (min (T e al normalized_coordinate_ratio ω i) (ω (i + 1) + 1 - exists_rational_intertwiner_of_weight_vanishing e)) (T e al normalized_coordinate_ratio ω i + ω i + ω (i + 1) - 2 * e)) := rfl

theorem normalized_ratio_le_half : absolute_constant al normalized_coordinate_ratio ≤ 1 / 2 := min_le_left _ _

theorem parameter_sequence_nonneg (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) : 0 ≤ T e al normalized_coordinate_ratio ω i := by
  cases i with
  | zero =>
    rw [term_eq_zero_of_ge]
    refine le_min ?_ ?_
    · unfold absolute_constant; exact le_min (by norm_num) (by linarith [h.exists_uniform_power_bound_1, h.ratio_pos_1])
    · unfold exists_rational_intertwiner_of_weight_vanishing; linarith [h.weight_nonneg_4 0, h.linear_count_le_log_cube]
  | succ i => rw [coordinate_ratio_succ]; exact le_max_left _ _

theorem normalized_ratio_succ_le (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) : T e al normalized_coordinate_ratio ω (i + 1) ≤ T e al normalized_coordinate_ratio ω i := by
  rw [coordinate_ratio_succ]; exact max_le (parameter_sequence_nonneg h i) ((min_le_left _ _).trans (min_le_left _ _))

theorem index_term_le (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) : T e al normalized_coordinate_ratio ω i ≤ absolute_constant al normalized_coordinate_ratio := by
  induction i with
  | zero => rw [term_eq_zero_of_ge]; exact min_le_left _ _
  | succ i ih => exact (normalized_ratio_succ_le h i).trans ih

theorem coordinate_ratio_decay (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (k : ℕ) :
    T e al normalized_coordinate_ratio ω (i₀ + k) ≤ max 0 (1 / 2 - 2 * e * k) := by
  induction k with
  | zero =>
    simp only [add_zero, Nat.cast_zero, mul_zero, sub_zero]
    exact (index_term_le h _).trans (normalized_ratio_le_half.trans (le_max_right _ _))
  | succ k ih =>
    have coordinate_height_bound_one : ω (i₀ + k + 1) = 0 := h.period_product_eq_zero_of_commute _ (by omega)
    have h_loc_8439 : ω (i₀ + k) = 0 := h.period_product_eq_zero_of_commute _ (by omega)
    have h1 : T e al normalized_coordinate_ratio ω (i₀ + k + 1) ≤ max 0 (T e al normalized_coordinate_ratio ω (i₀ + k) - 2 * e) := by
      rw [coordinate_ratio_succ, coordinate_height_bound_one, h_loc_8439]
      exact max_le_max le_rfl ((min_le_right _ _).trans (by linarith))
    show T e al normalized_coordinate_ratio ω (i₀ + k + 1) ≤ _
    push_cast
    refine h1.trans (max_le (le_max_left _ _) ?_)
    rcases le_total (1 / 2 - 2 * e * k) 0 with hk | hk
    · rw [max_eq_left hk] at ih
      linarith [h.ramification_index_pos, le_max_left (0 : ℝ) (1 / 2 - 2 * e * (k + 1))]
    · rw [max_eq_right hk] at ih
      linarith [le_max_right (0 : ℝ) (1 / 2 - 2 * e * (k + 1))]

theorem tail_zero_of_index_ge (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) (hi : n - 1 ≤ i) : T e al normalized_coordinate_ratio ω i = 0 := by
  have he := h.ramification_index_pos
  have hn3 := splitting_index_add_three_le h
  obtain ⟨k, rfl⟩ : ∃ k, i = i₀ + k := ⟨i - i₀, by omega⟩
  have hk : (n : ℝ) ≤ i₀ + k + 1 := by exact_mod_cast (show n ≤ i₀ + k + 1 by omega)
  have hk' : 1 / (2 * e) + 2 ≤ (k : ℝ) := by linarith [h.measure_eq_of_bound]
  have h2 : 2 * e * (1 / (2 * e) + 2) ≤ 2 * e * k := mul_le_mul_of_nonneg_left hk' (by linarith)
  have h1 : 2 * e * (1 / (2 * e) + 2) = 1 + 4 * e := by
    rw [mul_add, mul_one_div_cancel (by linarith : (2 : ℝ) * e ≠ 0)]; ring
  have hT := coordinate_ratio_decay h k
  rw [max_eq_left (by linarith)] at hT
  exact le_antisymm hT (parameter_sequence_nonneg h _)

theorem integral_lift_nonneg (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) : 0 ≤ exists_integral_lift_of_integer e al normalized_coordinate_ratio ω i := by
  unfold exists_integral_lift_of_integer
  split_ifs
  · exact parameter_sequence_nonneg h i
  · exact le_min (parameter_sequence_nonneg h i) h.ratio_pos_1.le

theorem integer_lift_le_tail (i : ℕ) : exists_integral_lift_of_integer e al normalized_coordinate_ratio ω i ≤ T e al normalized_coordinate_ratio ω i := by
  unfold exists_integral_lift_of_integer
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem coordinate_ratio_successor_bound (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) :
    q e al normalized_coordinate_ratio ω n i = exists_integral_lift_of_integer e al normalized_coordinate_ratio ω i + T e al normalized_coordinate_ratio ω (i + 1) + q e al normalized_coordinate_ratio ω n (i + 1) := by
  unfold q
  by_cases hi : i + 1 < n
  · have hs : Finset.Ioo i n = insert (i + 1) (Finset.Ioo (i + 1) n) := by
      ext l; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp)]; ring
  · have h1 : Finset.Ioo i n = ∅ := by ext l; simp only [Finset.mem_Ioo]; simp; omega
    have h2 : Finset.Ioo (i + 1) n = ∅ := by ext l; simp only [Finset.mem_Ioo]; simp; omega
    have hT : T e al normalized_coordinate_ratio ω (i + 1) = 0 := tail_zero_of_index_ge h _ (by omega)
    have val_151 : exists_integral_lift_of_integer e al normalized_coordinate_ratio ω (i + 1) ≤ T e al normalized_coordinate_ratio ω (i + 1) := integer_lift_le_tail _
    have hk : exists_integral_lift_of_integer e al normalized_coordinate_ratio ω (i + 1) = 0 := le_antisymm (by linarith) (integral_lift_nonneg h _)
    rw [h1, h2, Finset.sum_empty, hT, hk]; ring

theorem coordinate_increment_le_max (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) :
    ω (i + 1) ≤ RealMeasure_1.weighted_sequence_term (recursive_weight_bound al normalized_coordinate_ratio) ω i ∧ ω i ≤ RealMeasure_1.weighted_sequence_term (recursive_weight_bound al normalized_coordinate_ratio) ω i ∧
      RealMeasure_1.weighted_sequence_term (recursive_weight_bound al normalized_coordinate_ratio) ω i - ω i ≤ max (recursive_weight_bound al normalized_coordinate_ratio) 0 := by
  unfold RealMeasure_1.weighted_sequence_term
  split_ifs with hi
  · subst hi
    have hei_103 := h.separator_swap (Nat.zero_le (0 + 1))
    have hm := le_max_right (recursive_weight_bound al normalized_coordinate_ratio) 0
    refine ⟨by linarith, by linarith, by linarith⟩
  · refine ⟨h.separator_swap (by omega), h.separator_swap (by omega), ?_⟩
    have hs := h.exists_square_configuration (i - 1)
    rw [Nat.sub_add_cancel (by omega)] at hs
    linarith

theorem coordinate_degree_succ (i : ℕ) : variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω (i + 1) = index_scale e ω i := by
  simp [variable_degree_and_coeff_sum_le, index_scale, RealMeasure_1.function_adjusted_bound, RealMeasure_1.adjusted_scale_bound, RealMeasure_1.weighted_sequence_term]

theorem weight_zero_of_negative_bound (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (hg : recursive_weight_bound al normalized_coordinate_ratio < 0) (i : ℕ) : ω i = 0 := by
  have exists_square_parameter_configuration : ∀ j, ω j ≤ ω (j + 1) := fun j => by
    have := h.exists_square_configuration j
    rw [max_eq_right hg.le] at this
    linarith
  have hk : ∀ k, ω i ≤ ω (i + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact ih.trans (exists_square_parameter_configuration (i + k))
  have h1 := hk i₀
  rw [h.period_product_eq_zero_of_commute (i + i₀) (by omega)] at h1
  linarith [h.weight_nonneg_4 i]

theorem antitone_and_eventually_zero (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) :
    Antitone (T e al normalized_coordinate_ratio ω) ∧ ∀ i, n - 1 ≤ i → T e al normalized_coordinate_ratio ω i = 0 :=
  ⟨antitone_nat_of_succ_le (normalized_ratio_succ_le h), fun i hi => tail_zero_of_index_ge h i hi⟩

theorem weierstrass_bound_of_root_heights (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) : local_component_lifting e al normalized_coordinate_ratio ω i ≤ 1 - al := by
  have hT := index_term_le h i
  have hs : absolute_constant al normalized_coordinate_ratio ≤ 1 - al + normalized_coordinate_ratio := min_le_right _ _
  have dependent_of_height_axioms := h.exists_uniform_power_bound_1
  unfold local_component_lifting exists_integral_lift_of_integer
  split_ifs with hc
  · linarith
  · rcases le_total (T e al normalized_coordinate_ratio ω i) normalized_coordinate_ratio with ht | ht
    · rw [min_eq_left ht]; linarith
    · rw [min_eq_right ht]; linarith

theorem succ_coordinate_bound_le_index_scale (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) :
    index_scale e ω i ≤ variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω i ∧ variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω (i + 1) ≤ index_scale e ω i := by
  refine ⟨?_, (coordinate_degree_succ i).le⟩
  have h1 := (coordinate_increment_le_max h i).1
  unfold variable_degree_and_coeff_sum_le index_scale RealMeasure_1.function_adjusted_bound RealMeasure_1.adjusted_scale_bound
  exact max_le_max (by linarith) le_rfl

theorem recursive_weight_max_mem_unit_interval (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) :
    variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω i - index_scale e ω i ≤ max (recursive_weight_bound al normalized_coordinate_ratio) 0 ∧ max (recursive_weight_bound al normalized_coordinate_ratio) 0 ≤ 1 := by
  refine ⟨?_, max_le (by unfold recursive_weight_bound; linarith [h.exists_uniform_power_bound_1, h.ratio_pos_1]) zero_le_one⟩
  obtain ⟨h1, h2, h3⟩ := coordinate_increment_le_max h i
  have hs := h.exists_square_configuration i
  have hm := le_max_right (recursive_weight_bound al normalized_coordinate_ratio) 0
  unfold variable_degree_and_coeff_sum_le index_scale RealMeasure_1.function_adjusted_bound RealMeasure_1.adjusted_scale_bound
  refine (positive_part_sub_le _ _).trans (max_le ?_ hm)
  linarith

theorem splitting_index_bounds (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (i : ℕ) :
    0 ≤ q e al normalized_coordinate_ratio ω n i ∧ q e al normalized_coordinate_ratio ω n i ≤ p e al normalized_coordinate_ratio ω n i ∧ p e al normalized_coordinate_ratio ω n i ≤ n ∧
      p e al normalized_coordinate_ratio ω n (i + 1) ≤ q e al normalized_coordinate_ratio ω n i := by
  have h_le_4696 : ∀ l, 0 ≤ exists_integral_lift_of_integer e al normalized_coordinate_ratio ω l := integral_lift_nonneg h
  have h_mem_1543 : ∀ l, exists_integral_lift_of_integer e al normalized_coordinate_ratio ω l ≤ T e al normalized_coordinate_ratio ω l := fun l => integer_lift_le_tail l
  have h_loc_6126 : ∀ l, 0 ≤ local_component_lifting e al normalized_coordinate_ratio ω l := fun l => by unfold local_component_lifting; linarith [h_mem_1543 l]
  have htT : ∀ l, local_component_lifting e al normalized_coordinate_ratio ω l ≤ T e al normalized_coordinate_ratio ω l := fun l => by unfold local_component_lifting; linarith [h_le_4696 l]
  have hq : ∀ l, 0 ≤ q e al normalized_coordinate_ratio ω n l := fun l =>
    add_nonneg (h_le_4696 l) (Finset.sum_nonneg fun m _ => add_nonneg (parameter_sequence_nonneg h m) (h_le_4696 m))
  have h_loc_2946 : ∀ l, T e al normalized_coordinate_ratio ω l ≤ 1 / 2 := fun l => (index_term_le h l).trans normalized_ratio_le_half
  refine ⟨hq i, ?_, ?_, ?_⟩
  · unfold p; linarith [h_loc_6126 i]
  · have hsum : ∑ l ∈ Finset.Ioo i n, (T e al normalized_coordinate_ratio ω l + exists_integral_lift_of_integer e al normalized_coordinate_ratio ω l) ≤ ((Finset.Ioo i n).card : ℝ) := by
      have := Finset.sum_le_card_nsmul (Finset.Ioo i n) (fun l => T e al normalized_coordinate_ratio ω l + exists_integral_lift_of_integer e al normalized_coordinate_ratio ω l) 1
        (fun l _ => by linarith [h_loc_2946 l, h_mem_1543 l])
      simpa using this
    have hn3 := splitting_index_add_three_le h
    have hcard : ((Finset.Ioo i n).card : ℝ) + 1 ≤ n := by
      have : (Finset.Ioo i n).card + 1 ≤ n := by rw [Nat.card_Ioo]; omega
      exact_mod_cast this
    have hp : p e al normalized_coordinate_ratio ω n i = T e al normalized_coordinate_ratio ω i + ∑ l ∈ Finset.Ioo i n, (T e al normalized_coordinate_ratio ω l + exists_integral_lift_of_integer e al normalized_coordinate_ratio ω l) := by
      unfold p q local_component_lifting; ring
    rw [hp]; linarith [h_loc_2946 i]
  · show q e al normalized_coordinate_ratio ω n (i + 1) + local_component_lifting e al normalized_coordinate_ratio ω (i + 1) ≤ q e al normalized_coordinate_ratio ω n i
    rw [coordinate_ratio_successor_bound h i]; linarith [htT (i + 1), h_le_4696 i]

theorem sum_index_difference_eq (h : CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) :
    ∑ i ∈ Finset.range n, ((2 * ω i + 1 - 2 * exists_rational_intertwiner_of_weight_vanishing e) * index_scale e ω i +
        (ω i + al - normalized_coordinate_ratio - exists_rational_intertwiner_of_weight_vanishing e) * (variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω i - index_scale e ω i)) =
      ∑ i ∈ Finset.range n, (variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω i ^ 2 + index_scale e ω i ^ 2) := by
  have h_loc_5629 : ∀ i, ((2 * ω i + 1 - 2 * exists_rational_intertwiner_of_weight_vanishing e) * index_scale e ω i +
      (ω i + al - normalized_coordinate_ratio - exists_rational_intertwiner_of_weight_vanishing e) * (variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω i - index_scale e ω i)) - (variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω i ^ 2 + index_scale e ω i ^ 2) =
      variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω (i + 1) * ((RealMeasure_1.weighted_sequence_term (recursive_weight_bound al normalized_coordinate_ratio) ω (i + 1) - ω (i + 1)) / 2 - recursive_weight_bound al normalized_coordinate_ratio / 2) -
      variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω i * ((RealMeasure_1.weighted_sequence_term (recursive_weight_bound al normalized_coordinate_ratio) ω i - ω i) / 2 - recursive_weight_bound al normalized_coordinate_ratio / 2) := by
    intro i
    have hp : RealMeasure_1.weighted_sequence_term (recursive_weight_bound al normalized_coordinate_ratio) ω (i + 1) = ω i := by simp [RealMeasure_1.weighted_sequence_term]
    have hx2 : variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω i ^ 2 = variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω i * ((RealMeasure_1.weighted_sequence_term (recursive_weight_bound al normalized_coordinate_ratio) ω i + ω i) / 2 - e) := positive_part_sq _
    have hy2 : index_scale e ω i ^ 2 = index_scale e ω i * ((ω i + ω (i + 1)) / 2 - e) := positive_part_sq _
    rw [hp, hx2, hy2, coordinate_degree_succ]
    unfold exists_rational_intertwiner_of_weight_vanishing recursive_weight_bound; ring
  have hF0 : variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω 0 * ((RealMeasure_1.weighted_sequence_term (recursive_weight_bound al normalized_coordinate_ratio) ω 0 - ω 0) / 2 - recursive_weight_bound al normalized_coordinate_ratio / 2) = 0 := by
    rcases le_or_gt 0 (recursive_weight_bound al normalized_coordinate_ratio) with hg | hg
    · have hp0 : RealMeasure_1.weighted_sequence_term (recursive_weight_bound al normalized_coordinate_ratio) ω 0 = ω 0 + recursive_weight_bound al normalized_coordinate_ratio := by simp [RealMeasure_1.weighted_sequence_term, max_eq_left hg]
      rw [hp0]; ring
    · have hb : variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω 0 = 0 := by
        have hz := weight_zero_of_negative_bound h hg
        unfold variable_degree_and_coeff_sum_le RealMeasure_1.function_adjusted_bound RealMeasure_1.weighted_sequence_term
        rw [hz 0, max_eq_right hg.le]
        simp only [↓reduceIte]
        exact max_eq_right (by linarith [h.ramification_index_pos])
      rw [hb, zero_mul]
  have hFn : variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω n * ((RealMeasure_1.weighted_sequence_term (recursive_weight_bound al normalized_coordinate_ratio) ω n - ω n) / 2 - recursive_weight_bound al normalized_coordinate_ratio / 2) = 0 := by
    have hn := splitting_index_add_three_le h
    have hb : variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω n = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [coordinate_degree_succ]
      unfold index_scale RealMeasure_1.adjusted_scale_bound
      rw [h.period_product_eq_zero_of_commute m (by omega), h.period_product_eq_zero_of_commute (m + 1) (by omega)]
      exact max_eq_right (by linarith [h.ramification_index_pos])
    rw [hb, zero_mul]
  have key : ∑ i ∈ Finset.range n, (((2 * ω i + 1 - 2 * exists_rational_intertwiner_of_weight_vanishing e) * index_scale e ω i +
      (ω i + al - normalized_coordinate_ratio - exists_rational_intertwiner_of_weight_vanishing e) * (variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω i - index_scale e ω i)) - (variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω i ^ 2 + index_scale e ω i ^ 2)) = 0 := by
    rw [Finset.sum_congr rfl (fun i _ => h_loc_5629 i),
      Finset.sum_range_sub (fun i => variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω i * ((RealMeasure_1.weighted_sequence_term (recursive_weight_bound al normalized_coordinate_ratio) ω i - ω i) / 2 - recursive_weight_bound al normalized_coordinate_ratio / 2)) n]
    rw [hFn, hF0, sub_zero]
  rw [Finset.sum_sub_distrib] at key
  linarith

end com_125.analytic_differentiability_condition_24
