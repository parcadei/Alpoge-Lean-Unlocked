module
public import P.ScaleRootAffineRelationSystem_M49854

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem threshold_affine_relation (hN : FiniteScaleParameters h η β r k₀) {ω : RootEnumerationCertificate} (hω : ω.AffineRelationSystem r k₀ (integer_threshold η)) {l : ℕ} (hl : l ≤ coordinates_of_weight_operator β r) :
    (matrix_constraint_submodule h η β r ω l).AffineRelationSystem r k₀ (integer_threshold η) := by
  have hh := hN.h_pos
  have hr := hN.one_le_rank
  have hz : ∀ j k, ω j k = 0 → matrix_constraint_submodule h η β r ω l j k = 0 := fun j k h0 => by
    rw [FiniteWeights_7.weight_eq_error_to_nnreal, h0]
    exact FiniteWeights_7.measure_error_zero hh l k
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => hz j k (hω.2.2.1 j k hj),
    fun j k eva_108 => hω.2.2.2 j k fun h0 => eva_108 (hz j k h0)⟩
  · simp only [FiniteWeights_7.weight_eq_error_to_nnreal]
    exact FiniteWeights_7.measure_error_mono_1 hh hr hl _ (hω.1 k hj)
  · rw [FiniteWeights_7.weight_eq_error_to_nnreal]
    exact FiniteWeights_7.measure_error_le_one_1 hh hr l _ (hω.2.1 j k)

theorem window_affine_relations (hN : FiniteScaleParameters h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ coordinates_of_weight_operator β r) :
    (subset_polynomial h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) l).AffineRelationSystem r k₀ (integer_threshold η) := by
  have hh := hN.h_pos
  have hr := hN.one_le_rank
  have hω := FiniteWeights_7.scale_root_affine_relation_system hN i
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · simp only [subset_polynomial]
    by_cases h1 : interval_index_condition h η β k
    · simp only [ite_eq_left h1, FiniteWeights_7.measure_error_coordinate]
      exact FiniteWeights_7.measure_error_mono_1 hh hr hl _ (hω.1 k hj)
    · by_cases h2 : determinant_equation_bound η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        by_cases h3 : j₂ < r
        · simp only [ite_eq_left h3, ite_eq_left (lt_of_le_of_lt hj h3), le_refl]
        · simp only [ite_eq_right h3, zero_le]
      · simp only [ite_eq_right h1, ite_eq_right h2, le_refl]
  · simp only [subset_polynomial]
    by_cases h1 : interval_index_condition h η β k
    · simp only [ite_eq_left h1, FiniteWeights_7.measure_error_coordinate]
      exact FiniteWeights_7.measure_error_le_one_1 hh hr l _ (hω.2.1 j k)
    · by_cases h2 : determinant_equation_bound η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        split_ifs
        · exact FiniteWeights_7.exp_weight_ratio_le_one hN
        · exact zero_le_one
      · simp only [ite_eq_right h1, ite_eq_right h2, zero_le_one]
  · simp only [subset_polynomial]
    by_cases h1 : interval_index_condition h η β k
    · simp only [ite_eq_left h1, FiniteWeights_7.measure_error_coordinate, hω.2.2.1 j k hj]
      exact FiniteWeights_7.measure_error_zero hh l k
    · have hj' : ¬j < r := by omega
      simp only [ite_eq_right h1, ite_eq_right hj', ite_self]
  · simp only [subset_polynomial] at eva_108
    by_cases h1 : interval_index_condition h η β k
    · simp only [ite_eq_left h1, FiniteWeights_7.measure_error_coordinate] at eva_108
      refine hω.2.2.2 j k fun h0 => eva_108 ?_
      rw [h0]
      exact FiniteWeights_7.measure_error_zero hh l k
    · by_cases h2 : determinant_equation_bound η k₀ k
      · exact h2
      · simp only [ite_eq_right h1, ite_eq_right h2] at eva_108
        exact absurd rfl eva_108

theorem root_certificate_affine_relations (hN : FiniteScaleParameters h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ coordinates_of_weight_operator β r) :
    (reindex_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) l).AffineRelationSystem r k₀ (integer_threshold η) := by
  have hω := FiniteWeights_7.scale_root_affine_relation_system hN i
  have hρ : (0 : ℝ≥0) < scale_threshold β r := by
    have := hN.one_le_rank
    have h0 : 0 < scale_threshold β r := by unfold scale_threshold; omega
    exact_mod_cast h0
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · have hw := hω.1 k hj
    simp only [reindex_root_certificate, transform_root_certificate, coordinate_field_const]
    by_cases h1 : interval_index_condition h η β k
    · simp only [ite_eq_left h1]
      gcongr
    · by_cases h2 : determinant_equation_bound η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        by_cases h3 : j₂ < r
        · simp only [ite_eq_left h3, ite_eq_left (lt_of_le_of_lt hj h3), mul_one]
          gcongr
        · simp only [ite_eq_right h3, mul_zero, add_zero, zero_div, zero_le]
      · simp only [ite_eq_right h1, ite_eq_right h2, mul_zero, add_zero, zero_div, le_refl]
  · simp only [reindex_root_certificate, transform_root_certificate, coordinate_field_const]
    rw [div_le_one hρ]
    by_cases h1 : interval_index_condition h η β k
    · simp only [ite_eq_left h1]
      have hw := hω.2.1 j k
      calc _ ≤ ((coordinates_of_weight_operator β r - l : ℕ) : ℝ≥0) + r :=
            add_le_add (mul_le_of_le_one_right zero_le hw) (mul_le_of_le_one_right zero_le hw)
        _ ≤ scale_threshold β r := by exact_mod_cast (by unfold scale_threshold; omega : coordinates_of_weight_operator β r - l + r ≤ scale_threshold β r)
    · by_cases h2 : determinant_equation_bound η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        by_cases h3 : j < r
        · simp only [ite_eq_left h3, mul_one]
          exact_mod_cast (by unfold scale_threshold; omega : coordinates_of_weight_operator β r - l + (2 * r - j) ≤ scale_threshold β r)
        · simp only [ite_eq_right h3, mul_zero, add_zero, zero_le]
      · simp only [ite_eq_right h1, ite_eq_right h2, mul_zero, add_zero, zero_le]
  · simp only [reindex_root_certificate, transform_root_certificate, coordinate_field_const]
    by_cases h1 : interval_index_condition h η β k
    · simp only [ite_eq_left h1, hω.2.2.1 j k hj, mul_zero, add_zero, zero_div]
    · have hj' : ¬j < r := by omega
      simp only [ite_eq_right h1, ite_eq_right hj', ite_self, mul_zero, add_zero, zero_div]
  · by_contra hc
    apply eva_108
    have hz : matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k = 0 := by
      by_contra h0
      exact hc (hω.2.2.2 j k h0)
    have hW : ¬determinant_equation_bound η k₀ k := hc
    simp only [reindex_root_certificate, transform_root_certificate, coordinate_field_const, hz, ite_eq_right hW, mul_zero, add_zero, zero_div, ite_self]

theorem affine_relations_of_negative_eigenspace (hN : FiniteScaleParameters h η β r k₀) {l : ℕ} (hl : l ≤ coordinates_of_weight_operator β r) : (projections_preserve_neg_eigenspace h η β r l).AffineRelationSystem r k₀ (integer_threshold η) := by
  have hh := hN.h_pos
  have hr := hN.one_le_rank
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hθ := FiniteWeights_7.iterated_measure_bound_nonneg_1 hN
  refine ⟨fun k ν₁ ν₂ hν => ?_, fun ν k => ?_, fun ν k hν => ?_, fun ν k eva_108 => ?_⟩
  · simp only [projections_preserve_neg_eigenspace]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (ν₁ : ℝ) ≤ ν₂ := by exact_mod_cast hν
      have hb : max 0 (1 - (ν₂ : ℝ) / r) ≤ max 0 (1 - (ν₁ : ℝ) / r) := max_le_max le_rfl (by gcongr)
      linarith [FiniteWeights_7.measure_error_mono_2 hh hr hl (is_term_mul h η k) hb]
    · exact le_rfl
  · simp only [projections_preserve_neg_eigenspace]
    split_ifs
    · have hb1 : max 0 (1 - (ν : ℝ) / r) ≤ 1 :=
        max_le zero_le_one (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) ν) hr0.le])
      calc _ ≤ Real.toNNReal 1 := Real.toNNReal_le_toNNReal
            (by linarith [FiniteWeights_7.measure_error_bound_le_one (β := β) hh hr l (is_term_mul h η k) (le_max_left 0 _) hb1])
        _ = 1 := Real.toNNReal_one
    · exact zero_le_one
  · simp only [projections_preserve_neg_eigenspace]
    split_ifs
    · have hb : max 0 (1 - (ν : ℝ) / r) = 0 :=
        max_eq_left (by rw [sub_nonpos, one_le_div hr0]; exact_mod_cast hν)
      rw [hb, mul_zero, FiniteWeights_7.measure_error_bound_zero l (FiniteWeights_7.scale_term_pos hh k), Real.toNNReal_eq_zero]
      linarith
    · rfl
  · simp only [projections_preserve_neg_eigenspace] at eva_108
    split_ifs at eva_108 with hk
    · obtain ⟨⟨h0, h1⟩, -⟩ := FiniteWeights_7.exponential_index_window_bounds hN hk
      exact ⟨le_trans hN.initial_index_nonpos h0, h1⟩
    · exact absurd rfl eva_108

theorem coordinate_weight_sum_estimate (hN : FiniteScaleParameters h η β r k₀) (ω : RootEnumerationCertificate) (j : ℕ) (k : ℤ) :
    ∑ l : Fin (coordinates_of_weight_operator β r + 1), (matrix_constraint_submodule h η β r ω l j k : ℝ) = ∑ l : Fin (coordinates_of_weight_operator β r + 1), (operator_coordinate_weight β r l : ℝ) * ω j k := by
  have hh := hN.h_pos
  have hr := hN.one_le_rank
  have h_loc_20849 : ∀ l : Fin (coordinates_of_weight_operator β r + 1), (l : ℕ) ≤ coordinates_of_weight_operator β r := fun l => by have := l.2; omega
  have e1 : ∀ l : Fin (coordinates_of_weight_operator β r + 1),
      (matrix_constraint_submodule h η β r ω l j k : ℝ) = measure_error_bound h β r (ω j k) (r * ω j k) l (is_term_mul h η k) := fun l => by
    rw [FiniteWeights_7.weight_eq_error_to_nnreal, Real.coe_toNNReal _ (FiniteWeights_7.measure_error_nonneg hh hr (h_loc_20849 l) _ (NNReal.coe_nonneg _))]
  have e2 : ∀ l : Fin (coordinates_of_weight_operator β r + 1),
      ((operator_coordinate_weight β r l : ℝ≥0) : ℝ) * ω j k = ((coordinates_of_weight_operator β r : ℝ) - (l : ℕ) + r) / scale_threshold β r * ω j k := fun l => by
    have hc : ((coordinates_of_weight_operator β r - (l : ℕ) + r : ℕ) : ℝ) = (coordinates_of_weight_operator β r : ℝ) - (l : ℕ) + r := by
      rw [Nat.cast_add, Nat.cast_sub (h_loc_20849 l)]
    rw [operator_coordinate_weight, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, hc]
  rw [Finset.sum_congr rfl fun l _ => e1 l, Finset.sum_congr rfl fun l _ => e2 l]
  exact FiniteWeights_7.shifted_coordinate_scale_bound hh hr _ _

theorem certificate_difference_to_nnreal (hN : FiniteScaleParameters h η β r k₀) {ω : RootEnumerationCertificate} (hω : ∀ j k, ω j k ≤ 1) {i : ℕ}
    (heq : ∀ j k, matrix_family_prime_weight_condition.scale_index_condition η β k → ω j k = matrix_family_prime_weight_condition.exists_integral_adjoint_separator r i j k) {l : ℕ} (hl : l ≤ coordinates_of_weight_operator β r) (j : ℕ) (k : ℤ) :
    Real.toNNReal ((matrix_constraint_submodule h η β r ω l j k : ℝ) - iterated_measure_bound β r) = projections_preserve_neg_eigenspace h η β r l (i + j) k ∧
      Real.toNNReal ((subset_polynomial h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) l j k : ℝ) - iterated_measure_bound β r) = projections_preserve_neg_eigenspace h η β r l (i + j) k := by
  have hh := hN.h_pos
  have hr := hN.one_le_rank
  have hθ := FiniteWeights_7.iterated_measure_bound_nonneg_1 hN
  by_cases hk : interval_index_condition h η β k
  · obtain ⟨⟨h0, h1⟩, h_mem_156⟩ := FiniteWeights_7.exponential_index_window_bounds hN hk
    have hom : ((matrix_family_prime_weight_condition.exists_integral_adjoint_separator r i j k : ℝ≥0) : ℝ) = max 0 (1 - ((i + j : ℕ) : ℝ) / r) := by
      simp only [matrix_family_prime_weight_condition.exists_integral_adjoint_separator, Real.coe_toNNReal']
      push_cast
      exact max_comm _ _
    have h_loc_2480 : matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k = matrix_family_prime_weight_condition.exists_integral_adjoint_separator r i j k := by
      simp only [matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1]
      exact ite_eq_left (show 0 ≤ k ∧ k < ⌈Real.log 2 / η⌉ from ⟨h0, h1⟩)
    constructor
    · rw [FiniteWeights_7.weight_eq_error_to_nnreal, Real.coe_toNNReal _ (FiniteWeights_7.measure_error_nonneg hh hr hl _ (NNReal.coe_nonneg _)),
        heq j k h_mem_156, hom]
      simp only [projections_preserve_neg_eigenspace, ite_eq_left hk]
    · simp only [subset_polynomial, ite_eq_left hk, FiniteWeights_7.measure_error_coordinate]
      rw [Real.coe_toNNReal _ (FiniteWeights_7.measure_error_nonneg hh hr hl _ (NNReal.coe_nonneg _)), h_loc_2480, hom]
      simp only [projections_preserve_neg_eigenspace, ite_eq_left hk]
  · have hPc : projections_preserve_neg_eigenspace h η β r l (i + j) k = 0 := by simp only [projections_preserve_neg_eigenspace, ite_eq_right hk]
    rw [hPc]
    constructor
    · rw [Real.toNNReal_eq_zero, sub_nonpos, FiniteWeights_7.weight_eq_error_to_nnreal,
        Real.coe_toNNReal _ (FiniteWeights_7.measure_error_nonneg          hh hr hl _ (NNReal.coe_nonneg _))]
      exact FiniteWeights_7.scale_term_error_le_iterated_bound hN hk (NNReal.coe_nonneg  _) (by exact_mod_cast hω j k)
    · rw [Real.toNNReal_eq_zero, sub_nonpos]
      simp only [subset_polynomial, ite_eq_right hk]
      split_ifs
      · rw [Real.coe_toNNReal']
        exact max_le (FiniteWeights_7.weight_ratio_le_iterated_bound                 hN) hθ
      · simpa using hθ
      · simpa using hθ

theorem finite_scale_gap_lower_bound (hN : FiniteScaleParameters h η β r k₀) {l ν : ℕ} {k : ℤ} (hν : (ν : ℝ) ≤ β * r / 20)
    (hl : (l : ℝ) ≤ β * coordinates_of_weight_operator β r / 20) (hk : scale_by_seven_fifths h * (1 - β / 20) ≤ h * Real.exp (k * η))
    (hk' : is_term_mul h η k ≤ scale_by_seven_fifths h * (1 + β / 20)) : β / 70 ≤ (projections_preserve_neg_eigenspace h η β r l ν k : ℝ) := by
  have hh := hN.h_pos; have hr := hN.one_le_rank; have hβ := hN.beta_condition; have hβ' := hN.beta_le_one_twentieth
  have hη := hN.inv_sq_pos
  have ha := FiniteWeights_7.scale_by_seven_fifths_pos hh
  have hρ := FiniteWeights_7.scale_threshold_pos (β := β) hr
  have hD : 0 < 3 * scale_by_seven_fifths h * (scale_threshold β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) hρ
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hlo_118 : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
  have hlo_200 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have h_integrable_69 : interval_index_condition h η β k :=
    ⟨le_trans (mul_le_mul_of_nonneg_left (by linarith) ha.le) hk,
      le_trans hk' (mul_le_mul_of_nonneg_left (by linarith) ha.le)⟩
  have h_le_291 : scale_by_seven_fifths h * (1 - β / 20) ≤ is_term_mul h η k :=
    le_trans hk (by unfold is_term_mul; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hh.le)
  have h_loc_23605 : (ν : ℝ) / r ≤ β / 20 := by rw [div_le_iff₀ hr0]; linarith
  have hb1 : max 0 (1 - (ν : ℝ) / r) ≤ 1 :=
    max_le zero_le_one (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) ν) hr0.le])
  have h_le_5777 : 1 - β / 20 ≤ max 0 (1 - (ν : ℝ) / r) := le_max_of_le_right (by linarith)
  have h_loc_24265 : iterated_measure_bound β r * (3 * scale_by_seven_fifths h * scale_threshold β r) = (2 - β / 2) * coordinates_of_weight_operator β r * scale_by_seven_fifths h := by
    unfold iterated_measure_bound
    rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt (by linarith))]
    ring
  simp only [projections_preserve_neg_eigenspace, ite_eq_left h_integrable_69, Real.coe_toNNReal']
  refine le_trans ?_ (le_max_left _ _)
  rw [le_sub_iff_add_le]
  unfold measure_error_bound
  rw [le_div_iff₀ hD]
  generalize max 0 (1 - (ν : ℝ) / r) = b at hb1 h_le_5777 ⊢
  have h_lt_1109 : scale_by_seven_fifths h * (1 - β / 20) ≤ scale_by_seven_fifths h * b := mul_le_mul_of_nonneg_left h_le_5777 ha.le
  have h_loc_9889 : scale_by_seven_fifths h * b ≤ scale_by_seven_fifths h := mul_le_of_le_one_right ha.le hb1
  have h_loc_16313 := mul_pos ha hβ
  have h_le_3126 : scale_by_seven_fifths h * (1 - β / 4) ≤
      max 0 (6 * min (scale_by_seven_fifths h * b) (is_term_mul h η k) - 3 * scale_by_seven_fifths h * b - 2 * is_term_mul h η k) := by
    refine le_trans ?_ (le_max_right _ _)
    rcases le_total (scale_by_seven_fifths h * b) (is_term_mul h η k) with hm | hm
    · rw [min_eq_left hm]; linarith
    · rw [min_eq_right hm]; linarith
  generalize max 0 (6 * min (scale_by_seven_fifths h * b) (is_term_mul h η k) - 3 * scale_by_seven_fifths h * b - 2 * is_term_mul h η k) = T at h_le_3126 ⊢
  have hs : 0 ≤ (coordinates_of_weight_operator β r : ℝ) / 2 - l := by nlinarith [mul_le_mul_of_nonneg_right hβ' hlo_118]
  have e1 : scale_by_seven_fifths h * (1 - β / 4) * ((coordinates_of_weight_operator β r : ℝ) / 2 - l) ≤ T * ((coordinates_of_weight_operator β r : ℝ) / 2 - l) :=
    mul_le_mul_of_nonneg_right h_le_3126 hs
  have e2 : 0 ≤ scale_by_seven_fifths h * coordinates_of_weight_operator β r * (b - (1 - β / 20)) := mul_nonneg (mul_nonneg ha.le hlo_118) (by linarith)
  have spe_100 : 0 ≤ scale_by_seven_fifths h * r * (b - (1 - β / 20)) := mul_nonneg (mul_nonneg ha.le hr0.le) (by linarith)
  have finite_prime_condition_of_max_valuation_diff : scale_by_seven_fifths h * l ≤ scale_by_seven_fifths h * (β * coordinates_of_weight_operator β r / 20) := mul_le_mul_of_nonneg_left hl ha.le
  have integral_polynomial_hypothesis_of_aux_conditions : 0 ≤ scale_by_seven_fifths h * β * l := mul_nonneg (mul_nonneg ha.le hβ.le) hlo_200
  have eval_zero_combination_eq_sq : scale_by_seven_fifths h * r * β ≤ scale_by_seven_fifths h * r * (1 / 20) := mul_le_mul_of_nonneg_left hβ' (mul_nonneg ha.le hr0.le)
  have h_loc_14860 : 0 ≤ scale_by_seven_fifths h * β * coordinates_of_weight_operator β r := mul_nonneg (mul_nonneg ha.le hβ.le) hlo_118
  have differential_control_of_integrality : 0 ≤ scale_by_seven_fifths h * r := mul_nonneg ha.le hr0.le
  have h_loc_4956 : (scale_threshold β r : ℝ) = coordinates_of_weight_operator β r + 2 * r := by unfold scale_threshold; push_cast; ring
  rw [h_loc_4956] at h_loc_24265 ⊢
  linarith

theorem scale_root_certificate_bound (hN : FiniteScaleParameters h η β r k₀) (i : ℕ) (l : Fin (coordinates_of_weight_operator β r + 1)) (j : ℕ) (k : ℤ) :
    operator_coordinate_weight β r l * matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k ≤ reindex_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) l j k := by
  have hω := FiniteWeights_7.scale_root_affine_relation_system hN i
  rw [operator_coordinate_weight, div_mul_eq_mul_div]
  simp only [reindex_root_certificate, transform_root_certificate, coordinate_field_const]
  refine div_le_div_of_nonneg_right ?_ zero_le
  by_cases h1 : interval_index_condition h η β k
  · simp only [ite_eq_left h1, Nat.cast_add, add_mul, le_refl]
  · by_cases h2 : determinant_equation_bound η k₀ k
    · simp only [ite_eq_right h1, ite_eq_left h2]
      by_cases hj : j < r
      · simp only [ite_eq_left hj, mul_one]
        calc ((coordinates_of_weight_operator β r - (l : ℕ) + r : ℕ) : ℝ≥0) * matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k ≤ ((coordinates_of_weight_operator β r - (l : ℕ) + r : ℕ) : ℝ≥0) :=
              mul_le_of_le_one_right zero_le (hω.2.1 j k)
          _ ≤ _ := by
              rw [← Nat.cast_add]
              exact_mod_cast (by omega : coordinates_of_weight_operator β r - (l : ℕ) + r ≤ coordinates_of_weight_operator β r - (l : ℕ) + (2 * r - j))
      · simp only [ite_eq_right hj, hω.2.2.1 j k (by omega), mul_zero, add_zero, le_refl]
    · have hz : matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k = 0 := by
        by_contra h0
        exact h2 (hω.2.2.2 j k h0)
      simp only [ite_eq_right h1, ite_eq_right h2, hz, mul_zero, add_zero, le_refl]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1

