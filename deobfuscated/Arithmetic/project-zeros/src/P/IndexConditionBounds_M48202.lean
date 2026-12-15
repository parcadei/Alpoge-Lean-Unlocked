module

public import P.CoordinatesOfWeightOperator_M75473

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate

open ExtendedRiemannHypothesis_1.CutOutInWeight_1

theorem div_beta_le_weight_dimension (β : ℝ) (r : ℕ) : 60 * (r : ℝ) / β ≤ coordinates_of_weight_operator β r := by
  unfold coordinates_of_weight_operator
  exact Nat.le_ceil _

theorem six_mul_rank_le_beta_mul_dimension {β : ℝ} (hβ : 0 < β) (r : ℕ) : 6 * (r : ℝ) ≤ β * coordinates_of_weight_operator β r := by
  have h1 := (div_le_iff₀ hβ).1 (div_beta_le_weight_dimension β r)
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

theorem scaled_weight_error_estimate {h β : ℝ} {r : ℕ} (hh : 0 < h) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) {b : ℝ}
    (hb1 : b ≤ 1) (l : ℕ) {μ : ℝ} (hμ : scale_by_seven_fifths h * (1 + β) ≤ μ ∨ μ ≤ scale_by_seven_fifths h * (1 - β / 2)) :
    3 * scale_by_seven_fifths h * ((r : ℝ) * b + coordinates_of_weight_operator β r * b / 2) +
        max 0 (6 * min (scale_by_seven_fifths h * b) μ - 3 * scale_by_seven_fifths h * b - 2 * μ) * ((coordinates_of_weight_operator β r : ℝ) / 2 - l) ≤
      (2 - β / 2) * coordinates_of_weight_operator β r * scale_by_seven_fifths h := by
  have ha : 0 < scale_by_seven_fifths h := by unfold scale_by_seven_fifths; positivity
  have h_loc_5812 := six_mul_rank_le_beta_mul_dimension hβ r
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_ne_zero_529 : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
  have hlo_200 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set a := scale_by_seven_fifths h
  set r' := (coordinates_of_weight_operator β r : ℝ)
  set T := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ)
  have adj_101 : 0 ≤ T := le_max_left _ _
  have h_iff_20 : T * (r' / 2 - l) ≤ T * (r' / 2) := by nlinarith
  have h_loc_15793 : 3 * a * ((r : ℝ) * b + r' * b / 2) ≤ 3 * a * (r + r' / 2) := by
    have : (r : ℝ) * b + r' * b / 2 ≤ r + r' / 2 := by nlinarith
    nlinarith
  rcases hμ with hμ | hμ
  · have hT : T ≤ a * (1 - 2 * β) := by
      apply max_le
      · nlinarith
      · have := min_le_left (a * b) μ
        nlinarith
    have : T * (r' / 2) ≤ a * (1 - 2 * β) * (r' / 2) := by nlinarith
    nlinarith
  · by_cases hc : 4 * μ - 3 * a * b ≤ 0
    · have hT : T ≤ 0 := by
        apply max_le le_rfl
        have := min_le_right (a * b) μ
        nlinarith
      have hT' : T = 0 := le_antisymm hT adj_101
      rw [hT', zero_mul, add_zero]
      have shifted_commutator_sandwich_eq_zero : 3 * (r : ℝ) + 3 * r' / 2 ≤ (2 - β / 2) * r' := by
        nlinarith [mul_le_mul_of_nonneg_right hβ' h_ne_zero_529]
      have mul_106 := mul_le_mul_of_nonneg_left shifted_commutator_sandwich_eq_zero ha.le
      nlinarith
    · replace hc := not_le.mp hc
      have hT : T ≤ 4 * μ - 3 * a * b := by
        apply max_le hc.le
        have := min_le_right (a * b) μ
        nlinarith
      have h2 : T * (r' / 2) ≤ (4 * μ - 3 * a * b) * (r' / 2) := by nlinarith
      have h3 : 3 * a * ((r : ℝ) * b + r' * b / 2) + (4 * μ - 3 * a * b) * (r' / 2) =
          3 * a * b * r + 2 * μ * r' := by ring
      have h4 : 3 * a * b * r ≤ 3 * a * r := by
        have := mul_le_mul_of_nonneg_left hb1 (by positivity : (0 : ℝ) ≤ 3 * a * r)
        linarith
      have h5 : 2 * μ * r' ≤ 2 * (a * (1 - β / 2)) * r' := by nlinarith
      nlinarith

theorem measure_error_le_iterated_bound {h β : ℝ} {r : ℕ} (hh : 0 < h) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) (hr : 1 ≤ r) {b : ℝ}
    (hb1 : b ≤ 1) (l : ℕ) {μ : ℝ} (hμ : scale_by_seven_fifths h * (1 + β) ≤ μ ∨ μ ≤ scale_by_seven_fifths h * (1 - β / 2)) :
    measure_error_bound h β r b (r * b) l μ ≤ iterated_measure_bound β r := by
  have ha : 0 < scale_by_seven_fifths h := by unfold scale_by_seven_fifths; positivity
  have hρ : (scale_threshold β r : ℝ) = coordinates_of_weight_operator β r + 2 * r := by unfold scale_threshold; push_cast; ring
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h_lt_112 : 0 < (scale_threshold β r : ℝ) := by
    rw [hρ]; have : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
    linarith
  have hN := scaled_weight_error_estimate (r := r) hh hβ hβ' hb1 l hμ
  unfold measure_error_bound iterated_measure_bound
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (3 * scale_by_seven_fifths h * ((r : ℝ) * b + coordinates_of_weight_operator β r * b / 2) +
        max 0 (6 * min (scale_by_seven_fifths h * b) μ - 3 * scale_by_seven_fifths h * b - 2 * μ) * ((coordinates_of_weight_operator β r : ℝ) / 2 - l)) * (3 * scale_threshold β r) ≤
      (2 - β / 2) * coordinates_of_weight_operator β r * scale_by_seven_fifths h * (3 * scale_threshold β r) := by nlinarith
  linarith

theorem index_condition_bounds {h η β : ℝ} (hh : 0 < h) (hη : 0 < η) (hβ' : β ≤ 1 / 20) {k : ℤ} (hI : interval_index_condition h η β k) :
    matrix_family_prime_weight_condition.scale_index_condition η β k ∧ 0 ≤ k ∧ k < integer_threshold η := by
  obtain ⟨h1, h2⟩ := hI
  unfold scale_by_seven_fifths at h1 h2
  unfold is_term_mul at h2
  have e1 : 7 / 5 * (1 - β) ≤ Real.exp (k * η) := by
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hh
    nlinarith
  have e2 : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β) := by
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hh
    nlinarith
  have spe_100 : Real.exp (k * η) < Real.exp ((k + 1) * η) := Real.exp_lt_exp.2 (by nlinarith)
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · by_contra hk
    have hk' : (k : ℝ) < 0 := by exact_mod_cast not_le.1 hk
    have : Real.exp (k * η) < 1 := by
      have := Real.exp_lt_exp.2 (show (k : ℝ) * η < 0 by nlinarith)
      rwa [Real.exp_zero] at this
    linarith
  · have h3 : (k + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).2 (by linarith)
    have h4 : (k : ℝ) + 1 < Real.log 2 / η := (lt_div_iff₀ hη).2 h3
    have h5 : (k : ℝ) < (integer_threshold η : ℤ) := by
      unfold integer_threshold
      linarith [Int.le_ceil (Real.log 2 / η)]
    exact_mod_cast h5

theorem scale_term_dichotomy {h η β : ℝ} (hh : 0 < h) (hη : 0 < η) (h_le_2958 : η ≤ β / 100) (hβ' : β ≤ 1 / 20)
    {k : ℤ} (hI : ¬ interval_index_condition h η β k) :
    scale_by_seven_fifths h * (1 + β) ≤ is_term_mul h η k ∨ is_term_mul h η k ≤ scale_by_seven_fifths h * (1 - β / 2) := by
  unfold interval_index_condition at hI
  rcases not_and_or.1 hI with h1 | h1
  · right
    have ha : 0 < scale_by_seven_fifths h := by unfold scale_by_seven_fifths; positivity
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp η ≤ 1 + β / 50 := by
      have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; linarith)
      rw [abs_of_pos hη] at this
      linarith [le_abs_self (Real.exp η - 1)]
    have hsplit : is_term_mul h η k = h * Real.exp (k * η) * Real.exp η := by
      unfold is_term_mul
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    rw [hsplit]
    have h2 : h * Real.exp (k * η) ≤ scale_by_seven_fifths h * (1 - β) := (not_le.1 h1).le
    have h3 : h * Real.exp (k * η) * Real.exp η ≤ scale_by_seven_fifths h * (1 - β) * (1 + β / 50) :=
      mul_le_mul h2 parabolic_lie_automorphism_exp_of_nilpotent_ad (Real.exp_pos η).le (by nlinarith)
    have h4 : (1 - β) * (1 + β / 50) ≤ 1 - β / 2 := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 ha.le
    nlinarith
  · left
    exact (not_le.1 h1).le

theorem iterated_measure_bound_nonneg (β : ℝ) (hβ' : β ≤ 1 / 20) (r : ℕ) : 0 ≤ iterated_measure_bound β r := by
  unfold iterated_measure_bound
  apply div_nonneg
  · have : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
    nlinarith
  · positivity

theorem to_nnreal_sub {A θ : ℝ} (hθ : 0 ≤ θ) : A.toNNReal - θ.toNNReal = (A - θ).toNNReal := by
  rw [NNReal.sub_def, Real.coe_toNNReal _ hθ, Real.coe_toNNReal']
  rcases le_total A 0 with hA | hA
  · rw [max_eq_right hA, Real.toNNReal_of_nonpos (by linarith : (0 : ℝ) - θ ≤ 0),
      Real.toNNReal_of_nonpos (by linarith : A - θ ≤ 0)]
  · rw [max_eq_left hA]

theorem root_certificate_comparison {h η β : ℝ} {r : ℕ} {Φ : Type} (hh : 0 < h) (hη : 0 < η) (h_le_2958 : η ≤ β / 100)
    (hβ : 0 < β) (hβ' : β ≤ 1 / 20) (hr : 1 ≤ r) {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate}
    (hle : ∀ α j k, h_loc_23096 α j k ≤ 1) (heq : ∀ α j k, matrix_family_prime_weight_condition.scale_index_condition η β k → h_loc_23096 α j k = matrix_family_prime_weight_condition.exists_integral_adjoint_separator r α.2 j k)
    (x : AdmissibleScale Φ β r) (j : ℕ) (k : ℤ) :
    root_certificate_at_admissible_scale (β := β) h η h_loc_23096 x j k - (iterated_measure_bound β r).toNNReal = root_certificate_of_scale_2 (Φ := Φ) (β := β) (r := r) h η x j k := by
  simp only [root_certificate_at_admissible_scale, matrix_constraint_submodule, combine_root_certificates_1, root_certificate_of_scale_2, projections_preserve_neg_eigenspace]
  split_ifs with hI
  · rw [heq _ _ _ (index_condition_bounds hh hη hβ' hI).1, to_nnreal_sub (iterated_measure_bound_nonneg β hβ' r)]
    simp [matrix_family_prime_weight_condition.exists_integral_adjoint_separator]
    rw [max_comm _ (0 : ℝ)]
  · apply tsub_eq_zero_of_le
    apply Real.toNNReal_le_toNNReal
    have hb : ((h_loc_23096 x.1 j k : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hle _ _ _
    have := measure_error_le_iterated_bound (r := r) hh hβ hβ' hr hb x.2 (scale_term_dichotomy hh hη h_le_2958 hβ' hI)
    simpa using this

theorem admissible_scale_measure {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 20)
    (x : AdmissibleScale Φ β r) (j : ℕ) (k : ℤ) :
    root_enumeration_of_admissible_scale (β := β) h η k₀ x j k - (iterated_measure_bound β r).toNNReal = root_certificate_of_scale_2 (Φ := Φ) (β := β) (r := r) h η x j k := by
  simp only [root_enumeration_of_admissible_scale, subset_polynomial, combine_root_certificates_1, root_certificate_of_scale_2, projections_preserve_neg_eigenspace]
  split_ifs with hI hW hj
  · obtain ⟨-, matrix_comparison_of_local_data, val_151⟩ := index_condition_bounds hh hη hβ' hI
    have hom : matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ x.1.2 j k = matrix_family_prime_weight_condition.exists_integral_adjoint_separator r x.1.2 j k := by
      have h_loc_5511 : k < ⌈Real.log 2 / η⌉ := val_151
      unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1
      simp [matrix_comparison_of_local_data, h_loc_5511]
    rw [hom, to_nnreal_sub (iterated_measure_bound_nonneg β hβ' r)]
    simp [matrix_family_prime_weight_condition.exists_integral_adjoint_separator]
    rw [max_comm _ (0 : ℝ)]
  · apply tsub_eq_zero_of_le
    apply Real.toNNReal_le_toNNReal
    unfold iterated_measure_bound
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
    nlinarith [mul_nonneg hβ.le this]
  · exact zero_tsub _
  · exact zero_tsub _

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate
