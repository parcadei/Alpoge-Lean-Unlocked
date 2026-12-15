module

public import P.IndexConditionBounds_M48202

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate

open ExtendedRiemannHypothesis_1.CutOutInWeight_1

theorem measure_error_mono {h β : ℝ} {r : ℕ} (hh : 0 < h) {b b' : ℝ} (h_ne_zero_1195 : b ≤ b') {l : ℕ}
    (hl : l ≤ coordinates_of_weight_operator β r) (μ : ℝ) :
    measure_error_bound h β r b (r * b) l μ ≤ measure_error_bound h β r b' (r * b') l μ := by
  have ha : 0 < scale_by_seven_fifths h := by unfold scale_by_seven_fifths; positivity
  have hden : 0 ≤ 3 * scale_by_seven_fifths h * (scale_threshold β r : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) ha.le) (Nat.cast_nonneg _)
  unfold measure_error_bound
  apply div_le_div_of_nonneg_right _ hden
  have hl' : (l : ℝ) ≤ coordinates_of_weight_operator β r := by exact_mod_cast hl
  have hlo_200 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set a := scale_by_seven_fifths h
  set r' := (coordinates_of_weight_operator β r : ℝ)
  have hd : 0 ≤ a * (b' - b) := mul_nonneg ha.le (by linarith)
  have hm1 : min (a * b) μ ≤ min (a * b') μ := min_le_min_right μ (by nlinarith)
  have par_101 : min (a * b') μ ≤ min (a * b) μ + a * (b' - b) := by
    rcases le_total (a * b) μ with h1 | h1
    · rw [min_eq_left h1]
      have := min_le_left (a * b') μ
      linarith
    · rw [min_eq_right h1]
      have := min_le_right (a * b') μ
      linarith
  set T := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hT
  set T' := max 0 (6 * min (a * b') μ - 3 * a * b' - 2 * μ) with hT'
  have adj_101 : 0 ≤ T := le_max_left _ _
  have hlo_132 : 0 ≤ T' := le_max_left _ _
  have hg : 6 * min (a * b) μ - 3 * a * b - 2 * μ ≤ T := le_max_right _ _
  have hg' : 6 * min (a * b') μ - 3 * a * b' - 2 * μ ≤ T' := le_max_right _ _
  have hD1 : T' ≤ T + 3 * (a * (b' - b)) := by
    apply max_le (by linarith)
    nlinarith
  have analytic_norm_bound_eq : T ≤ T' + 3 * (a * (b' - b)) := by
    apply max_le (by linarith)
    nlinarith
  have key : -(3 * (a * (b' - b))) * r' ≤ 2 * ((T' - T) * (r' / 2 - l)) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 3 * (a * (b' - b)) + (T' - T)) (by linarith : 0 ≤ r' - l),
      mul_nonneg (by linarith : 0 ≤ 3 * (a * (b' - b)) - (T' - T)) hlo_200]
  have coefficient_linear_map_3 : 3 * a * ((r : ℝ) * b' + r' * b' / 2) - 3 * a * ((r : ℝ) * b + r' * b / 2) =
      3 * r * (a * (b' - b)) + 3 * (a * (b' - b)) * (r' / 2) := by ring
  nlinarith [mul_nonneg hr0 hd]

theorem measure_error_le_one {h β : ℝ} {r : ℕ} (hh : 0 < h) (hr : 1 ≤ r) {b : ℝ} (hb1 : b ≤ 1)
    {l : ℕ} (hl : l ≤ coordinates_of_weight_operator β r) (μ : ℝ) : measure_error_bound h β r b (r * b) l μ ≤ 1 := by
  have ha : 0 < scale_by_seven_fifths h := by unfold scale_by_seven_fifths; positivity
  have hρ : (scale_threshold β r : ℝ) = coordinates_of_weight_operator β r + 2 * r := by unfold scale_threshold; push_cast; ring
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h_ne_zero_529 : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
  have hden : 0 < 3 * scale_by_seven_fifths h * (scale_threshold β r : ℝ) := by
    rw [hρ]
    exact mul_pos (mul_pos (by norm_num) ha) (by linarith)
  unfold measure_error_bound
  rw [div_le_one hden, hρ]
  have hl' : (l : ℝ) ≤ coordinates_of_weight_operator β r := by exact_mod_cast hl
  have hlo_200 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set a := scale_by_seven_fifths h
  set r' := (coordinates_of_weight_operator β r : ℝ)
  set T := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hT
  have adj_101 : 0 ≤ T := le_max_left _ _
  have hab : a * b ≤ a := by nlinarith
  have h_le_4924 : T ≤ a := by
    apply max_le ha.le
    have := min_le_left (a * b) μ
    have := min_le_right (a * b) μ
    linarith
  have h1 : T * (r' / 2 - l) ≤ a * (r' / 2) := by nlinarith
  have h2 : 3 * a * ((r : ℝ) * b + r' * b / 2) ≤ 3 * a * (r + r' / 2) := by nlinarith
  nlinarith

theorem measure_error_bound_zero {h β : ℝ} {r : ℕ} (l : ℕ) {μ : ℝ} (hμ : 0 < μ) : measure_error_bound h β r 0 0 l μ = 0 := by
  unfold measure_error_bound
  have hm : max 0 (6 * min (scale_by_seven_fifths h * 0) μ - 3 * scale_by_seven_fifths h * 0 - 2 * μ) = 0 := by
    rw [mul_zero, min_eq_left hμ.le]
    exact max_eq_left (by linarith)
  rw [hm]
  simp

theorem measure_error_coordinate {h η β : ℝ} {r : ℕ} (ω : RootEnumerationCertificate) (l j : ℕ) (k : ℤ) :
    combine_root_certificates_1 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k =
      (measure_error_bound h β r (ω j k) (r * ω j k) l (is_term_mul h η k)).toNNReal := by
  simp [combine_root_certificates_1]

theorem weighted_scale_eq_zero_of_weight_zero {h η β : ℝ} {r : ℕ} (hh : 0 < h) {ω : RootEnumerationCertificate} {l j : ℕ} {k : ℤ} (h0 : ω j k = 0) :
    combine_root_certificates_1 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k = 0 := by
  rw [measure_error_coordinate, h0]
  have hμ : 0 < is_term_mul h η k := by unfold is_term_mul; positivity
  simp only [NNReal.coe_zero, mul_zero]
  rw [measure_error_bound_zero l hμ]
  simp

theorem scaled_weight_le_one {h η β : ℝ} {r : ℕ} (hh : 0 < h) (hr : 1 ≤ r) {ω : RootEnumerationCertificate} {l j : ℕ} {k : ℤ}
    (hl : l ≤ coordinates_of_weight_operator β r) (h1 : ω j k ≤ 1) :
    combine_root_certificates_1 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k ≤ 1 := by
  rw [measure_error_coordinate, Real.toNNReal_le_one]
  exact measure_error_le_one hh hr (by exact_mod_cast h1) hl _

theorem scaled_weight_antitone_step {h η β : ℝ} {r : ℕ} (hh : 0 < h) {ω : RootEnumerationCertificate} {l j : ℕ} {k : ℤ}
    (hl : l ≤ coordinates_of_weight_operator β r) (hs : ω (j + 1) k ≤ ω j k) :
    combine_root_certificates_1 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l (j + 1) k ≤
      combine_root_certificates_1 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k := by
  rw [measure_error_coordinate, measure_error_coordinate]
  exact Real.toNNReal_le_toNNReal
    (measure_error_mono hh (by exact_mod_cast hs) hl _)

theorem scale_root_certificate_le_one (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) : matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k ≤ 1 := by
  unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 matrix_family_prime_weight_condition.exists_integral_adjoint_separator
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  all_goals simp

theorem scale_root_le_prev (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) :
    matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i (j + 1) k ≤ matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k := by
  unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 matrix_family_prime_weight_condition.exists_integral_adjoint_separator
  split_ifs with h1 h2 h3 h4
  · apply Real.toNNReal_le_toNNReal
    have : ((i : ℝ) + j) / r ≤ ((i : ℝ) + (j + 1 : ℕ)) / r :=
      div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg r)
    linarith
  all_goals first | exact le_rfl | exact bot_le | (exfalso; omega)

theorem scale_root_certificate_eq_zero_of_le {r : ℕ} (hr : 1 ≤ r) (η : ℝ) (k₀ : ℤ) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k = 0 := by
  unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 matrix_family_prime_weight_condition.exists_integral_adjoint_separator
  split_ifs with h1 h2 h3
  · apply Real.toNNReal_of_nonpos
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have : (1 : ℝ) ≤ ((i : ℝ) + j) / r := by
      rw [le_div_iff₀ hr0, one_mul]
      have : (r : ℝ) ≤ j := by exact_mod_cast hj
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    linarith
  all_goals first | rfl | (exfalso; omega)

theorem integer_threshold_pos {η : ℝ} (hη : 0 < η) : 0 < integer_threshold η := by
  unfold integer_threshold
  exact Int.ceil_pos.2 (div_pos (Real.log_pos (by norm_num)) hη)

theorem nonzero_weight_index_bounds {r : ℕ} {η : ℝ} (hη : 0 < η) {k₀ : ℤ} (hk₀ : k₀ ≤ 0) {i j : ℕ} {k : ℤ}
    (eva_108 : matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k ≠ 0) : k₀ ≤ k ∧ k < integer_threshold η := by
  unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 at eva_108
  split_ifs at eva_108 with h1 h2 h3
  · exact ⟨hk₀.trans h1.1, h1.2⟩
  · exact ⟨h2.1, h2.2.trans (integer_threshold_pos hη)⟩
  · exact absurd rfl eva_108
  · exact absurd rfl eva_108

theorem sequence_decay_bound {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η)
    (hr : 1 ≤ r) (hk₀ : k₀ ≤ 0) {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate}
    (h_arg_3639 : ∀ α j k, (h_loc_23096 α j k : ℝ) ≤ r * ((h_loc_23096 α j k : ℝ) - h_loc_23096 α (j + 1) k))
    (hle : ∀ α j k, h_loc_23096 α j k ≤ matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ α.2 j k) (x : AdmissibleScale Φ β r) :
    (root_certificate_at_admissible_scale (β := β) h η h_loc_23096 x).AffineRelationSystem r k₀ (integer_threshold η) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hl : (x.2 : ℕ) ≤ coordinates_of_weight_operator β r := Nat.lt_succ_iff.1 x.2.isLt
  have hs : ∀ j k, h_loc_23096 x.1 (j + 1) k ≤ h_loc_23096 x.1 j k := by
    intro j k
    have h1 := h_arg_3639 x.1 j k
    have h2 : (0 : ℝ) ≤ h_loc_23096 x.1 j k := NNReal.coe_nonneg _
    have h3 : ((h_loc_23096 x.1 (j + 1) k : ℝ≥0) : ℝ) ≤ h_loc_23096 x.1 j k := by
      by_contra hc
      have hc' := not_le.1 hc
      nlinarith
    exact_mod_cast h3
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => ?_, fun j k hj => ?_,
    fun j k eva_108 => ?_⟩
  · exact scaled_weight_antitone_step hh hl (hs j k)
  · exact scaled_weight_le_one hh hr hl ((hle _ _ _).trans (scale_root_certificate_le_one _ _ _ _ _ _))
  · apply weighted_scale_eq_zero_of_weight_zero hh
    exact le_antisymm ((hle _ _ _).trans (scale_root_certificate_eq_zero_of_le hr η k₀ _ hj k).le) bot_le
  · have h0 : h_loc_23096 x.1 j k ≠ 0 := fun h0 => eva_108 (weighted_scale_eq_zero_of_weight_zero hh h0)
    have h1 : matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ x.1.2 j k ≠ 0 := fun h1 =>
      h0 (le_antisymm (h1 ▸ hle _ _ _) bot_le)
    exact nonzero_weight_index_bounds hη hk₀ h1

theorem admissible_measure_initial_bound {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 20) (hr : 1 ≤ r) (hk₀ : k₀ ≤ 0) (x : AdmissibleScale Φ β r) :
    (root_enumeration_of_admissible_scale (β := β) h η k₀ x).AffineRelationSystem r k₀ (integer_threshold η) := by
  have hl : (x.2 : ℕ) ≤ coordinates_of_weight_operator β r := Nat.lt_succ_iff.1 x.2.isLt
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => ?_, fun j k hj => ?_,
    fun j k eva_108 => ?_⟩
  · by_cases hI : interval_index_condition h η β k
    · simp only [root_enumeration_of_admissible_scale, subset_polynomial, hI, ↓reduceIte]
      exact scaled_weight_antitone_step hh hl (scale_root_le_prev _ _ _ _ _ _)
    · simp only [root_enumeration_of_admissible_scale, subset_polynomial, hI, ↓reduceIte]
      split_ifs <;> first | exact le_rfl | exact bot_le | (exfalso; omega)
  · simp only [root_enumeration_of_admissible_scale, subset_polynomial]
    split_ifs with hI hW hj
    · exact scaled_weight_le_one hh hr hl (scale_root_certificate_le_one _ _ _ _ _ _)
    · rw [Real.toNNReal_le_one]
      have hρ : (scale_threshold β r : ℝ) = coordinates_of_weight_operator β r + 2 * r := by unfold scale_threshold; push_cast; ring
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have h_ne_zero_529 : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
      rw [div_le_one (by rw [hρ]; linarith), hρ]
      nlinarith [mul_nonneg hβ.le h_ne_zero_529]
    all_goals simp
  · simp only [root_enumeration_of_admissible_scale, subset_polynomial]
    split_ifs with hI hW hj'
    · exact weighted_scale_eq_zero_of_weight_zero hh (scale_root_certificate_eq_zero_of_le hr η k₀ _ hj k)
    all_goals first | rfl | (exfalso; omega)
  · simp only [root_enumeration_of_admissible_scale, subset_polynomial] at eva_108
    split_ifs at eva_108 with hI hW
    · obtain ⟨-, matrix_comparison_of_local_data, val_151⟩ := index_condition_bounds hh hη hβ' hI
      exact ⟨hk₀.trans matrix_comparison_of_local_data, val_151⟩
    all_goals first | exact hW | exact absurd rfl eva_108

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate
