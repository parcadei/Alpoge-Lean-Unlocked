module

public import P.EvalSumElimEqAlgebraMapMul_M09839
public import P.RootCertificateAffineRelations_M94009

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate.LogRatio

open com_125 Ari_102 ExtendedRiemannHypothesis_1.CutOutInWeight_1

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem mem_scale_window_iff_index_bound (hh : 0 < h) (hη : 0 < η) {μ : ℝ} {k : ℤ}
    (h1 : h * Real.exp (k * η) < μ) (h2 : μ ≤ h * Real.exp ((k + 1) * η)) :
    μ ∈ scale_window h η k₀ ↔ determinant_equation_bound η k₀ k := by
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ {x y : ℝ}, x ≤ y → h * Real.exp (x * η) ≤ h * Real.exp (y * η) := fun hxy =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy hη.le)) hh.le
  unfold scale_window determinant_equation_bound
  change (_ < μ ∧ μ ≤ _) ↔ _
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · by_contra hk
      have hk' : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast (by omega : k + 1 ≤ k₀)
      linarith [parabolic_lie_automorphism_exp_of_nilpotent_ad hk']
    · by_contra hk
      have hk' : (integer_threshold η : ℝ) ≤ k := by exact_mod_cast (by omega : integer_threshold η ≤ k)
      linarith [parabolic_lie_automorphism_exp_of_nilpotent_ad hk']
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · have : (k₀ : ℝ) ≤ k := by exact_mod_cast hA
      linarith [parabolic_lie_automorphism_exp_of_nilpotent_ad this]
    · have : (k : ℝ) + 1 ≤ integer_threshold η := by exact_mod_cast (by omega : k + 1 ≤ integer_threshold η)
      linarith [parabolic_lie_automorphism_exp_of_nilpotent_ad this]

theorem scale_root_certificate_le_one_1 (i j : ℕ) (k : ℤ) : matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k ≤ 1 := by
  unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 matrix_family_prime_weight_condition.exists_integral_adjoint_separator
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | exact zero_le_one
      | exact Real.toNNReal_le_one.mpr (by linarith)

theorem measure_error_le_two_thirds (hN : FiniteScaleParameters h η β r k₀) {b : ℝ} (analytic_polynomial_condition_of_special_linear : 0 ≤ b) (hb1 : b ≤ 1) (l : ℕ) (μ : ℝ) :
    measure_error_bound h β r b (r * b) l μ ≤ 2 / 3 := by
  have ha : 0 < scale_by_seven_fifths h := by unfold scale_by_seven_fifths; linarith [hN.h_pos]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_rank
  have h_ne_zero_529 : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
  have hρ : (scale_threshold β r : ℝ) = coordinates_of_weight_operator β r + 2 * r := by unfold scale_threshold; push_cast; ring
  have hden : 0 < 3 * scale_by_seven_fifths h * (scale_threshold β r : ℝ) := by rw [hρ]; nlinarith
  have hab : 0 ≤ scale_by_seven_fifths h * b := mul_nonneg ha.le analytic_polynomial_condition_of_special_linear
  have hlo_200 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  unfold measure_error_bound
  set M := max 0 (6 * min (scale_by_seven_fifths h * b) μ - 3 * scale_by_seven_fifths h * b - 2 * μ) with hM
  have first_period_eq : 0 ≤ M := le_max_left _ _
  have h_le_1070 : M ≤ scale_by_seven_fifths h * b :=
    max_le hab (by linarith [min_le_left (scale_by_seven_fifths h * b) μ, min_le_right (scale_by_seven_fifths h * b) μ])
  have h1 : M * ((coordinates_of_weight_operator β r : ℝ) / 2 - l) ≤ scale_by_seven_fifths h * b * ((coordinates_of_weight_operator β r : ℝ) / 2) :=
    calc M * ((coordinates_of_weight_operator β r : ℝ) / 2 - l) ≤ M * ((coordinates_of_weight_operator β r : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) first_period_eq
      _ ≤ scale_by_seven_fifths h * b * ((coordinates_of_weight_operator β r : ℝ) / 2) := mul_le_mul_of_nonneg_right h_le_1070 (by positivity)
  have h2 : scale_by_seven_fifths h * b * (3 * r + 2 * coordinates_of_weight_operator β r) ≤ scale_by_seven_fifths h * (3 * r + 2 * coordinates_of_weight_operator β r) := by
    have hb' : scale_by_seven_fifths h * b ≤ scale_by_seven_fifths h := by nlinarith
    exact mul_le_mul_of_nonneg_right hb' (by positivity)
  have h3 : 0 ≤ scale_by_seven_fifths h * r := by positivity
  rw [div_le_iff₀ hden, hρ]
  nlinarith [h1, h2, h3]

theorem scale_weight_bound_1 (hN : FiniteScaleParameters h η β r k₀) (i l j : ℕ) (k : ℤ) :
    ((subset_polynomial h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) l j k : ℝ≥0) : ℝ) ≤ 1 - 10 * η := by
  have complex_coordinates : 10 * η ≤ 1 / 200 := by linarith [hN.scale_eq_4, hN.beta_le_one_twentieth]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_rank
  have h_ne_zero_529 : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
  have hρ : (scale_threshold β r : ℝ) = coordinates_of_weight_operator β r + 2 * r := by unfold scale_threshold; push_cast; ring
  have hb1 : (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k : ℝ) ≤ 1 := by exact_mod_cast scale_root_certificate_le_one_1 i j k
  unfold subset_polynomial
  split_ifs with hI hW hj
  · unfold combine_root_certificates_1
    rw [Real.coe_toNNReal']
    refine max_le ?_ (by linarith)
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    linarith [measure_error_le_two_thirds hN (NNReal.coe_nonneg (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k)) hb1 l (is_term_mul h η k)]
  · rw [Real.coe_toNNReal']
    refine max_le ?_ (by linarith)
    have hden : 0 < 3 * (scale_threshold β r : ℝ) := by rw [hρ]; linarith
    rw [div_le_iff₀ hden, hρ]
    nlinarith [mul_nonneg hN.beta_condition.le h_ne_zero_529]
  all_goals simp only [NNReal.coe_zero]; linarith

theorem prime_weight_product_formula {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : FiniteScaleParameters h η β r k₀) (i : ℕ) (l : Fin (coordinates_of_weight_operator β r + 1)) (j : ℕ)
    (μ : ℝ) : weight_sign_order h η β r k₀ i l j μ ≤ ((3 : ℕ) : ℝ≥0) * mem_103 h β r * induction_majorant h η r k₀ j μ := by
  classical
  have hh := hN.h_pos
  have hη := hN.inv_sq_pos
  have ha : 0 < scale_by_seven_fifths h := by unfold scale_by_seven_fifths; linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_rank
  have hρ : (scale_threshold β r : ℝ) = coordinates_of_weight_operator β r + 2 * r := by unfold scale_threshold; push_cast; ring
  have h_lt_112 : (0 : ℝ) < scale_threshold β r := by rw [hρ]; positivity
  have h_loc_21011 : 0 < scale_by_seven_fifths h * scale_threshold β r := mul_pos ha h_lt_112
  have h_lt_723 : 0 < 3 * scale_by_seven_fifths h * (scale_threshold β r : ℝ) := by nlinarith
  have h_lt_177 : 0 < 30 * scale_by_seven_fifths h * (scale_threshold β r : ℝ) * η := by nlinarith
  have hl : (l : ℕ) ≤ coordinates_of_weight_operator β r := Nat.lt_succ_iff.mp l.isLt
  have h_loc_2816 := window_affine_relations hN i hl
  unfold weight_sign_order induction_majorant RootEnumerationCertificate.concatenate_intervals
  by_cases hμ : 0 < μ
  · simp only [hμ, if_true]
    set k : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hk
    have hx : Real.log (μ / h) / η * η = Real.log (μ / h) := div_mul_cancel₀ _ hη.ne'
    have val_151 : (k : ℝ) < Real.log (μ / h) / η := by
      rw [hk]; push_cast; linarith [Int.ceil_lt_add_one (Real.log (μ / h) / η)]
    have valuation_condition_of_analytic_hypotheses : Real.log (μ / h) / η ≤ (k : ℝ) + 1 := by
      rw [hk]; push_cast; linarith [Int.le_ceil (Real.log (μ / h) / η)]
    have h_loc_12434 : 0 < μ / h := div_pos hμ hh
    have h1 : h * Real.exp (k * η) < μ := by
      have hlt : (k : ℝ) * η < Real.log (μ / h) := by rw [← hx]; exact mul_lt_mul_of_pos_right val_151 hη
      have he := Real.exp_lt_exp.mpr hlt
      rw [Real.exp_log h_loc_12434, lt_div_iff₀ hh] at he
      linarith
    have h2 : μ ≤ h * Real.exp ((k + 1) * η) := by
      have hle : Real.log (μ / h) ≤ ((k : ℝ) + 1) * η := by
        rw [← hx]; exact mul_le_mul_of_nonneg_right valuation_condition_of_analytic_hypotheses hη.le
      have he := Real.exp_le_exp.mpr hle
      rw [Real.exp_log h_loc_12434, div_le_iff₀ hh] at he
      linarith
    have h_mem_156 : μ ∈ scale_window h η k₀ ↔ determinant_equation_bound η k₀ k := mem_scale_window_iff_index_bound hh hη h1 h2
    by_cases h_loc_11716 : j < r ∧ determinant_equation_bound η k₀ k
    · rw [if_pos h_loc_11716, if_pos h_loc_11716.1, Set.indicator_apply, if_pos (h_mem_156.2 h_loc_11716.2)]
      have hP := scale_weight_bound_1 hN i l j k
      rw [← NNReal.coe_le_coe]
      have hm := mul_le_mul_of_nonneg_left hP h_lt_723.le
      have h_loc_12196 : (((3 : ℕ) : ℝ≥0) * mem_103 h β r : ℝ) = 3 * scale_by_seven_fifths h * scale_threshold β r := by
        unfold mem_103
        rw [Real.coe_toNNReal _ h_loc_21011.le]
        push_cast
        ring
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, mul_one]
      rw [h_loc_12196, Real.coe_toNNReal _ h_lt_723.le, Real.coe_toNNReal _ h_lt_177.le]
      nlinarith [hm]
    · have hP0 : subset_polynomial h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) l j k = 0 := by
        by_contra eva_108
        obtain ⟨hk₁, hk₂⟩ := h_loc_2816.2.2.2 j k eva_108
        by_cases hj : j < r
        · exact h_loc_11716 ⟨hj, hk₁, hk₂⟩
        · exact eva_108 (h_loc_2816.2.2.1 j k (not_lt.mp hj))
      have hI0 : (if j < r then (scale_window h η k₀).indicator
          (fun _ => Real.toNNReal (30 * scale_by_seven_fifths h * scale_threshold β r * η)) μ else 0) = 0 := by
        split_ifs with hj
        · rw [Set.indicator_apply, if_neg (fun hm => h_loc_11716 ⟨hj, h_mem_156.1 hm⟩)]
        · rfl
      rw [if_neg h_loc_11716, hP0, hI0]
      simp
  · have hI0 : (if j < r then (scale_window h η k₀).indicator
        (fun _ => Real.toNNReal (30 * scale_by_seven_fifths h * scale_threshold β r * η)) μ else 0) = 0 := by
      split_ifs with hj
      · refine Set.indicator_apply_eq_zero.mpr fun hm => ?_
        have hA : h * Real.exp (k₀ * η) < μ := hm.1
        have := mul_pos hh (Real.exp_pos (k₀ * η))
        exact absurd (this.trans hA) hμ
      · rfl
    simp only [hμ, if_false, hI0]
    simp

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate.LogRatio
