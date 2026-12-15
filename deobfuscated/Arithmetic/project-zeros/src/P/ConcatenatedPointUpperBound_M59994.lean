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

private theorem mem_log_window {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  have h1 : ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) < Real.log (μ / h) / η := by
    push_cast; linarith [Int.ceil_lt_add_one (Real.log (μ / h) / η)]
  have h2 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1 := by
    push_cast; linarith [Int.le_ceil (Real.log (μ / h) / η)]
  have h_loc_12434 : 0 < μ / h := div_pos hμ hh
  constructor
  · have e : ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η < Real.log (μ / h) := by
      have := mul_lt_mul_of_pos_right h1 hη
      rwa [div_mul_cancel₀ _ hη.ne'] at this
    have := Real.exp_lt_exp.mpr e
    rw [Real.exp_log h_loc_12434] at this
    calc h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < h * (μ / h) :=
          mul_lt_mul_of_pos_left this hh
      _ = μ := by field_simp
  · have e : Real.log (μ / h) ≤ (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η := by
      have := mul_le_mul_of_nonneg_right h2 hη.le
      rwa [div_mul_cancel₀ _ hη.ne'] at this
    have := Real.exp_le_exp.mpr e
    rw [Real.exp_log h_loc_12434] at this
    calc μ = h * (μ / h) := by field_simp
      _ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) :=
          mul_le_mul_of_nonneg_left this hh.le

private theorem measurable_concatenate_intervals (P : RootEnumerationCertificate) (h η : ℝ) (j : ℕ) : Measurable (P.concatenate_intervals h η j) := by
  unfold RootEnumerationCertificate.concatenate_intervals
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

private theorem profile_eq_ceil_log (P : RootEnumerationCertificate) {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    P.concatenate_intervals h η j μ = P j (⌈Real.log (μ / h) / η⌉ - 1) := by
  unfold RootEnumerationCertificate.concatenate_intervals; rw [ite_eq_left hμ]

private theorem concatenate_intervals_nonpos (P : RootEnumerationCertificate) {μ : ℝ} (hμ : μ ≤ 0) (j : ℕ) : P.concatenate_intervals h η j μ = 0 := by
  unfold RootEnumerationCertificate.concatenate_intervals; rw [ite_eq_right (not_lt.mpr hμ)]

private theorem concatenated_point_upper_bound (P : RootEnumerationCertificate) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B) (j : ℕ) (μ : ℝ) :
    P.concatenate_intervals h η j μ ≤ B := by
  unfold RootEnumerationCertificate.concatenate_intervals; split_ifs
  · exact hB _ _
  · exact zero_le

private theorem concatenate_family_bound (P : RootEnumerationCertificate) (m : ℕ) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B)
    (hanti : ∀ j k, P (j + 1) k ≤ P j k) (hz : ∀ j k, m ≤ j → P j k = 0) :
    com_125.nonnegative_function_family_bound m (P.concatenate_intervals h η) := by
  refine ⟨measurable_concatenate_intervals P h η, ⟨B, concatenated_point_upper_bound P B hB⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold RootEnumerationCertificate.concatenate_intervals; split_ifs
    · exact hanti _ _
    · exact le_refl _
  · funext μ
    simp only [RootEnumerationCertificate.concatenate_intervals, Pi.zero_apply, hz _ _ hj, ite_self]

private theorem mul_exp_mul_le (hh : 0 < h) (hη : 0 < η) {x y : ℝ} (hxy : x ≤ y) :
    h * Real.exp (x * η) ≤ h * Real.exp (y * η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy hη.le)) hh.le

private theorem scale_window_iff_index_bound (hh : 0 < h) (hη : 0 < η) {μ : ℝ} {k : ℤ}
    (h1 : h * Real.exp (k * η) < μ) (h2 : μ ≤ h * Real.exp ((k + 1) * η)) :
    μ ∈ scale_window h η k₀ ↔ determinant_equation_bound η k₀ k := by
  unfold scale_window determinant_equation_bound
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · by_contra hk
      have hk' : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast (by omega : k + 1 ≤ k₀)
      linarith [mul_exp_mul_le hh hη hk']
    · by_contra hk
      have hk' : (integer_threshold η : ℝ) ≤ k := by exact_mod_cast (by omega : integer_threshold η ≤ k)
      linarith [mul_exp_mul_le hh hη hk']
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · have : (k₀ : ℝ) ≤ k := by exact_mod_cast hA
      linarith [mul_exp_mul_le hh hη this]
    · have : (k : ℝ) + 1 ≤ integer_threshold η := by exact_mod_cast (by omega : k + 1 ≤ integer_threshold η)
      linarith [mul_exp_mul_le hh hη this]

private theorem scale_root_certificate_le_one (i j : ℕ) (k : ℤ) : matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k ≤ 1 := by
  unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 matrix_family_prime_weight_condition.exists_integral_adjoint_separator
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | exact Real.toNNReal_le_one.mpr (by linarith)

private theorem scale_certificate_eq_zero_of_ge (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k = 0 := by
  unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 matrix_family_prime_weight_condition.exists_integral_adjoint_separator
  have h0 : 1 - ((i : ℝ) + j) / r ≤ 0 := by
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rw [sub_nonpos, le_div_iff₀ hr']
    have : (r : ℝ) ≤ j := by exact_mod_cast hj
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  split_ifs <;> first
      | rfl
      | exact Real.toNNReal_eq_zero.mpr h0
      | (exfalso; omega)

private theorem scale_certificate_antitone_step (i j : ℕ) (k : ℤ) :
    matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i (j + 1) k ≤ matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k := by
  unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 matrix_family_prime_weight_condition.exists_integral_adjoint_separator
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact Real.toNNReal_le_toNNReal (by push_cast; gcongr; linarith)

private theorem index_bound_of_certificate_ne_zero (hN : FiniteScaleParameters h η β r k₀) (i j : ℕ) {k : ℤ} (hk : matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k ≠ 0) :
    determinant_equation_bound η k₀ k := by
  have hE : 0 < integer_threshold η := Int.ceil_pos.mpr (div_pos (Real.log_pos one_lt_two) hN.inv_sq_pos)
  have := hN.initial_index_nonpos
  unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 at hk
  unfold determinant_equation_bound
  split_ifs at hk with h1 h2 <;> first
      | exact absurd rfl hk
      | exact ⟨by omega, h1.2⟩
      | exact ⟨h2.1, by omega⟩

private theorem index_pos_and_lt_threshold (hN : FiniteScaleParameters h η β r k₀) {k : ℤ} (hk : interval_index_condition h η β k) : 0 < k ∧ k < integer_threshold η := by
  obtain ⟨h1, h2⟩ := hk
  have hh := hN.h_pos
  have hη := hN.inv_sq_pos
  have hβ := hN.beta_le_one_twentieth
  have h_ne_zero_1056 := hN.beta_condition
  unfold scale_by_seven_fifths at h1 h2
  unfold is_term_mul at h2
  have e1 : 0 < (k : ℝ) * η := by
    by_contra hc
    push Not at hc
    have := Real.exp_le_exp.mpr hc
    rw [Real.exp_zero] at this
    nlinarith [mul_le_mul_of_nonneg_left this hh.le]
  have e2 : Real.exp (((k : ℝ) + 1) * η) < 2 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hh.le]
  have spe_100 : ((k : ℝ) + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt two_pos).mpr e2
  have finite_prime_condition_of_max_valuation_diff : (k : ℝ) + 1 < Real.log 2 / η := (lt_div_iff₀ hη).mpr spe_100
  have integral_polynomial_hypothesis_of_aux_conditions : (k : ℝ) + 1 < (integer_threshold η : ℝ) := lt_of_lt_of_le finite_prime_condition_of_max_valuation_diff (Int.le_ceil _)
  have eval_zero_combination_eq_sq : k + 1 < integer_threshold η := by exact_mod_cast integral_polynomial_hypothesis_of_aux_conditions
  have h_loc_14860 : (0 : ℝ) < k := by
    by_contra hc
    push Not at hc
    nlinarith
  exact ⟨by exact_mod_cast h_loc_14860, by omega⟩

private theorem max_add_mul_max_le {r x y : ℝ} (hr : 1 ≤ r) (hx : x ≤ 1) (hy : r * y = r * x - 1) :
    max x 0 + r * max y 0 ≤ r * max x 0 := by
  rcases le_or_gt x 0 with h1 | h1 <;> rcases le_or_gt y 0 with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]; simp
  · nlinarith
  · rw [max_eq_left h1.le, max_eq_right h2]; nlinarith
  · rw [max_eq_left h1.le, max_eq_left h2.le]; nlinarith

private theorem integral_adjoint_separator_bound (hr : 1 ≤ r) (i j : ℕ) (k : ℤ) :
    matrix_family_prime_weight_condition.exists_integral_adjoint_separator r i j k + (r : ℝ≥0) * matrix_family_prime_weight_condition.exists_integral_adjoint_separator r i (j + 1) k ≤ (r : ℝ≥0) * matrix_family_prime_weight_condition.exists_integral_adjoint_separator r i j k := by
  unfold matrix_family_prime_weight_condition.exists_integral_adjoint_separator
  rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast,
    Real.coe_toNNReal', Real.coe_toNNReal']
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  refine max_add_mul_max_le hr1 (by linarith) ?_
  push_cast
  field_simp
  ring

private theorem root_transform_le_one (i j : ℕ) (k : ℤ) : transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) j k ≤ 1 := by
  unfold transform_root_certificate
  split_ifs <;> first
      | exact scale_root_certificate_le_one i j k
      | exact le_refl _
      | exact zero_le

private theorem root_field_bound_le_twice_rank (i j : ℕ) (k : ℤ) :
    coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) j k ≤ 2 * (r : ℝ≥0) := by
  unfold coordinate_field_const
  split_ifs
  · calc (r : ℝ≥0) * matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k ≤ r * 1 :=
        mul_le_mul_of_nonneg_left (scale_root_certificate_le_one i j k) zero_le
      _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (zero_le) one_le_two
  · exact_mod_cast Nat.sub_le (2 * r) j
  · exact zero_le
  · exact zero_le

private theorem transform_eq_zero_of_ge_rank (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) j k = 0 := by
  unfold transform_root_certificate
  split_ifs <;> first
      | rfl
      | exact scale_certificate_eq_zero_of_ge hr i hj k
      | (exfalso; omega)

private theorem coordinate_eq_zero_of_ge_rank (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) j k = 0 := by
  unfold coordinate_field_const
  split_ifs <;> first
      | rfl
      | rw [scale_certificate_eq_zero_of_ge hr i hj k, mul_zero]
      | (exfalso; omega)

private theorem transform_succ_le (i j : ℕ) (k : ℤ) :
    transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) (j + 1) k ≤ transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) j k := by
  unfold transform_root_certificate
  split_ifs <;> first
      | exact scale_certificate_antitone_step i j k
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)

private theorem coordinate_succ_le (i j : ℕ) (k : ℤ) :
    coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) (j + 1) k ≤ coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) j k := by
  unfold coordinate_field_const
  split_ifs <;> first
      | exact mul_le_mul_of_nonneg_left (scale_certificate_antitone_step i j k) zero_le
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact_mod_cast (by omega : 2 * r - (j + 1) ≤ 2 * r - j)

private theorem determinant_bound_of_certificate_ne_zero (hN : FiniteScaleParameters h η β r k₀) (i j : ℕ) {k : ℤ}
    (hk : transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) j k ≠ 0) : determinant_equation_bound η k₀ k := by
  unfold transform_root_certificate at hk
  split_ifs at hk <;> first
      | exact absurd rfl hk
      | exact index_bound_of_certificate_ne_zero hN i j hk
      | assumption

private theorem determinant_bound_of_nonzero_entry (hN : FiniteScaleParameters h η β r k₀) (i j : ℕ) {k : ℤ}
    (hk : coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) j k ≠ 0) : determinant_equation_bound η k₀ k := by
  unfold coordinate_field_const at hk
  split_ifs at hk <;> first
      | exact absurd rfl hk
      | exact index_bound_of_certificate_ne_zero hN i j (right_ne_zero_of_mul hk)
      | assumption

private theorem transform_scale_root_certificate (hN : FiniteScaleParameters h η β r k₀) (i j : ℕ) (k : ℤ) :
    transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) j k + coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) (j + 1) k ≤
      coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) j k := by
  unfold transform_root_certificate coordinate_field_const
  by_cases hI : interval_index_condition h η β k
  · simp only [ite_eq_left hI]
    obtain ⟨matrix_comparison_of_local_data, val_151⟩ := index_pos_and_lt_threshold hN hI
    have e : ∀ m, matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i m k = matrix_family_prime_weight_condition.exists_integral_adjoint_separator r i m k := fun m => by
      unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1; rw [ite_eq_left ⟨matrix_comparison_of_local_data.le, val_151⟩]
    simp only [e]
    exact integral_adjoint_separator_bound hN.one_le_rank i j k
  · simp only [ite_eq_right hI]
    split_ifs <;> first
      | exact le_refl _
      | (exfalso; omega)
      | exact_mod_cast (by omega : 1 + (2 * r - (j + 1)) ≤ 2 * r - j)
      | (rw [add_zero]; exact_mod_cast (by omega : 1 ≤ 2 * r - j))
      | simp

private theorem concatenate_scale_window_bound (hN : FiniteScaleParameters h η β r k₀) {lo : ℝ} {p : ℕ}
    (h_loc_22453 : lo ≤ h * Real.exp (k₀ * η))
    (h_loc_18809 : ∀ μ ∈ scale_window h η k₀, μ ∈ Ari_102.Pri_101.ima_100 p) (P : RootEnumerationCertificate)
    (hP : ∀ j k, P j k ≠ 0 → determinant_equation_bound η k₀ k)
    (j : ℕ) (μ : ℝ) (eva_108 : P.concatenate_intervals h η j μ ≠ 0) : lo < μ ∧ μ ∈ Ari_102.Pri_101.ima_100 p := by
  have hμ : 0 < μ := by
    by_contra hc
    exact eva_108 (concatenate_intervals_nonpos P (not_lt.mp hc) j)
  rw [profile_eq_ceil_log P hμ] at eva_108
  obtain ⟨t1, t2⟩ := mem_log_window hN.h_pos hN.inv_sq_pos hμ
  have hw : μ ∈ scale_window h η k₀ := (scale_window_iff_index_bound hN.h_pos hN.inv_sq_pos t1 t2).mpr (hP _ _ eva_108)
  have hw1 : h * Real.exp (k₀ * η) < μ := hw.1
  exact ⟨lt_of_le_of_lt h_loc_22453 hw1, h_loc_18809 μ hw⟩

theorem imaginary_unit_action_twice (hN : FiniteScaleParameters h η β r k₀) {p n : ℕ} [Fact p.Prime] {lo : ℝ} (hlo : 2 ≤ lo)
    (hp : 3 * scale_by_seven_fifths h ≤ p * lo) (hrn : r ≤ n) (h_loc_22453 : lo ≤ h * Real.exp (k₀ * η))
    (h_loc_18809 : ∀ μ ∈ scale_window h η k₀, μ ∈ Ari_102.Pri_101.ima_100 p) (i : ℕ) :
    ∃ L : Non_100 p n, (L.a : ℝ) = scale_by_seven_fifths h ∧ L.lo = lo ∧ L.Gen_100 = r ∧
      L.b = (transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i)).concatenate_intervals h η ∧
      L.c = (coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i)).concatenate_intervals h η ∧
      profile_set_condition L (scale_window h η k₀) ∧ ∀ j μ, (L.c j μ : ℝ) ≤ 2 * r := by
  have hh := hN.h_pos
  have hη := hN.inv_sq_pos
  have hr : 0 < r := hN.one_le_rank
  have ha0 : 0 < scale_by_seven_fifths h := by unfold scale_by_seven_fifths; positivity
  have hac : (((scale_by_seven_fifths h).toNNReal : ℝ≥0) : ℝ) = scale_by_seven_fifths h := Real.coe_toNNReal _ ha0.le
  refine ⟨{
      a := (scale_by_seven_fifths h).toNNReal
      lo := lo
      Gen_100 := r
      b := (transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i)).concatenate_intervals h η
      c := (coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i)).concatenate_intervals h η
      a_pos := Real.toNNReal_pos.mpr ha0
      two_le_lower_cutoff := hlo
      three_mul_le_prime_mul_lo := by rw [hac]; exact hp
      generation_degree_le := hrn
      nonnegative_family_bound_at_b := concatenate_family_bound _ r 1 (root_transform_le_one i) (transform_succ_le i) (fun j k hj => transform_eq_zero_of_ge_rank hr i hj k)
      nonnegative_family_bound_at_c := concatenate_family_bound _ r (2 * (r : ℝ≥0)) (root_field_bound_le_twice_rank i) (coordinate_succ_le i)
        (fun j k hj => coordinate_eq_zero_of_ge_rank hr i hj k)
      weight_le_one := concatenated_point_upper_bound _ 1 (root_transform_le_one i)
      coeff_support := concatenate_scale_window_bound hN h_loc_22453 h_loc_18809 _ (determinant_bound_of_certificate_ne_zero hN i)
      support_above_lo := concatenate_scale_window_bound hN h_loc_22453 h_loc_18809 _ (determinant_bound_of_nonzero_entry hN i)
      cost_add_tail_le := fun j μ => by
        unfold RootEnumerationCertificate.concatenate_intervals
        split_ifs
        · exact transform_scale_root_certificate hN i j _
        · simp }, hac, rfl, rfl, rfl, rfl, ⟨measurableSet_Ioc, ?_⟩, ?_⟩
  · intro j μ hμ
    dsimp only at hμ ⊢
    simp only [real_parameter_region, Set.mem_ofPred_eq, not_le, hac] at hμ
    unfold scale_by_seven_fifths at hμ
    rcases le_or_gt μ 0 with hμ0 | hμ0
    · rw [concatenate_intervals_nonpos _ hμ0]
      have h_loc_16518 : μ ∉ scale_window h η k₀ := fun hw => by
        have hw1 : h * Real.exp (k₀ * η) < μ := hw.1
        linarith [mul_pos hh (Real.exp_pos (k₀ * η))]
      rw [ite_eq_right fun hc => h_loc_16518 hc.2]
    · rw [profile_eq_ceil_log _ hμ0]
      obtain ⟨t1, t2⟩ := mem_log_window hh hη hμ0
      have hnI : ¬ interval_index_condition h η β (⌈Real.log (μ / h) / η⌉ - 1) := fun hI => by
        have hI1 := hI.1
        unfold scale_by_seven_fifths at hI1
        nlinarith [hN.beta_le_one_twentieth]
      have hiff := scale_window_iff_index_bound (k₀ := k₀) hh hη t1 t2
      unfold transform_root_certificate
      rw [ite_eq_right hnI]
      by_cases hW : determinant_equation_bound η k₀ (⌈Real.log (μ / h) / η⌉ - 1)
      · rw [ite_eq_left hW]
        by_cases hj : j < r <;> simp [hj, hiff.mpr hW]
      · rw [ite_eq_right hW, ite_eq_right fun hc => hW (hiff.mp hc.2)]
  · intro j μ
    dsimp only
    exact_mod_cast concatenated_point_upper_bound _ (2 * (r : ℝ≥0)) (root_field_bound_le_twice_rank i) j μ

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeScaleEstimates
