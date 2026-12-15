module
public import P.CoordinatesOfWeightOperator_M75473
public import P.NonnegativeBoundProfile_M19487
public import P.ConcatenatedPointUpperBound_M59994
public import P.ConcatenatedPointUpperBound_M55205
public import P.MemExpCoverOfBounds_M75122

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

open PrimePolynomialMeasure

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

private theorem abs_max_div_sub_le (X Y D : ℝ) (hD : 0 < D) : |max X 0 / D - max (Y / D) 0| ≤ |X - Y| / D := by
  have e : max X 0 / D = max (X / D) 0 := by rw [← max_div_div_right hD.le, zero_div]
  rw [e]
  calc |max (X / D) 0 - max (Y / D) 0| ≤ |X / D - Y / D| := abs_max_sub_max_le_abs _ _ _
    _ = |X - Y| / D := by rw [← sub_div, abs_div, abs_of_pos hD]

private theorem affine_max_error_bound {a b c μ ν R l ρ η : ℝ} (ha : 0 < a) (hR : 0 < R) (hρ : R ≤ ρ) (hlo_200 : 0 ≤ l)
    (h_loc_16046 : l ≤ R) (hμν : μ ≤ ν) (hν : ν - μ ≤ 2 * η * μ) (h_lt_560 : μ ≤ 3 * a) (hη : 0 ≤ η) :
    |(3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) * (R / 2 - l)) -
      (3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) ν - 3 * a * b - 2 * ν) * (R / 2 - l))| /
      (3 * a * ρ) ≤ 10 * η := by
  have h_lt_505 : 0 < ρ := lt_of_lt_of_le hR hρ
  set g₁ := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hg₁
  set g₂ := max 0 (6 * min (a * b) ν - 3 * a * b - 2 * ν) with hg₂
  have hm1 : min (a * b) μ ≤ min (a * b) ν := min_le_min_left _ hμν
  have par_101 : min (a * b) ν ≤ min (a * b) μ + (ν - μ) := by
    rw [← min_add_add_right]
    exact min_le_min (by linarith) (by linarith)
  have hg : |g₁ - g₂| ≤ 8 * (ν - μ) := by
    rw [hg₁, hg₂, max_comm 0, max_comm 0]
    refine le_trans (abs_max_sub_max_le_abs _ _ _) ?_
    rw [abs_le]
    constructor <;> linarith
  have hl : |R / 2 - l| ≤ R / 2 := by
    rw [abs_le]
    constructor <;> linarith
  rw [div_le_iff₀ (by positivity)]
  have e : (3 * a * (c + R * b / 2) + g₁ * (R / 2 - l)) - (3 * a * (c + R * b / 2) + g₂ * (R / 2 - l)) =
      (g₁ - g₂) * (R / 2 - l) := by ring
  rw [e, abs_mul]
  have h1 : |g₁ - g₂| * |R / 2 - l| ≤ 8 * (ν - μ) * (R / 2) :=
    mul_le_mul hg hl (abs_nonneg _) (by linarith)
  have h2 : 8 * (ν - μ) * (R / 2) ≤ 8 * (2 * η * μ) * (R / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h3 := mul_nonneg (mul_nonneg hη hR.le) (sub_nonneg.mpr h_lt_560)
  have h4 := mul_le_mul_of_nonneg_left hρ (by positivity : (0 : ℝ) ≤ 24 * η * a)
  have h5 := mul_nonneg (mul_nonneg hη ha.le) h_lt_505.le
  nlinarith

theorem concatenated_interval_estimate (hN : FiniteScaleParameters h η β r k₀) {ω : RootEnumerationCertificate} (hω : ∀ j k, ω j k ≤ 1) (i : Fin (coordinates_of_weight_operator β r + 1)) (j : ℕ) {μ : ℝ}
    (hμ : μ ∈ real_parameter_region (scale_by_seven_fifths h)) (hμ' : μ ≤ 3 * scale_by_seven_fifths h) :
    |(sign_order_data_of_two_families (coordinates_of_weight_operator β r) (scale_by_seven_fifths h) (ω.concatenate_intervals h η) (RootEnumerationCertificate.concatenate_intervals (fun j k => (r : ℝ≥0) * ω j k) h η) i j μ : ℝ) /
        (3 * scale_by_seven_fifths h * scale_threshold β r) - ((combine_root_certificates_1 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) i).concatenate_intervals h η j μ : ℝ)| ≤ 10 * η := by
  have hh := hN.h_pos
  have hη := hN.inv_sq_pos
  have ha : 0 < scale_by_seven_fifths h := by unfold scale_by_seven_fifths; positivity
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) (show (0.76 : ℝ) * scale_by_seven_fifths h ≤ μ from hμ)
  obtain ⟨-, t2⟩ := mem_log_window hh hη hμ0
  have t1 := (mem_log_window hh hη hμ0).1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_rank
  have hR : (0 : ℝ) < coordinates_of_weight_operator β r := by
    have h_le_2297 : (0 : ℝ) < 60 * (r : ℝ) / β := div_pos (by linarith) hN.beta_condition
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr h_le_2297)
  have hρ : (coordinates_of_weight_operator β r : ℝ) ≤ scale_threshold β r := by unfold scale_threshold; push_cast; linarith
  have h_loc_23023 : ((i : ℕ) : ℝ) ≤ coordinates_of_weight_operator β r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  have h_le_3447 : η ≤ 1 := by linarith [hN.scale_eq_4, hN.beta_le_one_twentieth]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp η - 1 ≤ 2 * η := by
    have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; exact h_le_3447)
    rw [abs_of_pos hη] at this
    exact le_trans (le_abs_self _) this
  have hν : h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) - μ ≤ 2 * η * μ := by
    have e : h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) =
        h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) * Real.exp η := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    rw [e]
    have m1 := mul_le_mul_of_nonneg_right t1.le (Real.exp_pos η).le
    have dot_product_singleton_words := mul_le_mul_of_nonneg_left parabolic_lie_automorphism_exp_of_nilpotent_ad hμ0.le
    nlinarith
  simp only [sign_order_data_of_two_families, Set.indicator_of_mem hμ, RootEnumerationCertificate.concatenate_intervals, if_pos hμ0, combine_root_certificates_1, measure_error_bound, is_term_mul, prime_weight_term, PrimeMeasureTheory.lie_representation_of_adjoint_generation,
    Real.coe_toNNReal']
  exact le_trans (abs_max_div_sub_le _ _ _ (mul_pos (mul_pos (by norm_num) ha) (lt_of_lt_of_le hR hρ)))
    (affine_max_error_bound ha hR hρ (Nat.cast_nonneg _) h_loc_23023 t2 hν hμ' hη.le)

def weight_sign_order (h η β : ℝ) (r : ℕ) (k₀ : ℤ) (i : ℕ) : PrimeMeasureTheory.SignOrderData (coordinates_of_weight_operator β r) := fun l j μ =>
  Real.toNNReal (3 * scale_by_seven_fifths h * scale_threshold β r) * (subset_polynomial h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) l).concatenate_intervals h η j μ +
    (if j < r then (scale_window h η k₀).indicator (fun _ => Real.toNNReal (30 * scale_by_seven_fifths h * scale_threshold β r * η)) μ else 0)

theorem scale_window_subset (hN : FiniteScaleParameters h η β r k₀) {p n : ℕ} [Fact p.Prime] {lo : ℝ} (hlo : 2 ≤ lo)
    (hp : 3 * scale_by_seven_fifths h ≤ p * lo) (hrn : r ≤ n) (h_loc_22453 : lo ≤ h * Real.exp (k₀ * η))
    (h_loc_18809 : ∀ μ ∈ scale_window h η k₀, μ ∈ Ari_102.Pri_101.ima_100 p) (i : ℕ) :
    ∃ L : Non_100 p n, (L.a : ℝ) = scale_by_seven_fifths h ∧ L.lo = lo ∧ L.Gen_100 = r ∧
      L.b = (transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i)).concatenate_intervals h η ∧
      L.c = (coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i)).concatenate_intervals h η ∧
      profile_set_condition L (scale_window h η k₀) ∧ PrimeMeasureTheory.sign_order_condition_1 n (weight_sign_order h η β r k₀ i) ∧
      (∀ l j μ, μ ∈ real_parameter_region L.a → sign_order_data_of_two_families (coordinates_of_weight_operator β r) L.a L.b L.c l j μ ≤ weight_sign_order h η β r k₀ i l j μ) ∧
      (∀ l j μ, μ ∉ real_parameter_region L.a → weight_sign_order h η β r k₀ i l j μ = weight_sign_order h η β r k₀ i 0 j μ) ∧
      (∀ j μ, (L.c j μ : ℝ) ≤ 2 * r) ∧
      (∀ j μ, μ ∉ real_parameter_region L.a → j < L.Gen_100 → L.c 0 μ ≠ 0 →
        3 * L.a * ((2 * r : ℝ) + coordinates_of_weight_operator β r / 2) + μ * coordinates_of_weight_operator β r / 2 ≤ weight_sign_order h η β r k₀ i 0 j μ) := by
  obtain ⟨L, ha, h_le_3419, hD, hb, hc, hei_109, nor_101⟩ := PrimeScaleEstimates.imaginary_unit_action_twice hN hlo hp hrn h_loc_22453 h_loc_18809 i
  refine ⟨L, ha, h_le_3419, hD, hb, hc, hei_109, PrimeScaleEstimates.scale_sign_order_condition hN hrn i, ?_, ?_, nor_101, ?_⟩
  · intro l j μ hμ
    rw [ha] at hμ
    rw [ha, hb, hc]
    exact PrimeScaleEstimates.scale_profile_comparison hN i l j hμ
  · intro l j μ hμ
    rw [ha] at hμ
    exact PrimeScaleEstimates.concatenated_intervals_zero_off_support hN i l j hμ
  · intro j μ hμ hj hc0
    rw [ha] at hμ ⊢
    rw [hc] at hc0
    rw [hD] at hj
    exact PrimeScaleEstimates.scale_coordinate_error_bound hN i j hμ hj hc0

theorem mem_prime_power_measure_interval (hN : FiniteScaleParameters h η β r k₀) {p n : ℕ} [Fact p.Prime] {lo : ℝ} (hlo : 2 ≤ lo)
    (hp : 3 * scale_by_seven_fifths h ≤ p * lo) (hrn : r ≤ n) (h_loc_22453 : lo ≤ 6 / 5 * h)
    (h_loc_18809 : ∀ μ, 6 / 5 * h < μ → μ ≤ 8 / 5 * h → μ ∈ Ari_102.Pri_101.ima_100 p) {ω : RootEnumerationCertificate}
    (hst : ∀ j k, (ω j k : ℝ) ≤ r * ((ω j k : ℝ) - ω (j + 1) k)) (hω : ∀ j k, ω j k ≤ 1)
    (hr : ∀ j k, r ≤ j → ω j k = 0) (hb : ∀ j k, ¬ matrix_family_prime_weight_condition.admissible_scale_index η k → ω j k = 0) :
    ∃ L : Non_100 p n, (L.a : ℝ) = scale_by_seven_fifths h ∧ L.lo = lo ∧ L.Gen_100 = r ∧ L.b = ω.concatenate_intervals h η ∧
      L.c = RootEnumerationCertificate.concatenate_intervals (fun j k => (r : ℝ≥0) * ω j k) h η := by
  have hh := hN.h_pos
  have hη := hN.inv_sq_pos
  have ha : 0 < scale_by_seven_fifths h := by unfold scale_by_seven_fifths; positivity
  have h_loc_24420 : (0 : ℝ) < r := by exact_mod_cast hN.one_le_rank
  have hanti : ∀ j k, ω (j + 1) k ≤ ω j k := by
    intro j k
    by_contra hc
    push_neg at hc
    have hc' : (ω j k : ℝ) < ω (j + 1) k := by exact_mod_cast hc
    have := mul_neg_of_pos_of_neg h_loc_24420 (sub_neg.mpr hc')
    linarith [hst j k, NNReal.coe_nonneg (ω j k)]
  have hsupp : ∀ P : RootEnumerationCertificate, (∀ j k, P j k ≠ 0 → ω j k ≠ 0) →
      ∀ j μ, P.concatenate_intervals h η j μ ≠ 0 → lo < μ ∧ μ ∈ Ari_102.Pri_101.ima_100 p := by
    intro P hP j μ eva_108
    unfold RootEnumerationCertificate.concatenate_intervals at eva_108
    split_ifs at eva_108 with hμ
    · obtain ⟨t1, t2⟩ := mem_log_window hh hη hμ
      have hib : matrix_family_prime_weight_condition.admissible_scale_index η (⌈Real.log (μ / h) / η⌉ - 1) := by
        by_contra hnb
        exact hP _ _ eva_108 (hb _ _ hnb)
      obtain ⟨hb1, hb2⟩ := hib
      have m1 := mul_le_mul_of_nonneg_left hb1 hh.le
      have dot_product_singleton_words := mul_le_mul_of_nonneg_left hb2 hh.le
      have e1 : 6 / 5 * h < μ := by linarith
      have e2 : μ ≤ 8 / 5 * h := by linarith
      exact ⟨lt_of_le_of_lt h_loc_22453 e1, h_loc_18809 μ e1 e2⟩
    · exact absurd rfl eva_108
  have h_lt_942 : (0 : ℝ≥0) < ⟨scale_by_seven_fifths h, ha.le⟩ :=
    NNReal.coe_pos.mp (show (0 : ℝ) < ((⟨scale_by_seven_fifths h, ha.le⟩ : ℝ≥0) : ℝ) from ha)
  refine ⟨Non_100.mk ⟨scale_by_seven_fifths h, ha.le⟩ lo r (ω.concatenate_intervals h η) (RootEnumerationCertificate.concatenate_intervals (fun j k => (r : ℝ≥0) * ω j k) h η)
      h_lt_942 hlo hp hrn ?_ ?_ ?_ ?_ ?_ ?_, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨measurable_concatenate_intervals _ _ _, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
    · unfold RootEnumerationCertificate.concatenate_intervals
      split_ifs
      exacts [hω _ _, zero_le_one]
    · unfold RootEnumerationCertificate.concatenate_intervals
      split_ifs
      exacts [hanti _ _, le_rfl]
    · funext μ
      unfold RootEnumerationCertificate.concatenate_intervals
      split_ifs
      exacts [hr _ _ hj, rfl]
  · refine ⟨measurable_concatenate_intervals _ _ _, ⟨r, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
    · unfold RootEnumerationCertificate.concatenate_intervals
      split_ifs
      exacts [mul_le_of_le_one_right (by positivity) (hω _ _), by positivity]
    · unfold RootEnumerationCertificate.concatenate_intervals
      split_ifs
      exacts [mul_le_mul_of_nonneg_left (hanti _ _) (by positivity), le_rfl]
    · funext μ
      unfold RootEnumerationCertificate.concatenate_intervals
      split_ifs
      · show (r : ℝ≥0) * ω j _ = 0
        rw [hr _ _ hj, mul_zero]
      · rfl
  · intro j μ
    unfold RootEnumerationCertificate.concatenate_intervals
    split_ifs
    exacts [hω _ _, zero_le_one]
  · exact hsupp ω fun j k h => h
  · exact hsupp _ fun j k eva_108 h0 => eva_108 (by rw [h0, mul_zero])
  · intro j μ
    unfold RootEnumerationCertificate.concatenate_intervals
    split_ifs
    · rw [← NNReal.coe_le_coe]
      push_cast
      linarith [hst j (⌈Real.log (μ / h) / η⌉ - 1)]
    · simp

end ExtendedRiemannHypothesis_1.CutOutInWeight_1
