module

public import P.CubicSplittingHeightData_M17872
public import P.CombineResidueCoordinatesSpec_M58629

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace ContinuousMeasure_3

theorem log_index_eq_iff_mem_interval {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) (k : ℤ) :
    ⌈Real.log (μ / h) / η⌉ - 1 = k ↔
      μ ∈ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) := by
  have h_loc_12434 : 0 < μ / h := div_pos hμ hh
  rw [sub_eq_iff_eq_add, Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have h_loc_21736 : (k : ℝ) * η < Real.log (μ / h) := (lt_div_iff₀ hη).1 (by linarith)
      have h3 := (Real.lt_log_iff_exp_lt h_loc_12434).1 h_loc_21736
      rw [lt_div_iff₀ hh] at h3
      linarith [mul_comm h (Real.exp (k * η))]
    · have h2' : Real.log (μ / h) ≤ ((k : ℝ) + 1) * η := (div_le_iff₀ hη).1 h2
      have h3 := (Real.log_le_iff_le_exp h_loc_12434).1 h2'
      rw [div_le_iff₀ hh] at h3
      linarith [mul_comm h (Real.exp (((k : ℝ) + 1) * η))]
  · rintro ⟨h1, h2⟩
    constructor
    · have h3 : Real.exp (k * η) < μ / h := by
        rw [lt_div_iff₀ hh]; linarith [mul_comm h (Real.exp (k * η))]
      have h4 := (lt_div_iff₀ hη).2 ((Real.lt_log_iff_exp_lt h_loc_12434).2 h3)
      linarith
    · have h3 : μ / h ≤ Real.exp ((k + 1) * η) := by
        rw [div_le_iff₀ hh]; linarith [mul_comm h (Real.exp (((k : ℝ) + 1) * η))]
      exact (div_le_iff₀ hη).2 ((Real.log_le_iff_le_exp h_loc_12434).2 h3)

theorem integral_log_steps_eq_sum {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (F : ℤ → ℝ) (S : Finset ℤ)
    (hF : ∀ k, k ∉ S → F k = 0) (G : ℝ → ℝ)
    (hG : ∀ μ, 0 < μ → G μ = F (⌈Real.log (μ / h) / η⌉ - 1) / μ) :
    ∫ μ in Set.Ioi (0 : ℝ), G μ = η * ∑ k ∈ S, F k := by
  have ha : ∀ k : ℤ, 0 < h * Real.exp (k * η) := fun k => mul_pos hh (Real.exp_pos _)
  have hb : ∀ k : ℤ, 0 < h * Real.exp ((k + 1) * η) := fun k => mul_pos hh (Real.exp_pos _)
  have hab : ∀ k : ℤ, h * Real.exp (k * η) ≤ h * Real.exp ((k + 1) * η) := fun k =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hh.le
  have key : Set.EqOn G (fun μ => ∑ k ∈ S,
      (Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))).indicator (fun μ => F k * μ⁻¹) μ)
      (Set.Ioi 0) := by
    intro μ hμ
    have hμ' : (0 : ℝ) < μ := hμ
    simp only [Set.indicator_apply]
    rw [hG μ hμ']
    have hc : ∀ k ∈ S, (if μ ∈ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))
        then F k * μ⁻¹ else 0) = if ⌈Real.log (μ / h) / η⌉ - 1 = k then F k * μ⁻¹ else 0 := by
      intro k _
      simp only [log_index_eq_iff_mem_interval hh hη hμ' k]
    rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq]
    split_ifs with hmem
    · rw [div_eq_mul_inv]
    · rw [hF _ hmem, zero_div]
  rw [setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [setIntegral_indicator measurableSet_Ioc]
    have hsub : Set.Ioi (0 : ℝ) ∩ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) =
        Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) :=
      Set.inter_eq_right.2 (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (ha k).le))
    rw [hsub, ← intervalIntegral.integral_of_le (hab k), intervalIntegral.integral_const_mul,
      integral_inv_of_pos (ha k) (hb k)]
    have hq : h * Real.exp ((k + 1) * η) / (h * Real.exp (k * η)) = Real.exp η := by
      rw [mul_div_mul_left _ _ hh.ne', ← Real.exp_sub]
      congr 1
      ring
    rw [hq, Real.log_exp, mul_comm]
  · intro k _
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc).restrict
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    exact continuousOn_const.mul (continuousOn_inv₀.mono fun x hx =>
      ne_of_gt (lt_of_lt_of_le (ha k) hx.1))

theorem profile_square_integral_eq_sum {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (n : ℕ) (P : RootEnumerationCertificate) (S : Finset ℤ)
    (hS : ∀ j k, k ∉ S → P j k = 0) :
    profile_comparison n (P.concatenate_intervals h η) (P.concatenate_intervals h η) = η * ∑ j ∈ Finset.range n, ∑ k ∈ S, (P j k : ℝ) ^ 2 := by
  unfold profile_comparison
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine integral_log_steps_eq_sum hh hη (fun k => (P j k : ℝ) ^ 2) S (fun k hk => by simp [hS j k hk]) _ ?_
  intro μ hμ
  simp only [RootEnumerationCertificate.concatenate_intervals, hμ, ↓reduceIte, sq]

theorem sum_range_ite_lt_1 {m F : ℕ} (hF : F ≤ m) :
    ∑ j ∈ Finset.range m, (((if j < F then 1 else 0 : ℝ≥0)) : ℝ) = F := by
  have h1 : ∀ j, (((if j < F then 1 else 0 : ℝ≥0)) : ℝ) = if j < F then 1 else 0 := fun j => by
    split_ifs <;> simp
  simp only [h1]
  rw [Finset.sum_boole]
  have h2 : (Finset.range m).filter (fun j => j < F) = Finset.range F := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h2, Finset.card_range]

theorem sum_range_indicator_le {n F m : ℕ} (hF : F ≤ m) :
    ∑ j ∈ Finset.range n, (if j < F then (1 : ℝ) else 0) ≤ m := by
  rw [Finset.sum_boole]
  have h1 : ((Finset.range n).filter (fun j => j < F)).card ≤ F := by
    calc ((Finset.range n).filter (fun j => j < F)).card ≤ (Finset.range F).card :=
          Finset.card_le_card fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
            exact hj.2
      _ = F := Finset.card_range F
  exact_mod_cast h1.trans hF

theorem interval_sum_eq_exp_sum {η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} (F : ℤ → ℕ) (hF : ∀ k, F k ≤ m) :
    (RootEnumerationCertificate.exists_refined_invariant_approximation F).wt η m k₀ k₁ =
      ∑ k ∈ Finset.Ico k₀ k₁, (F k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
  unfold RootEnumerationCertificate.wt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, ← sum_range_ite_lt_1 (hF k)]
  rfl

variable {σ Pl h_arg_11590 : Type}

theorem endpoint_certificate_upper (e : endpoint_order_condition Pl h_arg_11590 σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (π : Pl) (j : ℕ)
    (k : ℤ) : endpoint_root_certificate e h η lam A f (e.up π) j k =
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        root_certificate_family A f (e.up π) j k - endpoint_order_condition.exists_scaled_comparison_maps h η lam k else root_certificate_family A f (e.up π) j k := by
  show endpoint_root_certificate e h η lam A f (e (Sum.inl (π, 0))) j k = _
  simp only [endpoint_root_certificate, endpoint_order_condition.weighted_root_certificates, Equiv.symm_apply_apply]
  by_cases hc : j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k
  · rw [if_pos hc, if_pos hc]
    try rfl
  · rw [if_neg hc, if_neg hc]
    try rfl

theorem endpoint_certificate_lower (e : endpoint_order_condition Pl h_arg_11590 σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (π : Pl) (j : ℕ)
    (k : ℤ) : endpoint_root_certificate e h η lam A f (e.lo π) j k =
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        root_certificate_family A f (e.lo π) j k + endpoint_order_condition.exists_scaled_comparison_maps h η lam k else root_certificate_family A f (e.lo π) j k := by
  show endpoint_root_certificate e h η lam A f (e (Sum.inl (π, 1))) j k = _
  simp only [endpoint_root_certificate, endpoint_order_condition.weighted_root_certificates, Equiv.symm_apply_apply]
  by_cases hc : j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k
  · rw [if_pos hc, if_pos hc]
    try rfl
  · rw [if_neg hc, if_neg hc]
    try rfl

theorem endpoint_certificate_off_pair (e : endpoint_order_condition Pl h_arg_11590 σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (α : σ)
    (hα : ∀ p, e (Sum.inl p) ≠ α) (j : ℕ) (k : ℤ) :
    endpoint_root_certificate e h η lam A f α j k = root_certificate_family A f α j k := by
  simp only [endpoint_root_certificate, endpoint_order_condition.weighted_root_certificates]
  rcases hs : e.symm α with p | i
  · exact absurd (show e (Sum.inl p) = α by rw [← hs, Equiv.apply_symm_apply]) (hα p)
  · rfl

theorem log_scale_assignment_bound {lam η h A φ inverse_matrix_relations decode_assignment : ℝ} (hη : 0 < η) (hh : 0 < h) (h_ne_zero_861 : 0 ≤ A) (hA1 : A ≤ 1)
    (h_le_170 : 0 ≤ φ) (hlφ : lam * φ = h * decode_assignment) (number_field_polynomial_4 : decode_assignment ≤ 19 / 10) (h_loc_1940 : 0 < inverse_matrix_relations)
    (h_le_2303 : decode_assignment = inverse_matrix_relations * Real.exp η) (h_loc_4963 : inverse_matrix_relations = decode_assignment * Real.exp (-η)) :
    lam * η * (2 * A * φ - 2 * φ ^ 2) / 2 ≤ A * h * (decode_assignment - inverse_matrix_relations) + h * η * (19 / 10 * η) := by
  have h_loc_5437 : 0 < decode_assignment := by rw [h_le_2303]; exact mul_pos h_loc_1940 (Real.exp_pos η)
  have hx1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp η) h_loc_1940.le
  have hx2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-η)) h_loc_5437.le
  rw [← h_le_2303] at hx1
  rw [← h_loc_4963] at hx2
  have h_loc_7337 : η * decode_assignment ≤ (1 + η) * (decode_assignment - inverse_matrix_relations) := by nlinarith
  have h_le_3804 : decode_assignment - inverse_matrix_relations ≤ η * decode_assignment := by nlinarith
  have h_ne_zero_829 : 0 ≤ decode_assignment - inverse_matrix_relations := by nlinarith [mul_pos h_loc_1940 hη]
  have h_loc_8034 : 0 ≤ A * h := mul_nonneg h_ne_zero_861 hh.le
  have h_le_3159 : 0 ≤ h * η := (mul_pos hh hη).le
  have h_le_4847 : A * (decode_assignment - inverse_matrix_relations) ≤ 1 * (η * decode_assignment) := mul_le_mul hA1 h_le_3804 h_ne_zero_829 zero_le_one
  have exists_square_parameter_configuration : η * A * (lam * φ) - η * φ * (lam * φ) ≤ η * A * (h * decode_assignment) := by
    rw [hlφ]
    nlinarith [mul_nonneg (mul_nonneg hη.le h_le_170) (mul_nonneg hh.le h_loc_5437.le)]
  calc lam * η * (2 * A * φ - 2 * φ ^ 2) / 2
      = η * A * (lam * φ) - η * φ * (lam * φ) := by ring
    _ ≤ η * A * (h * decode_assignment) := exists_square_parameter_configuration
    _ = A * h * (η * decode_assignment) := by ring
    _ ≤ A * h * ((1 + η) * (decode_assignment - inverse_matrix_relations)) := mul_le_mul_of_nonneg_left h_loc_7337 h_loc_8034
    _ ≤ A * h * (decode_assignment - inverse_matrix_relations) + h * η * (19 / 10 * η) := by
        nlinarith [mul_le_mul_of_nonneg_left h_le_4847 h_le_3159,
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left number_field_polynomial_4 hη.le) h_le_3159]

theorem local_log_height_sum_bound {A φ : ℝ} (hA : 1 / 2 ≤ A) (h_le_170 : 0 ≤ φ) (h_mem_511 : φ ≤ 1 / 8) :
    2 * A * φ - 2 * φ ^ 2 ≤ 7 / 16 * A ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h_mem_511) (by linarith : (0 : ℝ) ≤ 3 / 8 - φ),
    mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 h_mem_511), sq_nonneg (A - 1 / 2)]

theorem weighted_log_sum_nonneg {A φ : ℝ} (h_le_170 : 0 ≤ φ) (hφA : φ ≤ A) : 0 ≤ 2 * A * φ - 2 * φ ^ 2 := by
  nlinarith [mul_nonneg h_le_170 (sub_nonneg.2 hφA)]

theorem eta_mul_le_mass_mul {η Q s m c : ℝ} (hη : 0 ≤ η) (hQ : Q ≤ c * (s * m)) (hs : s * η ≤ 9 / 10) (hm : 0 ≤ m)
    (hc : 0 ≤ c) : η * Q ≤ m * c := by
  nlinarith [mul_le_mul_of_nonneg_left hQ hη, mul_le_mul_of_nonneg_right hs (mul_nonneg hm hc),
    mul_nonneg hm hc]

theorem scaled_error_le_twice_product {h η s p c : ℝ} (h_le_3159 : 0 ≤ h * η) (hs : s * η ≤ 9 / 10) (hp0 : 0 ≤ p) (hpc : p ≤ c) :
    p * (s * (h * η * (19 / 10 * η))) ≤ 2 * h * η * c := by
  nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hp0 h_le_3159), mul_le_mul_of_nonneg_left hpc h_le_3159,
    mul_nonneg h_le_3159 (hp0.trans hpc)]

theorem sqrt_lower_bound_of_ratio {η Q Q' : ℝ} (hη : 0 ≤ η) (h_loc_969 : 9 / 16 * Q ≤ Q') :
    3 / 4 * Real.sqrt (η * Q) ≤ Real.sqrt (η * Q') := by
  calc 3 / 4 * Real.sqrt (η * Q) = Real.sqrt (9 / 16 * (η * Q)) := by
        rw [Real.sqrt_mul (show (0 : ℝ) ≤ 9 / 16 by norm_num) (η * Q), show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
    _ ≤ Real.sqrt (η * Q') := Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left h_loc_969 hη])


end ContinuousMeasure_3

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound
