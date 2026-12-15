module
public import P.PrimeScaleNonneg_M64688

@[expose] public section

namespace com_125

open Real MeasureTheory

noncomputable def depth (F t : ℝ → ℝ) (j₀ vr μ : ℝ) : ℝ := μ * max (F (max μ j₀) - t (vr * μ)) 0

variable {σ : Type} [Fintype σ] {r n : σ → ℝ} {F t : σ → ℝ → ℝ} {m c M j₀ vr w a infinite_place_bounds_1 B top : ℝ}

private theorem integrable_on_bounded_interval {f : ℝ → ℝ} {b C : ℝ} (hf : Measurable f)
    (hC : ∀ x ∈ Set.Ioc 0 b, |f x| ≤ C) : IntegrableOn f (Set.Ioc 0 b) := by
  refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa [Real.norm_eq_abs] using hC x hx

private theorem measurable_real_measure_profile : Measurable real_measure_profile := by
  unfold real_measure_profile
  exact (measurable_const.sub (((measurable_const.sub measurable_id).max measurable_const).pow_const 4)).div
    measurable_id

private theorem measurable_depth_1 {F t : ℝ → ℝ} (hF : Measurable F) (ht : Antitone t) (j₀ vr : ℝ) :
    Measurable (depth F t j₀ vr) := by
  unfold depth
  exact measurable_id.mul (((hF.comp (measurable_id.max measurable_const)).sub
    (ht.measurable.comp (measurable_const.mul measurable_id))).max measurable_const)

private theorem integral_scaled_measure_profile {b c : ℝ} (hc : 0 < c) :
    ∫ ν in (0 : ℝ)..b, real_measure_profile (ν / c) = c * prime_scale_1 (b / c) := by
  rw [intervalIntegral.integral_comp_div (f := real_measure_profile) hc.ne', zero_div, smul_eq_mul]
  rfl

structure IntegralTailHypotheses (r n : ℝ) (F t : ℝ → ℝ) (m c M j₀ vr a top : ℝ) : Prop where
  half_le_radius : 1 / 2 ≤ r
  r_le : r ≤ 2
  eventually_nonneg_1 : ∀ μ, j₀ ≤ μ → 0 ≤ F μ
  mem_filtration_of_le_1 : ∀ μ, j₀ ≤ μ → F μ ≤ m
  mul_tail_le : ∀ μ, j₀ ≤ μ → μ * F μ ≤ c * M
  tail_almost_antitone : ∀ μ μ', j₀ ≤ μ → μ ≤ μ' → F μ' ≤ F μ + 10
  monotone_on_mul_function : MonotoneOn (fun μ => μ * F μ) (Set.Ici j₀)
  measurable_1 : Measurable F
  antitone_1 : Antitone t
  majorant_nonneg : ∀ μ, 0 ≤ t μ
  le_of_maximal_lie_bound : ∀ μ, t μ ≤ n
  majorant_eq_zero_of_top_le : ∀ μ, top ≤ μ → t μ = 0
  le_majorant_on_interval : ∀ μ ∈ Set.Icc j₀ (r * a), F μ ≤ t μ
  threshold_pos : 0 < j₀
  threshold_le_mul : j₀ ≤ r * a
  logarithmic_bound_2 : 1 ≤ vr
  top_le : top ≤ vr * j₀

theorem depth_monotone_on_positive {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : IntegralTailHypotheses r n F t m c M j₀ vr a top) :
    MonotoneOn (depth F t j₀ vr) (Set.Ioi 0) := by
  intro μ hμ μ' hμ' hle
  simp only [Set.mem_Ioi] at hμ hμ'
  have h_lt_741 : 0 < vr := lt_of_lt_of_le one_pos h.logarithmic_bound_2
  unfold depth
  by_cases h' : j₀ ≤ μ'
  · have ht' : t (vr * μ') = 0 := h.majorant_eq_zero_of_top_le _ (le_trans h.top_le (mul_le_mul_of_nonneg_left h' h_lt_741.le))
    rw [ht', max_eq_left h', sub_zero, max_eq_left (h.eventually_nonneg_1 _ h')]
    by_cases h'' : j₀ ≤ μ
    · have ht'' : t (vr * μ) = 0 :=
        h.majorant_eq_zero_of_top_le _ (le_trans h.top_le (mul_le_mul_of_nonneg_left h'' h_lt_741.le))
      rw [ht'', max_eq_left h'', sub_zero, max_eq_left (h.eventually_nonneg_1 _ h'')]
      exact h.monotone_on_mul_function (Set.mem_Ici.2 h'') (Set.mem_Ici.2 h') hle
    · push_neg at h''
      rw [max_eq_right h''.le]
      calc μ * max (F j₀ - t (vr * μ)) 0 ≤ μ * F j₀ := by
            apply mul_le_mul_of_nonneg_left _ hμ.le
            exact max_le (by linarith [h.majorant_nonneg (vr * μ)]) (h.eventually_nonneg_1 _ le_rfl)
        _ ≤ j₀ * F j₀ := mul_le_mul_of_nonneg_right h''.le (h.eventually_nonneg_1 _ le_rfl)
        _ ≤ μ' * F μ' := h.monotone_on_mul_function (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h') h'
  · push_neg at h'
    have h'' : μ < j₀ := lt_of_le_of_lt hle h'
    rw [max_eq_right h'.le, max_eq_right h''.le]
    apply mul_le_mul hle _ (le_max_right _ _) hμ'.le
    apply max_le_max _ le_rfl
    have : t (vr * μ') ≤ t (vr * μ) := h.antitone_1 (mul_le_mul_of_nonneg_left hle h_lt_741.le)
    linarith

theorem depth_le_scaled_difference {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : IntegralTailHypotheses r n F t m c M j₀ vr a top)
    {μ : ℝ} (hμ : μ ∈ Set.Ioc 0 (r * a)) : depth F t j₀ vr μ ≤ μ * (t μ - t (vr * μ)) := by
  obtain ⟨hμ0, h_loc_9494⟩ := hμ
  have h_loc_6618 : F (max μ j₀) ≤ t μ := by
    rcases le_total j₀ μ with hj | hj
    · rw [max_eq_left hj]
      exact h.le_majorant_on_interval _ ⟨hj, h_loc_9494⟩
    · rw [max_eq_right hj]
      exact le_trans (h.le_majorant_on_interval _ ⟨le_rfl, h.threshold_le_mul⟩) (h.antitone_1 hj)
  have htv : t (vr * μ) ≤ t μ := h.antitone_1 (le_mul_of_one_le_left hμ0.le h.logarithmic_bound_2)
  unfold depth
  apply mul_le_mul_of_nonneg_left _ hμ0.le
  exact max_le (by linarith) (by linarith)

theorem depth_nonneg_and_le {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : IntegralTailHypotheses r n F t m c M j₀ vr a top)
    {μ : ℝ} (hμ : 0 < μ) : 0 ≤ depth F t j₀ vr μ ∧ depth F t j₀ vr μ ≤ min (m * μ) (c * M) := by
  have hmax : j₀ ≤ max μ j₀ := le_max_right _ _
  have hF0 := h.eventually_nonneg_1 _ hmax
  have h_loc_19570 : max (F (max μ j₀) - t (vr * μ)) 0 ≤ F (max μ j₀) :=
    max_le (by linarith [h.majorant_nonneg (vr * μ)]) hF0
  unfold depth
  refine ⟨mul_nonneg hμ.le (le_max_right _ _), le_min ?_ ?_⟩
  · calc μ * max (F (max μ j₀) - t (vr * μ)) 0 ≤ μ * F (max μ j₀) :=
          mul_le_mul_of_nonneg_left h_loc_19570 hμ.le
      _ ≤ μ * m := mul_le_mul_of_nonneg_left (h.mem_filtration_of_le_1 _ hmax) hμ.le
      _ = m * μ := mul_comm _ _
  · calc μ * max (F (max μ j₀) - t (vr * μ)) 0 ≤ μ * F (max μ j₀) :=
          mul_le_mul_of_nonneg_left h_loc_19570 hμ.le
      _ ≤ max μ j₀ * F (max μ j₀) := mul_le_mul_of_nonneg_right (le_max_left _ _) hF0
      _ ≤ c * M := h.mul_tail_le _ hmax

theorem integral_tail_family_bound (h : ∀ α, IntegralTailHypotheses (r α) (n α) (F α) (t α) m c M j₀ vr a top) (hw : 0 < w)
    (h_ne_zero_697 : 0 ≤ infinite_place_bounds_1) (h_arg_4729 : infinite_place_bounds_1 * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * infinite_place_bounds_1 * real_measure_profile (μ / w) - Fintype.card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * t α (r α * μ) ≤
      (∑ α, r α) * infinite_place_bounds_1 * real_measure_profile (μ / w) + Fintype.card σ * B)
    (hn : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * infinite_place_bounds_1 + Fintype.card σ * B) {μ : ℝ} (hμ : 0 < μ) :
    (∑ α, r α) * infinite_place_bounds_1 * (real_measure_profile (μ / w) - real_measure_profile (vr * μ / w)) - Fintype.card σ * (2 * B + 100) ≤
      ∑ α, r α * (depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ)) := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp
  have degree_budget : 0 < j₀ := (h α₀).threshold_pos
  have h_lt_741 : 0 < vr := lt_of_lt_of_le one_pos (h α₀).logarithmic_bound_2
  have hr0 : ∀ α, 0 < r α := fun α => lt_of_lt_of_le (by norm_num) (h α).half_le_radius
  set S := ∑ α, r α with hS
  set N : ℝ := (Fintype.card σ : ℝ) with hN
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ => (hr0 α).le
  have lie_103 : 0 ≤ N := Nat.cast_nonneg _
  have hS2 : S ≤ 2 * N := by
    calc S = ∑ α, r α := rfl
      _ ≤ ∑ _α : σ, (2 : ℝ) := Finset.sum_le_sum fun α _ => (h α).r_le
      _ = 2 * N := by simp [hN, mul_comm]
  have h_mem_2526 : 0 ≤ S * infinite_place_bounds_1 := mul_nonneg hS0 h_ne_zero_697
  have h_loc_506 : S * infinite_place_bounds_1 * (12 * (j₀ / w)) ≤ 12 * S := by
    have : infinite_place_bounds_1 * (j₀ / w) ≤ 1 := by rw [← mul_div_assoc]; exact h_arg_4729
    nlinarith
  set μ' := max μ (2 * j₀) with hμ'
  have hper : ∀ α, r α * F α (r α * μ') - 10 * r α - r α * t α (r α * (vr * μ)) ≤
      r α * (depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ)) := by
    intro α
    have h_lt_1184 : 0 < r α * μ := mul_pos (hr0 α) hμ
    have hd : depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ) =
        max (F α (max (r α * μ) j₀) - t α (vr * (r α * μ))) 0 := by
      unfold depth
      exact mul_div_cancel_left₀ _ h_lt_1184.ne'
    rw [hd, show vr * (r α * μ) = r α * (vr * μ) by ring]
    have h1 : F α (r α * μ') ≤ F α (max (r α * μ) j₀) + 10 := by
      apply (h α).tail_almost_antitone _ _ (le_max_right _ _)
      apply max_le
      · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hr0 α).le
      · calc j₀ ≤ r α * (2 * j₀) := by nlinarith [(h α).half_le_radius]
          _ ≤ r α * μ' := mul_le_mul_of_nonneg_left (le_max_right _ _) (hr0 α).le
    have h2 := mul_le_mul_of_nonneg_left h1 (hr0 α).le
    calc r α * F α (r α * μ') - 10 * r α - r α * t α (r α * (vr * μ)) ≤
          r α * (F α (max (r α * μ) j₀) - t α (r α * (vr * μ))) := by linarith
      _ ≤ r α * max (F α (max (r α * μ) j₀) - t α (r α * (vr * μ))) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (hr0 α).le
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hper α
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have h_loc_6698 := hF μ' (le_max_right _ _)
  have hT : ∑ α, r α * t α (r α * (vr * μ)) ≤ S * infinite_place_bounds_1 * real_measure_profile (vr * μ / w) + N * B + 12 * S := by
    by_cases hc : 2 * j₀ ≤ vr * μ
    · have := ht (vr * μ) hc
      linarith
    · push_neg at hc
      have hsn : ∑ α, r α * t α (r α * (vr * μ)) ≤ ∑ α, r α * n α :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ((h α).le_of_maximal_lie_bound _) (hr0 α).le
      have hG := measure_profile_affine_lower_bound (div_pos (mul_pos h_lt_741 hμ) hw)
      have abv_100 : vr * μ / w ≤ 2 * j₀ / w := by gcongr
      have h7 : S * infinite_place_bounds_1 * (6 * (vr * μ / w)) ≤ 12 * S := by
        calc S * infinite_place_bounds_1 * (6 * (vr * μ / w)) ≤ S * infinite_place_bounds_1 * (6 * (2 * j₀ / w)) := by gcongr
          _ = S * infinite_place_bounds_1 * (12 * (j₀ / w)) := by ring
          _ ≤ 12 * S := h_loc_506
      have h_loc_9582 := mul_le_mul_of_nonneg_left hG h_mem_2526
      linarith
  have hG' : S * infinite_place_bounds_1 * real_measure_profile (μ / w) - 12 * S ≤ S * infinite_place_bounds_1 * real_measure_profile (μ' / w) := by
    by_cases nor_101 : 2 * j₀ ≤ μ
    · rw [hμ', max_eq_left nor_101]
      linarith
    · push_neg at nor_101
      rw [hμ', max_eq_right nor_101.le]
      have continuous_matrix_eq := measure_profile_affine_lower_bound (div_pos (mul_pos two_pos degree_budget) hw)
      have differential_eq := real_measure_profile_le_four_1 (div_pos hμ hw)
      have h_loc_9582 := mul_le_mul_of_nonneg_left continuous_matrix_eq h_mem_2526
      have h_loc_102 := mul_le_mul_of_nonneg_left differential_eq h_mem_2526
      have hlo_156 : S * infinite_place_bounds_1 * (6 * (2 * j₀ / w)) ≤ 12 * S := by
        calc S * infinite_place_bounds_1 * (6 * (2 * j₀ / w)) = S * infinite_place_bounds_1 * (12 * (j₀ / w)) := by ring
          _ ≤ 12 * S := h_loc_506
      linarith
  nlinarith

theorem integral_tail_weight_estimate (h : ∀ α, IntegralTailHypotheses (r α) (n α) (F α) (t α) m c M j₀ vr a top) (hw : 0 < w)
    (hm : 0 < m) (ha : a = m ^ 2 * w) (h_ne_zero_697 : 0 ≤ infinite_place_bounds_1) (h_arg_4729 : infinite_place_bounds_1 * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * infinite_place_bounds_1 * real_measure_profile (μ / w) - Fintype.card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * t α (r α * μ) ≤
      (∑ α, r α) * infinite_place_bounds_1 * real_measure_profile (μ / w) + Fintype.card σ * B)
    (hn : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * infinite_place_bounds_1 + Fintype.card σ * B) {P : ℝ} (hP : 0 < P) :
    (∑ α, r α) * infinite_place_bounds_1 * a * (prime_scale_1 (m ^ 2 / P) / m ^ 2 -
        prime_scale_1 (vr * m ^ 2 / P) / (vr * m ^ 2)) - Fintype.card σ * (2 * B + 100) * a / P ≤
      ∑ α, ∫ μ in Set.Ioc 0 (r α * a / P), depth (F α) (t α) j₀ vr μ / μ := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp
  have h_lt_741 : 0 < vr := lt_of_lt_of_le one_pos (h α₀).logarithmic_bound_2
  have hr0 : ∀ α, 0 < r α := fun α => lt_of_lt_of_le (by norm_num) (h α).half_le_radius
  have ha0 : 0 < a := by rw [ha]; positivity
  have analytic_polynomial_condition_of_special_linear : 0 < a / P := div_pos ha0 hP
  have hS0 : 0 ≤ ∑ α, r α := Finset.sum_nonneg fun α _ => (hr0 α).le
  have h_mem_2526 : 0 ≤ (∑ α, r α) * infinite_place_bounds_1 := mul_nonneg hS0 h_ne_zero_697
  have hsub : ∀ α, ∫ μ in Set.Ioc 0 (r α * a / P), depth (F α) (t α) j₀ vr μ / μ =
      ∫ ν in Set.Ioc 0 (a / P), r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := by
    intro α
    rw [← intervalIntegral.integral_of_le (div_pos (mul_pos (hr0 α) ha0) hP).le,
      ← intervalIntegral.integral_of_le analytic_polynomial_condition_of_special_linear.le]
    have key := intervalIntegral.integral_comp_mul_left (a := 0) (b := a / P)
      (f := fun μ => depth (F α) (t α) j₀ vr μ / μ) (hr0 α).ne'
    simp only [mul_zero, smul_eq_mul] at key
    rw [intervalIntegral.integral_const_mul, key, ← mul_assoc, mul_inv_cancel₀ (hr0 α).ne', one_mul,
      mul_div_assoc]
  have hgm : ∀ α, Measurable fun ν => r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := fun α =>
    measurable_const.mul (((measurable_depth_1 (h α).measurable_1 (h α).antitone_1 j₀ vr).comp
      (measurable_const.mul measurable_id)).div (measurable_const.mul measurable_id))
  have hgi : ∀ α, IntegrableOn (fun ν => r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)))
      (Set.Ioc 0 (a / P)) := by
    intro α
    refine integrable_on_bounded_interval (C := r α * m) (hgm α) fun ν hν => ?_
    have h_lt_1259 : 0 < r α * ν := mul_pos (hr0 α) hν.1
    obtain ⟨h0, h1⟩ := depth_nonneg_and_le (h α) h_lt_1259
    have tan_101 : 0 ≤ depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν) := div_nonneg h0 h_lt_1259.le
    have tangent_size_one_of_height_axioms : depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν) ≤ m := by
      rw [div_le_iff₀ h_lt_1259]
      exact le_trans h1 (min_le_left _ _)
    rw [abs_of_nonneg (mul_nonneg (hr0 α).le tan_101)]
    exact mul_le_mul_of_nonneg_left tangent_size_one_of_height_axioms (hr0 α).le
  have integral_extension_eq : ∀ (k : ℝ), 0 < k → ∀ ν ∈ Set.Ioc 0 (a / P), |real_measure_profile (k * ν / w)| ≤ 4 := by
    intro k hk ν hν
    have hpos : 0 < k * ν / w := div_pos (mul_pos hk hν.1) hw
    rw [abs_of_nonneg (real_measure_profile_nonneg_1 hpos)]
    exact real_measure_profile_le_four_1 hpos
  have h_ne_zero_631 : ∀ (k : ℝ), 0 < k → IntervalIntegrable (fun ν => real_measure_profile (k * ν / w)) volume 0 (a / P) :=
    fun k hk => (intervalIntegrable_iff_integrableOn_Ioc_of_le analytic_polynomial_condition_of_special_linear.le).2
      (integrable_on_bounded_interval (measurable_real_measure_profile.comp
        ((measurable_const.mul measurable_id).div_const w)) (integral_extension_eq k hk))
  set L : ℝ → ℝ := fun ν => (∑ α, r α) * infinite_place_bounds_1 * (real_measure_profile (1 * ν / w) - real_measure_profile (vr * ν / w)) -
    Fintype.card σ * (2 * B + 100) with hL
  have h_loc_11844 : IntervalIntegrable L volume 0 (a / P) :=
    (((h_ne_zero_631 1 one_pos).sub (h_ne_zero_631 vr h_lt_741)).const_mul _).sub intervalIntegrable_const
  have h_loc_2390 : ∫ ν in (0 : ℝ)..(a / P), L ν = (∑ α, r α) * infinite_place_bounds_1 * (w * prime_scale_1 (a / P / w) -
      (w / vr) * prime_scale_1 (a / P / (w / vr))) - Fintype.card σ * (2 * B + 100) * (a / P) := by
    have e1 : ∀ ν : ℝ, 1 * ν / w = ν / w := fun ν => by ring
    have e2 : ∀ ν : ℝ, vr * ν / w = ν / (w / vr) := fun ν => by field_simp
    rw [hL, intervalIntegral.integral_sub (((h_ne_zero_631 1 one_pos).sub (h_ne_zero_631 vr h_lt_741)).const_mul _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (h_ne_zero_631 1 one_pos) (h_ne_zero_631 vr h_lt_741), intervalIntegral.integral_const]
    simp only [e1, e2, integral_scaled_measure_profile hw, integral_scaled_measure_profile (div_pos hw h_lt_741),
      sub_zero, smul_eq_mul]
    ring
  have hmono : ∫ ν in Set.Ioc 0 (a / P), L ν ≤
      ∫ ν in Set.Ioc 0 (a / P), ∑ α, r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := by
    refine setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le analytic_polynomial_condition_of_special_linear.le).1 h_loc_11844)
      (integrable_finset_sum _ fun α _ => hgi α) measurableSet_Ioc fun ν hν => ?_
    have := integral_tail_family_bound h hw h_ne_zero_697 h_arg_4729 hB hF ht hn hν.1
    simpa [hL] using this
  rw [← intervalIntegral.integral_of_le analytic_polynomial_condition_of_special_linear.le, h_loc_2390, integral_finset_sum _ fun α _ => hgi α] at hmono
  rw [Finset.sum_congr rfl fun α _ => hsub α]
  have spe_100 : a / P / w = m ^ 2 / P := by rw [ha]; field_simp
  have finite_prime_condition_of_max_valuation_diff : a / P / (w / vr) = vr * m ^ 2 / P := by rw [ha]; field_simp
  rw [spe_100, finite_prime_condition_of_max_valuation_diff] at hmono
  have integral_polynomial_hypothesis_of_aux_conditions : (∑ α, r α) * infinite_place_bounds_1 * a * (prime_scale_1 (m ^ 2 / P) / m ^ 2 -
        prime_scale_1 (vr * m ^ 2 / P) / (vr * m ^ 2)) - Fintype.card σ * (2 * B + 100) * a / P =
      (∑ α, r α) * infinite_place_bounds_1 * (w * prime_scale_1 (m ^ 2 / P) -
        (w / vr) * prime_scale_1 (vr * m ^ 2 / P)) - Fintype.card σ * (2 * B + 100) * (a / P) := by
    rw [ha]; field_simp
  rw [integral_polynomial_hypothesis_of_aux_conditions]
  exact hmono

end com_125
