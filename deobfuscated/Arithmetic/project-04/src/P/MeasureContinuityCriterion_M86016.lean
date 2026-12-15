import P.ModelLiftingPrinciples_M40020

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w_arith.PolynomialLinearAlgebra_1.Order

private lemma continuous_on_etale_solution_det {w : ℂ → ℝ} {s : Set ℂ} (hw : ContDiffOn ℝ 2 w s) (hs : IsOpen s) :
    ContinuousOn (etale_solution_det w) s := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ w) s := hw.fderiv_of_isOpen hs (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ w)) s := h1.continuousOn_fderiv_of_isOpen hs le_rfl
  exact ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const)

private lemma weighted_window_nonneg (g : ℂ → ℝ) (β : Option ℂ) (r : ℝ) :
    0 ≤ window_bound_of_iterated_jump (fun t v => √(g t) * ‖v‖) β r :=
  intervalIntegral.integral_nonneg (by positivity) fun _ _ => by positivity

private lemma exists_uniform_separation_radius (S : Finset ℂ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ b ∈ S, ∀ b' ∈ S, b' ≠ b → 2 * η < ‖b' - b‖ := by
  have h : ∀ᶠ r in 𝓝 (0 : ℝ), r ≤ 1 ∧ ∀ b ∈ S, ∀ b' ∈ S, b' ≠ b → 2 * r < ‖b' - b‖ := by
    refine Eventually.and (Iic_mem_nhds one_pos : ∀ᶠ r in 𝓝 (0 : ℝ), r ≤ 1) ?_
    rw [Filter.eventually_all_finset]
    intro b _
    rw [Filter.eventually_all_finset]
    intro b' _
    by_cases hb : b' = b
    · exact Eventually.of_forall fun _ h => absurd hb h
    · have hd : 0 < ‖b' - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
      filter_upwards [Iio_mem_nhds (half_pos hd)] with r hr _
      have hr' : r < ‖b' - b‖ / 2 := hr
      linarith
  have h' : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 ∧ ∀ b ∈ S, ∀ b' ∈ S, b' ≠ b → 2 * r < ‖b' - b‖ :=
    nhdsWithin_le_nhds h
  obtain ⟨η, ⟨h1, h2⟩, h3⟩ := (h'.and self_mem_nhdsWithin).exists
  exact ⟨η, h3, h1, h2⟩

theorem measure_continuity_criterion : degree_condition_1 := by
  intro h_arg_10657 h_arg_11794 h_loc_18763 S w a m δ K hw ha h_loc_17973 hm
  have hSo : IsOpen ((↑S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  obtain ⟨hint, h_loc_18941⟩ := h_arg_11794 S w δ hw
  have h_loc_23120 : ∀ t ∉ S, 0 ≤ etale_solution_det w t := hw.2.1
  have hcont : ContinuousOn (etale_solution_det w) (↑S)ᶜ := continuous_on_etale_solution_det hw.1 hSo
  obtain ⟨η, hη, h_le_3447, hsep⟩ := exists_uniform_separation_radius S
  have hR : 0 < ∑ b ∈ S, ‖b‖ + 2 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : 0 < (S.insertNone.card : ℝ) * |K| + 1 := by positivity
  obtain ⟨ε', hε', h_arg_5342⟩ : ∃ ε', 0 < ε' ∧ ((S.insertNone.card : ℝ) * |K| + 1) * ε' = ε :=
    ⟨ε / ((S.insertNone.card : ℝ) * |K| + 1), div_pos hε hc, mul_div_cancel₀ ε hc.ne'⟩
  let ρ : Option ℂ → ℝ := fun β => β.elim (∑ b ∈ S, ‖b‖ + 2)⁻¹ fun _ => η
  have hρ : ∀ β, 0 < ρ β := fun β => by cases β <;> simp [ρ, hη, hR]
  have h_loc_19714 : ∀ β, ∃ r, 0 < r ∧ r < ρ β ∧ window_bound_of_iterated_jump (fun t v => √(etale_solution_det w t) * ‖v‖) β r ≤ ε' ∧
      (β ∈ S.insertNone →
        |window_bound_of_iterated_jump (fun t => a t) β r - m β| ≤ K * window_bound_of_iterated_jump (fun t v => √(etale_solution_det w t) * ‖v‖) β r) := by
    intro β
    have exi_115 : ∀ᶠ r in 𝓝[>] (0 : ℝ), (0 < r ∧ r < ρ β) ∧ (β ∈ S.insertNone →
        |window_bound_of_iterated_jump (fun t => a t) β r - m β| ≤ K * window_bound_of_iterated_jump (fun t v => √(etale_solution_det w t) * ‖v‖) β r) := by
      refine Eventually.and (Ioo_mem_nhdsGT (hρ β)) ?_
      by_cases hβ : β ∈ S.insertNone
      · exact (hm β hβ).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => absurd h hβ
    obtain ⟨r, ⟨⟨h0, h1⟩, h3⟩, h2⟩ :=
      (exi_115.and_frequently (h_loc_18763 S (etale_solution_det w) β ε' hcont h_loc_23120 hint hε')).exists
    exact ⟨r, h0, h1, h2, h3⟩
  choose r hr0 h_lt_894 h_arg_349 hrm using h_loc_19714
  have h_loc_24468 : ∀ b ∈ S, ‖b‖ + r (some b) < (r none)⁻¹ ∧
      ∀ b' ∈ S, b' ≠ b → r (some b) + r (some b') < ‖b' - b‖ := by
    intro b hb
    have computability_principle_3 : r (some b) < η := h_lt_894 (some b)
    refine ⟨?_, fun b' hb' eva_108 => ?_⟩
    · have hn : r none < (∑ b ∈ S, ‖b‖ + 2)⁻¹ := h_lt_894 none
      have hn' : ∑ b ∈ S, ‖b‖ + 2 < (r none)⁻¹ := (lt_inv_comm₀ (hr0 none) hR).1 hn
      have hb' : ‖b‖ ≤ ∑ b ∈ S, ‖b‖ := Finset.single_le_sum (f := fun x => ‖x‖) (fun _ _ => norm_nonneg _) hb
      linarith
    · have h_loc_20610 : r (some b') < η := h_lt_894 (some b')
      have := hsep b hb b' hb' eva_108
      linarith
  obtain ⟨h_loc_19787, h_loc_11381⟩ := h_arg_10657 S a r ha hr0 h_loc_24468
  have hUS : ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b) ⊆ (↑S)ᶜ := fun t ht polynomial_criterion_of_level_bounds =>
    ht.2 (mem_iUnion₂.2 ⟨t, polynomial_criterion_of_level_bounds, mem_ball_self (hr0 _)⟩)
  have h_loc_6669 : MeasurableSet (ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) :=
    measurableSet_ball.diff (Finset.measurableSet_biUnion S fun _ _ => measurableSet_ball)
  have hsum : |∑ β ∈ S.insertNone, window_bound_of_iterated_jump (fun t => a t) β (r β)| ≤ 2 * δ := by
    have h1 : |∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), form_component a t| ≤
        ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), |form_component a t| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (form_component a)
    have h2 : ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), 2 * Real.pi * |form_component a t| ≤
        ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), etale_solution_det w t :=
      setIntegral_mono_on (h_loc_19787.abs.const_mul _) (hint.mono_set hUS) h_loc_6669
        fun t ht => h_loc_17973 t (hUS ht)
    have h3 : ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), etale_solution_det w t ≤
        ∫ t in (↑S)ᶜ, etale_solution_det w t :=
      setIntegral_mono_set hint ((ae_restrict_iff' hSo.measurableSet).2
        (Eventually.of_forall h_loc_23120)) hUS.eventuallyLE
    rw [integral_const_mul] at h2
    rw [h_loc_11381, abs_neg] at h1
    have hpi := Real.pi_pos
    nlinarith
  have h_loc_5629 : ∀ β ∈ S.insertNone, |m β - window_bound_of_iterated_jump (fun t => a t) β (r β)| ≤ |K| * ε' := by
    intro β hβ
    have h0 := weighted_window_nonneg (etale_solution_det w) β (r β)
    rw [abs_sub_comm]
    calc _ ≤ K * window_bound_of_iterated_jump (fun t v => √(etale_solution_det w t) * ‖v‖) β (r β) := hrm β hβ
      _ ≤ |K| * window_bound_of_iterated_jump (fun t v => √(etale_solution_det w t) * ‖v‖) β (r β) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) h0
      _ ≤ |K| * ε' := mul_le_mul_of_nonneg_left (h_arg_349 β) (abs_nonneg K)
  have hdiff : |∑ β ∈ S.insertNone, m β - ∑ β ∈ S.insertNone, window_bound_of_iterated_jump (fun t => a t) β (r β)| ≤
      S.insertNone.card * (|K| * ε') := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ β ∈ S.insertNone, |m β - window_bound_of_iterated_jump (fun t => a t) β (r β)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _β ∈ S.insertNone, |K| * ε' := Finset.sum_le_sum h_loc_5629
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsub := abs_sub_abs_le_abs_sub (∑ β ∈ S.insertNone, m β)
    (∑ β ∈ S.insertNone, window_bound_of_iterated_jump (fun t => a t) β (r β))
  have h_loc_19339 : 0 ≤ |K| * ε' := by positivity
  nlinarith

end w_arith.PolynomialLinearAlgebra_1.Order
