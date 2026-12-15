import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace w_arith.Hyperbolic_1

private lemma second_form_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    mem_weight_subgroup_of_block_diagonal (f + g) y v = mem_weight_subgroup_of_block_diagonal f y v + mem_weight_subgroup_of_block_diagonal g y v := by
  have h1 : fderiv ℝ (f + g) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hfz h_ne_zero_105
    exact fderiv_add (hfz.differentiableAt (by norm_num)) (h_ne_zero_105.differentiableAt (by norm_num))
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold mem_weight_subgroup_of_block_diagonal
  rw [h1.fderiv_eq, fderiv_add hf1 hg1]
  simp only [add_apply]
  ring

private lemma analytic_sublevel_of_compact_exhaustion (hL : matrix_analyticity_hypothesis) {n : ℕ} {Ω : Set (Space_1 n)} {ρ : Space_1 n → ℝ}
    (h_mem_2487 : IsOpen Ω) (hρ : ContDiffOn ℝ ∞ ρ Ω) (h_loc_1296 : ∀ y ∈ Ω, ∀ v, 0 ≤ mem_weight_subgroup_of_block_diagonal ρ y v)
    (h_loc_9134 : ∀ a, IsCompact {y ∈ Ω | ρ y ≤ a}) (c : ℝ) : domain_condition {y ∈ Ω | ρ y < c} := by
  set χ : ℝ → ℝ := fun t => (c - t)⁻¹
  have hderiv : ∀ t, t ≠ c → HasDerivAt χ (-(-1) / (c - t) ^ 2) t := fun t ht =>
    ((hasDerivAt_id t).const_sub c).inv (sub_ne_zero.2 (Ne.symm ht))
  have h_loc_13279 : ∀ t, t < c → 0 ≤ deriv χ t ∧ 0 ≤ deriv (deriv χ) t := by
    intro t ht
    have hct : 0 < c - t := sub_pos.2 ht
    refine ⟨?_, ?_⟩
    · rw [(hderiv t ht.ne).deriv]
      positivity
    · have heq : deriv χ =ᶠ[𝓝 t] fun s => ((c - s) ^ 2)⁻¹ := by
        filter_upwards [eventually_ne_nhds ht.ne] with s hs
        rw [(hderiv s hs).deriv]
        ring
      have hd : HasDerivAt (fun s => ((c - s) ^ 2)⁻¹)
          (-(2 * (c - t) ^ (2 - 1) * (-1)) / ((c - t) ^ 2) ^ 2) t :=
        (((hasDerivAt_id t).const_sub c).pow 2).inv (pow_ne_zero 2 hct.ne')
      rw [heq.deriv_eq, hd.deriv]
      have : 0 ≤ 2 * (c - t) ^ (2 - 1) := by positivity
      have : 0 ≤ ((c - t) ^ 2) ^ 2 := by positivity
      apply div_nonneg _ this
      linarith
  refine ⟨hρ.continuousOn.isOpen_inter_preimage h_mem_2487 isOpen_Iio, fun y => χ (ρ y), ?_, ?_, ?_⟩
  · refine ((contDiffOn_const.sub (hρ.mono (sep_subset _ _))).inv ?_)
    intro y hy
    exact sub_ne_zero.2 (Ne.symm hy.2.ne)
  · intro y hy v
    have h_mem_134 : ContDiffAt ℝ 2 ρ y :=
      (hρ.contDiffAt (h_mem_2487.mem_nhds hy.1)).of_le (by simp)
    have h_loc_5658 : ContDiffAt ℝ 2 χ (ρ y) :=
      (contDiffAt_const.sub contDiffAt_id).inv (sub_ne_zero.2 (Ne.symm hy.2.ne))
    have key := hL.2.2.1 (Space_1 n) χ ρ y v h_mem_134 h_loc_5658
    change 0 ≤ mem_weight_subgroup_of_block_diagonal (χ ∘ ρ) y v
    rw [key]
    obtain ⟨h1, h2⟩ := h_loc_13279 (ρ y) hy.2
    have := h_loc_1296 y hy.1 v
    positivity
  · intro a
    rcases le_or_gt a 0 with ha | ha
    · convert isCompact_empty
      ext y
      exact ⟨fun hy => absurd hy.2 (not_le.2 (lt_of_le_of_lt ha (inv_pos.2 (sub_pos.2 hy.1.2)))),
        fun hy => hy.elim⟩
    · convert h_loc_9134 (c - a⁻¹) using 1
      ext y
      constructor
      · rintro ⟨⟨hy, hyc⟩, hya⟩
        refine ⟨hy, ?_⟩
        have := (inv_le_comm₀ (sub_pos.2 hyc) ha).1 hya
        linarith
      · rintro ⟨hy, hya⟩
        have hia : 0 < a⁻¹ := inv_pos.2 ha
        have hyc : ρ y < c := by linarith
        refine ⟨⟨hy, hyc⟩, ?_⟩
        exact (inv_le_comm₀ (sub_pos.2 hyc) ha).2 (by linarith)

private lemma scaled_weight_le_of_closed_ball {n : ℕ} {ρ w : Space_1 n → ℝ} {s B : ℝ} {y : Space_1 n} (hρ : LipschitzCutoff ρ)
    (hs : 0 < s) (hB : 0 ≤ B) (hw : ∀ z ∈ closedBall y s, w z ≤ B) : scaled_weight_operator ρ s w y ≤ B := by
  unfold scaled_weight_operator
  by_cases hint : Integrable (fun ζ => ρ ζ * w (y + s • ζ))
  · have h_integrable_55 : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hρ.2.2.2.1]; norm_num)
    calc ∫ ζ, ρ ζ * w (y + s • ζ) ≤ ∫ ζ, ρ ζ * B := by
          refine integral_mono hint (h_integrable_55.mul_const B) (fun ζ => ?_)
          by_cases hζ : ρ ζ = 0
          · simp [hζ]
          · have hmem : ζ ∈ ball (0 : Space_1 n) 1 := hρ.2.2.1 (subset_tsupport _ hζ)
            rw [mem_ball_zero_iff] at hmem
            have hz : y + s • ζ ∈ closedBall y s := by
              rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
              exact mul_le_of_le_one_right hs.le hmem.le
            exact mul_le_mul_of_nonneg_left (hw _ hz) (hρ.2.1 ζ)
      _ = B := by rw [integral_mul_const, hρ.2.2.2.1, one_mul]
  · rw [integral_undef hint]
    exact hB

private lemma analytic_estimate_of_finite_measure (hH : analytic_map_measure_condition) {n : ℕ} {Ω : Set (Space_1 n)}
    {g : Space_1 n → ℂ} {φ : Space_1 n → ℝ} {W : ℕ → Space_1 n → ℝ} {U : ℕ → Set (Space_1 n)} {h : ℕ → Space_1 n → ℂ}
    {M : ENNReal} (hM : M ≠ ⊤) (hg : ContinuousOn g Ω) (hφ : ContinuousOn φ Ω) (hU : ∀ k, IsOpen (U k))
    (hh : ∀ k, DifferentiableOn ℂ (h k) (U k))
    (hest : ∀ k, paired_integrals_eq_diagonal (U k) (fun y => ‖g y - h k y‖ ^ 2) (φ + W k) ≤ M)
    (hloc : ∀ y ∈ Ω, ∃ r > 0, closedBall y r ⊆ Ω ∧ ∃ B, ∀ᶠ k in atTop, ball y r ⊆ U k ∧ ∀ z ∈ ball y r, W k z ≤ B) :
    ∀ y ∈ Ω, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (h k) (ball y s) ∧ ∀ z ∈ ball y s, ‖h k z‖ ≤ b := by
  intro y hy
  obtain ⟨r, hr, hsub, B, exi_115⟩ := hloc y hy
  obtain ⟨ConjugatePeriodLattice, h_mem_990⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn (hg.mono hsub)
  obtain ⟨h_loc_20448, h_loc_22825⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn (hφ.mono hsub)
  set V : ENNReal := volume (ball (0 : Space_1 n) (r / 2)) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ (by linarith)).ne'
  have h_ne_131 : V ≠ ⊤ := measure_ball_lt_top.ne
  set c₁ : ENNReal := ENNReal.ofReal (2 * ConjugatePeriodLattice ^ 2)
  set c₂ : ENNReal := ENNReal.ofReal (2 * Real.exp (h_loc_20448 + B))
  set A : ENNReal := c₁ * volume (ball y r) + c₂ * M with hA
  have h_loc_14065 : A ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM⟩
  refine ⟨r / 2, by linarith, Real.sqrt (A.toReal / V.toReal), ?_⟩
  filter_upwards [exi_115] with k ⟨hball, h_loc_4403⟩
  have h_loc_2946 : ball y (r / 2) ⊆ U k := (ball_subset_ball (by linarith)).trans hball
  refine ⟨(hh k).mono h_loc_2946, fun z hz => ?_⟩
  have h_subset_60 : ball z (r / 2) ⊆ ball y r := by
    refine ball_subset_ball' ?_
    have := mem_ball.1 hz
    linarith
  have h_loc_21451 := ((hH n (U k) (hU k)).1 (h k) (hh k)).2 z (r / 2) (by linarith) (h_subset_60.trans hball)
  rw [Measure.addHaar_ball_center] at h_loc_21451
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ x ∈ ball y r, ENNReal.ofReal (‖h k x‖ ^ 2) ≤
      c₁ + c₂ * ENNReal.ofReal (‖g x - h k x‖ ^ 2 * Real.exp (-(φ + W k) x)) := by
    intro x hx
    have hxc : x ∈ closedBall y r := ball_subset_closedBall hx
    have hgx : ‖g x‖ ≤ ConjugatePeriodLattice := h_mem_990 x hxc
    have h_loc_20884 : φ x ≤ h_loc_20448 := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h_loc_22825 x hxc)
    have hWx : W k x ≤ B := h_loc_4403 x hx
    set d := ‖g x - h k x‖ ^ 2 with hd
    have has_matrix_derivative_at_ratio : 0 ≤ d := by positivity
    have hsq : ‖h k x‖ ^ 2 ≤ 2 * ConjugatePeriodLattice ^ 2 + 2 * d := by
      have h1 : ‖h k x‖ ≤ ‖g x‖ + ‖g x - h k x‖ := by
        have := norm_sub_le (g x) (g x - h k x)
        simpa using this
      have h2 : 0 ≤ ‖g x‖ := norm_nonneg _
      have e1 : ‖h k x‖ ^ 2 ≤ (‖g x‖ + ‖g x - h k x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have e2 : ‖g x‖ ^ 2 ≤ ConjugatePeriodLattice ^ 2 := pow_le_pow_left₀ h2 hgx 2
      have spe_100 : (‖g x‖ + ‖g x - h k x‖) ^ 2 ≤ 2 * ‖g x‖ ^ 2 + 2 * ‖g x - h k x‖ ^ 2 := by
        nlinarith [sq_nonneg (‖g x‖ - ‖g x - h k x‖)]
      rw [hd]
      linarith
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : d ≤ Real.exp (h_loc_20448 + B) * (d * Real.exp (-(φ + W k) x)) := by
      have he : 1 ≤ Real.exp (h_loc_20448 + B) * Real.exp (-(φ + W k) x) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        simp only [Pi.add_apply]
        linarith
      nlinarith
    calc ENNReal.ofReal (‖h k x‖ ^ 2)
        ≤ ENNReal.ofReal (2 * ConjugatePeriodLattice ^ 2 + 2 * Real.exp (h_loc_20448 + B) * (d * Real.exp (-(φ + W k) x))) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith
      _ = c₁ + c₂ * ENNReal.ofReal (d * Real.exp (-(φ + W k) x)) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := 2 * Real.exp (h_loc_20448 + B)) (by positivity)]
  have hint : ∫⁻ x in ball z (r / 2), ENNReal.ofReal (‖h k x‖ ^ 2) ≤ A := by
    calc ∫⁻ x in ball z (r / 2), ENNReal.ofReal (‖h k x‖ ^ 2)
        ≤ ∫⁻ x in ball y r, ENNReal.ofReal (‖h k x‖ ^ 2) := lintegral_mono_set h_subset_60
      _ ≤ ∫⁻ x in ball y r, (c₁ + c₂ * ENNReal.ofReal (‖g x - h k x‖ ^ 2 * Real.exp (-(φ + W k) x))) :=
          setLIntegral_mono' measurableSet_ball exists_ad_nilpotent_eigenvector_of_row_pairings
      _ = c₁ * volume (ball y r) +
            c₂ * ∫⁻ x in ball y r, ENNReal.ofReal (‖g x - h k x‖ ^ 2 * Real.exp (-(φ + W k) x)) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ A := by
          rw [hA]
          gcongr
          exact (lintegral_mono_set hball).trans (hest k)
  have hle : ENNReal.ofReal (‖h k z‖ ^ 2) ≤ A / V :=
    (ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inl h_ne_131)).2 (h_loc_21451.trans hint)
  have h_loc_17422 : ‖h k z‖ ^ 2 ≤ A.toReal / V.toReal := by
    rw [← ENNReal.toReal_div]
    exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.div_ne_top h_loc_14065 hV0)).1 hle
  calc ‖h k z‖ = Real.sqrt (‖h k z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (A.toReal / V.toReal) := Real.sqrt_le_sqrt h_loc_17422

theorem differential_continuity_condition_37 : compatibility_hypothesis_3 := by
  intro hL hH hS hW n Ω g F φ w h_mem_2487 hw hD
  obtain ⟨h_loc_11373, ρ, hρ, h_le_5360, h_loc_19504⟩ := h_mem_2487
  obtain ⟨⟨b, hb⟩, h_loc_22687⟩ := hS n
  have h_loc_10887 := h_loc_22687 Ω w b h_loc_11373 hw hb
  by_cases hM : paired_integrals_eq_diagonal Ω F (w + φ) = ⊤
  · exact ⟨0, differentiableOn_const 0, by rw [hM, ENNReal.mul_top two_ne_zero]; exact le_top⟩
  obtain ⟨hgs, h_surj_15, hFc, h_loc_2838⟩ := hD
  have h_cont_22 : ContinuousOn ρ Ω := hρ.continuousOn
  have hopen : ∀ c : ℝ, IsOpen {y ∈ Ω | ρ y < c} := fun c => h_cont_22.isOpen_inter_preimage h_loc_11373 isOpen_Iio
  have hδ : ∀ k : ℕ, ∃ δ > 0, cthickening δ {y ∈ Ω | ρ y ≤ k + 1} ⊆ Ω := fun k =>
    (h_loc_19504 _).exists_cthickening_subset_open h_loc_11373 (sep_subset _ _)
  choose δ h_lt_109 h_loc_25064 using hδ
  set s : ℕ → ℝ := fun k => min (δ k) (1 / ((k : ℝ) + 1)) with h_arg_4937
  have h_lt_710 : ∀ k, 0 < s k := fun k => lt_min (h_lt_109 k) (by positivity)
  have hs0 : Tendsto s atTop (𝓝 0) :=
    squeeze_zero (fun k => (h_lt_710 k).le) (fun k => min_le_right _ _) tendsto_one_div_add_atTop_nhds_zero_nat
  have h_loc_7982 : ∀ k : ℕ, ∀ y ∈ Ω, ρ y < k + 1 → closedBall y (s k) ⊆ Ω := fun k y hy h_mem_134 =>
    ((closedBall_subset_cthickening (show y ∈ {y ∈ Ω | ρ y ≤ (k : ℝ) + 1} from ⟨hy, h_mem_134.le⟩) _).trans (cthickening_mono (min_le_left _ _) _)).trans (h_loc_25064 k)
  set W : ℕ → Space_1 n → ℝ := fun k => scaled_weight_operator b (s k) w with h_arg_5154
  have h_loc_2350 : ∀ (k : ℕ) (y : Space_1 n), y ∈ Ω → ρ y < k + 1 →
      ContDiffAt ℝ ∞ (W k) y ∧ w y ≤ W k y ∧ ∀ v, 0 ≤ mem_weight_subgroup_of_block_diagonal (W k) y v := fun k y hy h_mem_134 =>
    h_loc_10887.2 (s k) (h_lt_710 k) y (h_loc_7982 k y hy h_mem_134)
  have step : ∀ k : ℕ, ∃ h : Space_1 n → ℂ, DifferentiableOn ℂ h (interior {y ∈ Ω | ρ y ≤ k}) ∧
      paired_integrals_eq_diagonal (interior {y ∈ Ω | ρ y ≤ k}) (fun y => ‖g y - h y‖ ^ 2) (φ + W k) ≤ 2 * paired_integrals_eq_diagonal Ω F (w + φ) := by
    intro k
    have hsub : {y ∈ Ω | ρ y < k + 1} ⊆ Ω := sep_subset _ _
    have hdom : valuation_compatible_subalgebra {y ∈ Ω | ρ y < k + 1} g F (φ + W k) := by
      refine ⟨hgs.mono hsub, (h_surj_15.mono hsub).add fun y hy => (h_loc_2350 k y hy.1 hy.2).1.contDiffWithinAt,
        hFc.mono hsub, fun y hy => ⟨(h_loc_2838 y hy.1).1, fun v => ?_⟩⟩
      have h_loc_4094 : ContDiffAt ℝ 2 φ y := (h_surj_15.contDiffAt (h_loc_11373.mem_nhds hy.1)).of_le (by simp)
      have h_loc_10029 : ContDiffAt ℝ 2 (W k) y := (h_loc_2350 k y hy.1 hy.2).1.of_le (by simp)
      rw [second_form_add h_loc_4094 h_loc_10029]
      have h1 := (h_loc_2838 y hy.1).2 v
      have h2 := (h_loc_2350 k y hy.1 hy.2).2.2 v
      exact ⟨by linarith [h1.1], h1.2.trans (mul_le_mul_of_nonneg_left (by linarith) (h_loc_2838 y hy.1).1)⟩
    obtain ⟨h, hd, he⟩ := hW n {y ∈ Ω | ρ y < k + 1} {y ∈ Ω | ρ y ≤ k} g F (φ + W k)
      (analytic_sublevel_of_compact_exhaustion hL h_loc_11373 hρ h_le_5360 h_loc_19504 _) (h_loc_19504 _) (fun y hy => ⟨hy.1, by linarith [hy.2]⟩) hdom
    refine ⟨h, hd, he.trans ?_⟩
    gcongr
    calc paired_integrals_eq_diagonal {y ∈ Ω | ρ y < k + 1} F (φ + W k) ≤ paired_integrals_eq_diagonal {y ∈ Ω | ρ y < k + 1} F (w + φ) := by
          refine setLIntegral_mono' (hopen _).measurableSet fun y hy => ENNReal.ofReal_le_ofReal ?_
          have := (h_loc_2350 k y hy.1 hy.2).2.1
          simp only [Pi.add_apply]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (h_loc_2838 y hy.1).1
      _ ≤ paired_integrals_eq_diagonal Ω F (w + φ) := lintegral_mono_set hsub
  choose h h_loc_23680 hest using step
  have h_loc_11555 : ∀ k : ℕ, {y ∈ Ω | ρ y < k} ⊆ interior {y ∈ Ω | ρ y ≤ k} := fun k =>
    interior_maximal (fun y hy => ⟨hy.1, hy.2.le⟩) (hopen _)
  have hloc : ∀ y ∈ Ω, ∃ r > 0, closedBall y r ⊆ Ω ∧ ∃ B, ∀ᶠ k : ℕ in atTop,
      ball y r ⊆ interior {y ∈ Ω | ρ y ≤ k} ∧ ∀ z ∈ ball y r, W k z ≤ B := by
    intro y hy
    obtain ⟨r, hr, h_loc_9263⟩ := nhds_basis_closedBall.mem_iff.1 (h_loc_11373.mem_nhds hy)
    have h_loc_2946 : closedBall y (r / 2) ⊆ closedBall y r := closedBall_subset_closedBall (half_le_self hr.le)
    refine ⟨r / 2, half_pos hr, h_loc_2946.trans h_loc_9263, ?_⟩
    have hK : IsCompact (closedBall y r) := isCompact_closedBall y r
    obtain ⟨map_mem_valuation_subring_of_integrality, h_mem_1474⟩ := (hw.1.1.mono h_loc_9263).bddAbove_of_isCompact hK
    obtain ⟨convergent_power_series, h_arg_3671⟩ := hK.bddAbove_image (h_cont_22.mono h_loc_9263)
    refine ⟨max map_mem_valuation_subring_of_integrality 0, ?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop convergent_power_series,
      hs0.eventually (gt_mem_nhds (half_pos hr))] with k val_151 valuation_condition_of_analytic_hypotheses
    refine ⟨fun z hz => h_loc_11555 k ?_, fun z hz => ?_⟩
    · have hlo_158 : z ∈ closedBall y r := h_loc_2946 (ball_subset_closedBall hz)
      exact ⟨h_loc_9263 hlo_158, (h_arg_3671 (mem_image_of_mem ρ hlo_158)).trans_lt val_151⟩
    · refine scaled_weight_le_of_closed_ball hb (h_lt_710 k) (le_max_right _ _) fun x hx => ?_
      have hxK : x ∈ closedBall y r := by
        rw [mem_closedBall] at hx ⊢
        rw [mem_ball] at hz
        linarith [dist_triangle x z y]
      exact (h_mem_1474 (mem_image_of_mem w hxK)).trans (le_max_left _ _)
  have noe_100 := analytic_estimate_of_finite_measure hH (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hM) hgs.continuousOn h_surj_15.continuousOn
    (fun k => isOpen_interior) h_loc_23680 hest hloc
  obtain ⟨H, σ, hσ, h_loc_20960, hconv⟩ := (hH n Ω h_loc_11373).2 h noe_100
  refine ⟨H, h_loc_20960, ?_⟩
  set G : ℕ → Space_1 n → ℝ≥0∞ := fun k => {y ∈ Ω | ρ y < k}.indicator
    fun y => ENNReal.ofReal (‖g y - h k y‖ ^ 2 * Real.exp (-(φ y + W k y))) with h_arg_8043
  have h_measurable_38 : ∀ k, AEMeasurable (G (σ k)) (volume.restrict Ω) := by
    intro k
    refine ((aemeasurable_indicator_iff (hopen _).measurableSet).2 ?_).mono_measure Measure.restrict_le_self
    refine ContinuousOn.aemeasurable (ENNReal.continuous_ofReal.comp_continuousOn ?_) (hopen _).measurableSet
    have h_cont_42 : ContinuousOn (W (σ k)) {y ∈ Ω | ρ y < (σ k : ℕ)} := fun y hy =>
      (h_loc_2350 (σ k) y hy.1 (by linarith [hy.2])).1.continuousAt.continuousWithinAt
    exact (((hgs.continuousOn.mono (sep_subset _ _)).sub ((h_loc_23680 (σ k)).continuousOn.mono (h_loc_11555 _))).norm.pow 2).mul
      (Real.continuous_exp.comp_continuousOn ((h_surj_15.continuousOn.mono (sep_subset _ _)).add h_cont_42).neg)
  have hlim : ∀ y ∈ Ω, Tendsto (fun k => G (σ k) y) atTop
      (𝓝 (ENNReal.ofReal (‖g y - H y‖ ^ 2 * Real.exp (-(w + φ) y)))) := by
    intro y hy
    have h_loc_20095 : Tendsto (fun k => ((σ k : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop
    have exi_115 : (fun k => ENNReal.ofReal (‖g y - h (σ k) y‖ ^ 2 * Real.exp (-(φ y + W (σ k) y))))
        =ᶠ[atTop] fun k => G (σ k) y := by
      filter_upwards [h_loc_20095.eventually_gt_atTop (ρ y)] with k hk
      exact (indicator_of_mem (show y ∈ {y ∈ Ω | ρ y < (σ k : ℕ)} from ⟨hy, hk⟩)
        (fun y => ENNReal.ofReal (‖g y - h (σ k) y‖ ^ 2 * Real.exp (-(φ y + W (σ k) y))))).symm
    refine Tendsto.congr' exi_115 (ENNReal.tendsto_ofReal ?_)
    have h_le_5022 : Tendsto (fun k => s (σ k)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hs0.comp hσ.tendsto_atTop, Eventually.of_forall fun k => h_lt_710 _⟩
    have h_loc_11380 : Tendsto (fun k => W (σ k) y) atTop (𝓝 (w y)) := (h_loc_10887.1 y hy).comp h_le_5022
    have h_loc_19600 : Tendsto (fun k => h (σ k) y) atTop (𝓝 (H y)) := hconv.tendsto_at hy
    have := ((tendsto_const_nhds (x := g y)).sub h_loc_19600).norm.pow 2 |>.mul
      ((Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds (x := φ y)).add h_loc_11380).neg)
    rw [show -(w + φ) y = -(φ y + w y) by simp [add_comm]]
    exact this
  calc paired_integrals_eq_diagonal Ω (fun y => ‖g y - H y‖ ^ 2) (w + φ) = ∫⁻ y in Ω, liminf (fun k => G (σ k) y) atTop :=
        setLIntegral_congr_fun h_loc_11373.measurableSet fun y hy => ((hlim y hy).liminf_eq).symm
    _ ≤ liminf (fun k => ∫⁻ y in Ω, G (σ k) y) atTop := lintegral_liminf_le' h_measurable_38
    _ ≤ liminf (fun _ : ℕ => 2 * paired_integrals_eq_diagonal Ω F (w + φ)) atTop := liminf_le_liminf (Eventually.of_forall fun k => ?_)
    _ = 2 * paired_integrals_eq_diagonal Ω F (w + φ) := liminf_const _
  calc ∫⁻ y in Ω, G (σ k) y ≤ ∫⁻ y, G (σ k) y := setLIntegral_le_lintegral _ _
    _ = ∫⁻ y in {y ∈ Ω | ρ y < (σ k : ℕ)},
        ENNReal.ofReal (‖g y - h (σ k) y‖ ^ 2 * Real.exp (-(φ y + W (σ k) y))) :=
      lintegral_indicator (hopen _).measurableSet _
    _ ≤ ∫⁻ y in interior {y ∈ Ω | ρ y ≤ (σ k : ℕ)},
        ENNReal.ofReal (‖g y - h (σ k) y‖ ^ 2 * Real.exp (-(φ y + W (σ k) y))) := lintegral_mono_set (h_loc_11555 _)
    _ ≤ 2 * paired_integrals_eq_diagonal Ω F (w + φ) := hest (σ k)

end w_arith.Hyperbolic_1
