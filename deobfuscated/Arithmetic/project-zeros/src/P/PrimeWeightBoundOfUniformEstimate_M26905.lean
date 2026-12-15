module

public import P.IntegralZeroSetBounds_M47483
public import P.ResidueWeightEqSucc_M71103
public import P.ValLeVal_M50206

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Mri_100

namespace filtration_level_condition
variable {L : Type*} [CompleteValuedLattice L] {x y : Mri_100 L} {R R' : ℝ}

theorem siegel_generator_step_of_le (h : filtration_level_condition x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ := by
  simpa [h.1] using x.anti ha

theorem indexed_presentation_estimate (h : filtration_level_condition x R) (hR : R ≤ R') : filtration_level_condition x R' :=
  ⟨h.siegel_generator_step_of_le (by linarith), fun a ha => h.2 a (by linarith)⟩

theorem nonneg_of_invariant_approximation (h : filtration_level_condition x R) (hm : paired_integrals_eq_diagonal L = 1) : 0 ≤ R := by
  by_contra! hR
  have : paired_integrals_eq_diagonal L = 0 := by rw [paired_integrals_eq_diagonal, ← h.1, h.2 (-R) (by linarith), CompleteValuedLattice.val_bot]
  linarith

theorem prime_weight_bound_of_uniform_estimate (A : ℝ≥0) (x : Mri_100 L) : filtration_level_condition (x.prime_weight_bound_of_uniform_estimate A) A := by
  refine ⟨by simp [truncated_filtration_step], fun a ha => ?_⟩
  simp [truncated_filtration_step, not_le.2 ha, show ¬a ≤ -A by linarith [A.coe_nonneg]]

theorem filtration_sum_level_bound (hx : filtration_level_condition x R) (hy : filtration_level_condition y R) : filtration_level_condition (x ⊞₂ y) (2 * R) := by
  simp only [filtration_level_condition, add_eq_witt_sum, sum_split_function]
  refine ⟨eq_top_iff.2 (le_iInf₂ fun c hc => ?_), fun c hc => eq_bot_iff.2 ?_⟩
  · have e := hy.siegel_generator_step_of_le (a := c + R) (by linarith [mem_Iio.1 hc])
    exact le_iSup_of_le (-R) (by simp [hx.1, e])
  · obtain ⟨c', h1, h2⟩ := exists_between hc
    refine (iInf₂_le c' h2).trans (iSup_le fun a => ?_)
    rcases le_or_gt a R with ha | ha
    · rw [hy.2 (c' - a) (by linarith), inf_bot_eq]
    · rw [hx.2 a ha, bot_inf_eq]

private theorem le_mul_ceil_div {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ 0 + δ * ⌈(a - 0) / δ⌉ := by
  simpa using (div_le_iff₀' hδ).1 (Int.le_ceil (a / δ))

private theorem ceil_mesh_lt {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : 0 + δ * ⌈(a - 0) / δ⌉ < a + δ := by
  have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) hδ
  rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at this
  simpa using this

theorem _root_.Ari_102.PrimeLocalAnalysis.transition_step_zero_le {δ : ℝ} (hδ : 0 < δ) (x : Mri_100 L) (a : ℝ) :
    (x.modular_transition δ 0 hδ).step a ≤ x.step a :=
  x.anti (le_mul_ceil_div hδ a)

theorem modular_transition (h : filtration_level_condition x R) {δ : ℝ} (hδ : 0 < δ) : filtration_level_condition (x.modular_transition δ 0 hδ) (R + δ) := by
  simp only [filtration_level_condition, rounded_filtration_step]
  exact ⟨h.siegel_generator_step_of_le (by linarith [ceil_mesh_lt hδ (-(R + δ))]),
    fun a ha => h.2 _ (by linarith [le_mul_ceil_div hδ a])⟩

theorem finite_range_modular_transition (h : filtration_level_condition x R) {δ : ℝ} (hδ : 0 < δ) :
    (range (x.modular_transition δ 0 hδ).step).Finite := by
  refine (((finite_Icc ⌊-R / δ⌋ ⌈R / δ⌉).image fun k : ℤ => x.step (0 + δ * k)).insert ⊤).insert ⊥
    |>.subset ?_
  rintro _ ⟨a, rfl⟩
  rw [rounded_filtration_step]
  by_cases h1 : 0 + δ * ⌈(a - 0) / δ⌉ ≤ -R
  · exact .inr (.inl (h.siegel_generator_step_of_le h1))
  by_cases h2 : R < 0 + δ * ⌈(a - 0) / δ⌉
  · exact .inl (h.2 _ h2)
  refine .inr (.inr ⟨_, ⟨Int.floor_le_iff.2 ?_, Int.le_ceil_iff.2 ?_⟩, rfl⟩)
  · have := (div_lt_iff₀ hδ).2 (by linarith : -R < ⌈(a - 0) / δ⌉ * δ)
    linarith
  · have := (le_div_iff₀ hδ).2 (by linarith : ⌈(a - 0) / δ⌉ * δ ≤ R)
    linarith

theorem bilinear_form_add_eq_sum (h : filtration_level_condition x R) (hR : 0 ≤ R) (S : L) :
    matrix_family_bilinear_form x (algebraic_independent_of_adjoin_eq_top S) = (∫ a in -R..R, val (x.step a ⊓ S)) - R * val S := by
  rw [pairing_eq_integral_add_boundary hR h.1 h.2, residual_total_eq_val]
  simp only [bilinear_residual_eq_val_inf]
  ring

end filtration_level_condition

variable {L : Type*} [CompleteValuedLattice L]

theorem interval_integrable_step_inf_value (x : Mri_100 L) (S : L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c ⊓ S)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => Con_101.val_le_val_1 (inf_le_inf_right S (x.anti h))

theorem interval_integrable_step_value (x : Mri_100 L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => Con_101.val_le_val_1 (x.anti h)

theorem convolution_step_mono {x x' y y' : Mri_100 L} (hx : ∀ a, x.step a ≤ x'.step a)
    (hy : ∀ a, y.step a ≤ y'.step a) (c : ℝ) : (x ⊞₂ y).step c ≤ (x' ⊞₂ y').step c := by
  simp only [add_eq_witt_sum, sum_split_function]
  exact iInf₂_mono fun _ _ => iSup_mono fun a => inf_le_inf (hx a) (hy _)

theorem integral_step_difference_le_dist {x y : Mri_100 L} {R : ℝ} (hm : paired_integrals_eq_diagonal L = 1) (hR : 0 ≤ R)
    (hx : filtration_level_condition x R) (hy : filtration_level_condition y R) :
    ∫ a in -R..R, (val (y.step a) - val (x.step a)) ≤ dist y x := by
  have hn : isi_100 (algebraic_independent_of_adjoin_eq_top (⊤ : L)) ≤ 1 := by
    nlinarith [(dist_nonneg : 0 ≤ isi_100 (algebraic_independent_of_adjoin_eq_top (⊤ : L))), (sq_eq_val (⊤ : L)).trans hm]
  have key := pairing_sub_le_dist_mul_norm (algebraic_independent_of_adjoin_eq_top (⊤ : L)) y x
  rw [matrix_family_pairing_comm, matrix_family_pairing_comm _ x, hy.bilinear_form_add_eq_sum hR, hx.bilinear_form_add_eq_sum hR] at key
  simp only [inf_top_eq] at key
  rw [intervalIntegral.integral_sub (interval_integrable_step_value y _ _)
    (interval_integrable_step_value x _ _)]
  nlinarith [mul_le_mul_of_nonneg_right hn (dist_nonneg (x := y) (y := x))]

theorem tendsto_filtration_approx (x : Mri_100 L) : Tendsto (fun n : ℕ => x.prime_weight_bound_of_uniform_estimate n) atTop (𝓝 x) := by
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have h2 : Tendsto (fun n : ℕ => dist x (x.prime_weight_bound_of_uniform_estimate n) ^ 2) atTop (𝓝 0) := by
    simp only [dist_truncate_sq, NNReal.coe_natCast]
    have hb (n : ℕ) (a : ℝ) : ‖max (|a| - n) 0 ^ 2‖ ≤ a ^ 2 := by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by simp) (abs_nonneg a)) 2
    have hl (a : ℝ) : Tendsto (fun n : ℕ => max (|a| - n) 0 ^ 2) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop ⌈|a|⌉₊).mono fun n hn => ?_)
      simp [max_eq_right (sub_nonpos.2 (Nat.ceil_le.1 hn))]
    simpa using tendsto_integral_of_dominated_convergence (fun a => a ^ 2)
      (fun n => (by fun_prop : Continuous fun a : ℝ => max (|a| - n) 0 ^ 2).aestronglyMeasurable)
      (mem_lp_two_id x).integrable_sq (fun n => ae_of_all _ (hb n)) (ae_of_all _ hl)
  simpa [dist_comm x, Real.sqrt_sq_eq_abs] using h2.sqrt

theorem continuous_cone_pairing {X : Type*} [MetricSpace X] [MetricCone X] (x : X) : Continuous (matrix_family_bilinear_form x) := by
  unfold MetricCone.matrix_family_bilinear_form MetricCone.isi_100
  fun_prop

private theorem step_integral_eq_indicator (x : Mri_100 L) (a : ℝ) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) x = ∫ s, (Ici a).indicator (fun s => s) s ∂x.exists_computable_theta_level := by
  rw [transition_eq_integral_threshold, joint_measure_self_eq_diagonal, integral_map (by fun_prop) (Measurable.ite
    (measurableSet_le measurable_const measurable_fst) measurable_snd
    measurable_const).aestronglyMeasurable]
  simp [indicator]

theorem mul_val_step_le_pairing (x : Mri_100 L) (a : ℝ) :
    a * val (x.step a) ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) x := by
  rw [step_integral_eq_indicator, ← measure_ici_eq_step, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const a measurableSet_Ici]
  exact integral_mono ((integrable_const a).indicator measurableSet_Ici)
    (((mem_lp_two_id x).integrable one_le_two).indicator measurableSet_Ici)
    fun s => indicator_le_indicator' fun hs => hs

theorem pairing_complement_step_le (x : Mri_100 L) (a : ℝ) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top ⊤) x - matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) x ≤ a * (paired_integrals_eq_diagonal L - val (x.step a)) := by
  have hi := (mem_lp_two_id x).integrable one_le_two
  rw [residual_top, bilinear_form_const_left, one_mul, mul_volume_ball_le_lintegral_of_circle_average, step_integral_eq_indicator,
    ← integral_sub hi (hi.indicator measurableSet_Ici), ← measure_below_eq_total_sub_step, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const a measurableSet_Iio]
  refine integral_mono (hi.sub (hi.indicator measurableSet_Ici))
    ((integrable_const a).indicator measurableSet_Iio) fun s => ?_
  by_cases h : a ≤ s
  · simp [indicator, h, not_lt.2 h]
  · simp [indicator, h, (not_le.1 h).le, not_le.1 h]

end Ari_102.PrimeLocalAnalysis
