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

theorem siegel_generator_step_of_le (h : filtration_level_condition x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ := top_le_iff.1 (h.1 ▸ x.anti ha)

theorem indexed_presentation_estimate (h : filtration_level_condition x R) (hR : R ≤ R') : filtration_level_condition x R' :=
  ⟨h.siegel_generator_step_of_le (neg_le_neg hR), fun a ha => h.2 a (hR.trans_lt ha)⟩

theorem nonneg_of_invariant_approximation (h : filtration_level_condition x R) (hm : paired_integrals_eq_diagonal L = 1) : 0 ≤ R := by
  by_contra! hR
  have h₁ : (⊤ : L) = ⊥ := h.1.symm.trans (h.2 (-R) (by linarith))
  rw [paired_integrals_eq_diagonal, h₁, CompleteValuedLattice.val_bot] at hm
  exact zero_ne_one hm

theorem prime_weight_bound_of_uniform_estimate (A : ℝ≥0) (x : Mri_100 L) : filtration_level_condition (x.prime_weight_bound_of_uniform_estimate A) A :=
  ⟨by simp [truncated_filtration_step], fun a ha => by
    have : ¬ a ≤ -(A : ℝ) := by linarith [A.coe_nonneg]
    simp [truncated_filtration_step, this, ha.not_ge]⟩

theorem filtration_sum_level_bound (hx : filtration_level_condition x R) (hy : filtration_level_condition y R) : filtration_level_condition (x ⊞₂ y) (2 * R) := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [sum_step_eq_finset_sup, eq_top_iff]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (-R) ?_
    rw [hx.1, hy.siegel_generator_step_of_le (by linarith [mem_Iio.1 hc']), inf_idem]
  · obtain ⟨c', h₁, h₂⟩ := exists_between hc
    rw [sum_step_eq_finset_sup, eq_bot_iff]
    refine iInf₂_le_of_le c' h₂ (iSup_le fun a => ?_)
    rcases lt_or_ge R a with h | h
    · rw [hx.2 a h, bot_inf_eq]
    · rw [hy.2 (c' - a) (by linarith), inf_bot_eq]

private theorem le_mul_ceil_div {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ 0 + δ * ⌈(a - 0) / δ⌉ := by
  rw [zero_add, sub_zero, mul_comm, ← div_le_iff₀ hδ]
  exact Int.le_ceil _

theorem _root_.Ari_102.PrimeLocalAnalysis.transition_step_zero_le {δ : ℝ} (hδ : 0 < δ) (x : Mri_100 L) (a : ℝ) :
    (x.modular_transition δ 0 hδ).step a ≤ x.step a := x.anti (le_mul_ceil_div hδ a)

theorem modular_transition (h : filtration_level_condition x R) {δ : ℝ} (hδ : 0 < δ) : filtration_level_condition (x.modular_transition δ 0 hδ) (R + δ) := by
  refine ⟨h.siegel_generator_step_of_le ?_, fun a ha => le_bot_iff.1 ((transition_step_zero_le hδ x a).trans (h.2 a (by linarith)).le)⟩
  have h₁ := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((-(R + δ) - 0) / δ)) hδ
  rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at h₁
  linarith

theorem finite_range_modular_transition (h : filtration_level_condition x R) {δ : ℝ} (hδ : 0 < δ) : (range (x.modular_transition δ 0 hδ).step).Finite := by
  refine ((((finite_Icc ⌈-R / δ⌉ ⌊R / δ⌋).image fun k : ℤ => x.step (0 + δ * k)).insert ⊤).insert ⊥).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [rounded_filtration_step]
  generalize ⌈(a - 0) / δ⌉ = k
  rcases lt_or_ge k ⌈-R / δ⌉ with h₁ | h₁
  · rw [Int.lt_ceil, lt_div_iff₀ hδ] at h₁
    exact .inr (.inl (h.siegel_generator_step_of_le (by linarith)))
  rcases lt_or_ge ⌊R / δ⌋ k with h₂ | h₂
  · rw [Int.floor_lt, div_lt_iff₀ hδ] at h₂
    exact .inl (h.2 _ (by linarith))
  exact .inr (.inr ⟨k, ⟨h₁, h₂⟩, rfl⟩)

theorem bilinear_form_add_eq_sum (h : filtration_level_condition x R) (hR : 0 ≤ R) (S : L) :
    matrix_family_bilinear_form x (algebraic_independent_of_adjoin_eq_top S) = (∫ a in -R..R, val (x.step a ⊓ S)) - R * val S := by
  simp only [pairing_eq_integral_add_boundary hR h.1 h.2, residual_total_eq_val, bilinear_residual_eq_val_inf]
  ring

end filtration_level_condition

variable {L : Type*} [CompleteValuedLattice L]

theorem interval_integrable_step_inf_value (x : Mri_100 L) (S : L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c ⊓ S)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => Con_101.val_mono (inf_le_inf_right S (x.anti h))

theorem interval_integrable_step_value (x : Mri_100 L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => Con_101.val_mono (x.anti h)

theorem convolution_step_mono {x x' y y' : Mri_100 L} (hx : ∀ a, x.step a ≤ x'.step a) (hy : ∀ a, y.step a ≤ y'.step a) (c : ℝ) :
    (x ⊞₂ y).step c ≤ (x' ⊞₂ y').step c := by
  rw [sum_step_eq_finset_sup, sum_step_eq_finset_sup]
  exact iInf₂_mono fun _ _ => iSup_mono fun a => inf_le_inf (hx _) (hy _)

theorem integral_step_difference_le_dist {x y : Mri_100 L} {R : ℝ} (hm : paired_integrals_eq_diagonal L = 1) (hR : 0 ≤ R) (hx : filtration_level_condition x R)
    (hy : filtration_level_condition y R) : ∫ a in -R..R, (val (y.step a) - val (x.step a)) ≤ dist y x := by
  have h := pairing_sub_le_dist_mul_norm (algebraic_independent_of_adjoin_eq_top (⊤ : L)) y x
  have hn : isi_100 (algebraic_independent_of_adjoin_eq_top (⊤ : L)) = 1 := by
    rw [← sq_eq_sq₀ (matrix_norm_nonneg _) zero_le_one, sq_eq_val, one_pow, ← hm, paired_integrals_eq_diagonal]
  rw [hn, one_mul, matrix_family_pairing_comm _ y, matrix_family_pairing_comm _ x, hx.bilinear_form_add_eq_sum hR, hy.bilinear_form_add_eq_sum hR] at h
  simp only [inf_top_eq] at h
  rw [intervalIntegral.integral_sub (interval_integrable_step_value y _ _) (interval_integrable_step_value x _ _)]
  linarith

theorem tendsto_filtration_approx (x : Mri_100 L) : Tendsto (fun n : ℕ => x.prime_weight_bound_of_uniform_estimate n) atTop (𝓝 x) := by
  have hsq : Tendsto (fun n : ℕ => ∫ a, (max (|a| - (n : ℝ≥0)) 0) ^ 2 ∂x.exists_computable_theta_level) atTop (𝓝 (∫ _, (0 : ℝ) ∂x.exists_computable_theta_level)) := by
    refine tendsto_integral_of_dominated_convergence (fun a => a ^ 2) (fun n => by fun_prop)
      (mem_lp_two_id x).integrable_sq (fun n => ae_of_all _ fun a => ?_) (ae_of_all _ fun a => ?_)
    · rw [Real.norm_eq_abs, abs_sq, ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ (NNReal.coe_nonneg _)) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
      rw [NNReal.coe_natCast, max_eq_right (sub_nonpos.2 hn)]
      simp
  simp only [← dist_truncate_sq, integral_zero] at hsq
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_comm] using hsq.sqrt

theorem continuous_cone_pairing {X : Type*} [MetricSpace X] [MetricCone X] (x : X) : Continuous (matrix_family_bilinear_form x) := by
  unfold matrix_family_bilinear_form isi_100
  fun_prop

private theorem truncated_step_eq (x : Mri_100 L) {A : ℝ≥0} {a : ℝ} (h : |a| < A) : (x.prime_weight_bound_of_uniform_estimate A).step a = x.step a := by
  rw [abs_lt] at h
  rw [truncated_filtration_step, ite_eq_right h.1.not_ge, ite_eq_left h.2.le]

private theorem integral_meet_step (y : Mri_100 L) {l a : ℝ} (h : l ≤ a) :
    ∫ c in l..a, val (y.step c ⊓ y.step a) = (a - l) * val (y.step a) := by
  rw [intervalIntegral.integral_congr (g := fun _ => val (y.step a)) fun c hc => ?_]
  · simp
  · rw [uIcc_of_le h] at hc
    simp only [inf_eq_right.2 (y.anti hc.2)]

theorem mul_val_step_le_pairing (x : Mri_100 L) (a : ℝ) : a * val (x.step a) ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) x := by
  refine ge_of_tendsto (((continuous_cone_pairing _).tendsto x).comp (tendsto_filtration_approx x)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a|] with n hn
  have ha := abs_lt.1 hn
  set y := x.prime_weight_bound_of_uniform_estimate n
  have hy : filtration_level_condition y n := filtration_level_condition.prime_weight_bound_of_uniform_estimate n x
  have e : x.step a = y.step a := (truncated_step_eq x (by simpa using hn)).symm
  have h₁ := integral_meet_step y ha.1.le
  have h₂ : 0 ≤ ∫ c in a..n, val (y.step c ⊓ y.step a) :=
    intervalIntegral.integral_nonneg ha.2.le fun _ _ => padic_val_rat_nonneg_of_abs_le_one _
  rw [Function.comp, matrix_family_pairing_comm, e, hy.bilinear_form_add_eq_sum n.cast_nonneg, ← intervalIntegral.integral_add_adjacent_intervals
    (interval_integrable_step_inf_value y _ _ a) (interval_integrable_step_inf_value y _ a _)]
  linarith

theorem pairing_complement_step_le (x : Mri_100 L) (a : ℝ) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top ⊤) x - matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) x ≤ a * (paired_integrals_eq_diagonal L - val (x.step a)) := by
  refine le_of_tendsto ((((continuous_cone_pairing _).sub (continuous_cone_pairing _)).tendsto x).comp (tendsto_filtration_approx x)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a|] with n hn
  have ha := abs_lt.1 hn
  set y := x.prime_weight_bound_of_uniform_estimate n
  have hy : filtration_level_condition y n := filtration_level_condition.prime_weight_bound_of_uniform_estimate n x
  have e : x.step a = y.step a := (truncated_step_eq x (by simpa using hn)).symm
  have h₁ := integral_meet_step y ha.1.le
  have h₂ : ∫ c in a..n, val (y.step c ⊓ y.step a) = ∫ c in a..n, val (y.step c ⊓ ⊤) := by
    refine intervalIntegral.integral_congr fun c hc => ?_
    rw [uIcc_of_le ha.2.le] at hc
    simp only [inf_eq_left.2 (y.anti hc.1), inf_top_eq]
  have h₃ : ∫ c in -(n : ℝ)..a, val (y.step c ⊓ ⊤) ≤ (a + n) * paired_integrals_eq_diagonal L := by
    simpa using intervalIntegral.integral_mono_on ha.1.le (interval_integrable_step_inf_value y ⊤ _ _)
      (intervalIntegrable_const (c := paired_integrals_eq_diagonal L)) fun _ _ => val_le_total _
  rw [Function.comp, Pi.sub_apply, matrix_family_pairing_comm, matrix_family_pairing_comm _ y, e, hy.bilinear_form_add_eq_sum n.cast_nonneg, hy.bilinear_form_add_eq_sum n.cast_nonneg,
    ← intervalIntegral.integral_add_adjacent_intervals
      (interval_integrable_step_inf_value y ⊤ _ a) (interval_integrable_step_inf_value y ⊤ a _),
    ← intervalIntegral.integral_add_adjacent_intervals
      (interval_integrable_step_inf_value y (y.step a) _ a) (interval_integrable_step_inf_value y (y.step a) a _)]
  change _ - n * paired_integrals_eq_diagonal L - _ ≤ _
  linarith

end Ari_102.PrimeLocalAnalysis
