module

public import P.FiltrationSumProjection_M65838
public import P.DistNormalizeLeOfZero_M88122

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace Mri_100
open MetricCone Con_101
variable {L : Type*} [CompleteValuedLattice L] {s s' : ℝ → L} {x y : Mri_100 L}

structure FiniteLeftStepFunction (s : ℝ → L) : Prop where
  anti : Antitone s
  low : ∃ a, s a = ⊤
  high : ∃ a, s a = ⊥

theorem BoundedFiltration.concatenate_intervals {R : ℝ} (h : BoundedFiltration x R) : FiniteLeftStepFunction x.step :=
  ⟨x.anti, ⟨-R, h.low _ le_rfl⟩, ⟨R + 1, h.high _ (by linarith)⟩⟩

theorem finite_left_step_of_finite_range (h : (range x.step).Finite) : FiniteLeftStepFunction x.step :=
  (exists_bound_of_finite_step_range h).choose_spec.concatenate_intervals

theorem FiniteLeftStepFunction.exists_common_small_range_bound (h : FiniteLeftStepFunction s) : ∃ R, 0 ≤ R ∧ (∀ a ≤ -R, s a = ⊤) ∧ ∀ a ≥ R, s a = ⊥ := by
  obtain ⟨anti, ⟨a, ha⟩, b, hb⟩ := h
  refine ⟨|a| + |b|, by positivity, fun c hc => top_unique ?_, fun c hc => bot_unique ?_⟩
  · exact ha.ge.trans (anti (by linarith [neg_abs_le a, abs_nonneg b]))
  · exact (anti (by linarith [le_abs_self b, abs_nonneg a])).trans hb.le

theorem FiniteLeftStepFunction.fg_adjoin_and_is_transcendence_basis (h : FiniteLeftStepFunction s) (c : ℝ) : FiniteLeftStepFunction fun a => s (a - c) := by
  obtain ⟨anti, ⟨a, ha⟩, b, hb⟩ := h
  exact ⟨fun u v huv => anti (by linarith), ⟨a + c, by simpa using ha⟩, b + c, by simpa using hb⟩

private theorem FiniteLeftStepFunction.map₂ {f : L → L → L} (hf : ∀ {a b c d : L}, a ≤ b → c ≤ d → f a c ≤ f b d)
    (ht : f ⊤ ⊤ = ⊤) (hb : f ⊥ ⊥ = ⊥) (h : FiniteLeftStepFunction s) (h' : FiniteLeftStepFunction s') :
    FiniteLeftStepFunction fun a => f (s a) (s' a) := by
  obtain ⟨R, -, hl, hh⟩ := h.exists_common_small_range_bound
  obtain ⟨R', -, hl', hh'⟩ := h'.exists_common_small_range_bound
  refine ⟨fun a b hab => hf (h.anti hab) (h'.anti hab), ⟨-max R R', ?_⟩, max R R', ?_⟩
  · rw [hl _ (by simp), hl' _ (by simp), ht]
  · rw [hh _ (by simp), hh' _ (by simp), hb]

theorem FiniteLeftStepFunction.log_quadratic_bound (h : FiniteLeftStepFunction s) (h' : FiniteLeftStepFunction s') : FiniteLeftStepFunction fun a => s a ⊓ s' a :=
  h.map₂ inf_le_inf (by simp) (by simp) h'

theorem FiniteLeftStepFunction.ana_100 (h : FiniteLeftStepFunction s) (h' : FiniteLeftStepFunction s') : FiniteLeftStepFunction fun a => s a ⊔ s' a :=
  h.map₂ sup_le_sup (by simp) (by simp) h'

def norm_kronecker_eq_mul (s : ℝ → L) (a : ℝ) : ℝ := val (s a) - if a < 0 then paired_integrals_eq_diagonal L else 0

private theorem filtration_weight_zero_outside_interval {R : ℝ} (hR : 0 ≤ R) (hl : ∀ a ≤ -R, s a = ⊤) (hh : ∀ a ≥ R, s a = ⊥)
    {a : ℝ} (ha : a ∉ Icc (-R) R) : norm_kronecker_eq_mul s a = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at ha
  rcases ha with ha | ha
  · simp [norm_kronecker_eq_mul, hl a ha.le, show a < 0 by linarith, paired_integrals_eq_diagonal]
  · simp [norm_kronecker_eq_mul, hh a ha.le, CompleteValuedLattice.val_bot, show ¬a < 0 by linarith]

private theorem antitone_val (h : Antitone s) : Antitone fun a => val (s a) :=
  fun _ _ hab => val_mono (h hab)

theorem FiniteLeftStepFunction.integrable_of_polynomial_growth (h : FiniteLeftStepFunction s) : Integrable (norm_kronecker_eq_mul s) := by
  obtain ⟨R, hR, hl, hh⟩ := h.exists_common_small_range_bound
  have hm : Measurable (norm_kronecker_eq_mul s) :=
    (antitone_val h.anti).measurable.sub
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Icc (-R) R) ?_ fun a ha => ?_
  · refine Measure.integrableOn_of_bounded (M := 2 * paired_integrals_eq_diagonal L) measure_Icc_lt_top.ne
      hm.aestronglyMeasurable (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs, abs_le, norm_kronecker_eq_mul]
    split_ifs <;> constructor <;> linarith [CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one (s a), CompleteValuedLattice.val_le_total (s a)]
  · exact filtration_weight_zero_outside_interval hR hl hh ha

theorem rel_eq_sub_inf (s s' : ℝ → L) (a : ℝ) :
    rel (s a) (s' a) = norm_kronecker_eq_mul s a - norm_kronecker_eq_mul (fun a => s a ⊓ s' a) a := by
  simp [norm_kronecker_eq_mul, rel]

theorem relative_norm_eq_sup_sub (s s' : ℝ → L) (a : ℝ) :
    rel (s a) (s' a) = norm_kronecker_eq_mul (fun a => s a ⊔ s' a) a - norm_kronecker_eq_mul s' a := by
  simp [rel_eq_val_sup_sub, norm_kronecker_eq_mul]

theorem FiniteLeftStepFunction.integrable_shifted_step_pairing (h : FiniteLeftStepFunction s) (h' : FiniteLeftStepFunction s') :
    Integrable fun a => rel (s a) (s' a) :=
  (h.integrable_of_polynomial_growth.sub (h.log_quadratic_bound h').integrable_of_polynomial_growth).congr
    (ae_of_all _ fun a => (rel_eq_sub_inf s s' a).symm)

theorem FiniteLeftStepFunction.integral_rel_eq_sub (h : FiniteLeftStepFunction s) (h' : FiniteLeftStepFunction s') :
    ∫ a, rel (s a) (s' a) = (∫ a, norm_kronecker_eq_mul s a) - ∫ a, norm_kronecker_eq_mul (fun a => s a ⊓ s' a) a := by
  simp_rw [rel_eq_sub_inf s s']
  exact integral_sub h.integrable_of_polynomial_growth (h.log_quadratic_bound h').integrable_of_polynomial_growth

theorem FiniteLeftStepFunction.integral_relative_norm_eq_sub (h : FiniteLeftStepFunction s) (h' : FiniteLeftStepFunction s') :
    ∫ a, rel (s a) (s' a) = (∫ a, norm_kronecker_eq_mul (fun a => s a ⊔ s' a) a) - ∫ a, norm_kronecker_eq_mul s' a := by
  simp_rw [relative_norm_eq_sup_sub s s']
  exact integral_sub (h.ana_100 h').integrable_of_polynomial_growth h'.integrable_of_polynomial_growth

theorem bounded_filtration_zero : BoundedFiltration (0 : Mri_100 L) 0 :=
  ⟨fun a ha => by simp [zero_step, show a ≤ 0 by linarith],
    fun a ha => by simp [zero_step, not_le.2 ha]⟩

theorem FiniteLeftStepFunction.projection_coloring_eq (h : FiniteLeftStepFunction x.step) : x.mul_volume_ball_le_lintegral_of_circle_average = ∫ a, norm_kronecker_eq_mul x.step a := by
  obtain ⟨R, hR, hl, hh⟩ := h.exists_common_small_range_bound
  have e := pairing_eq_integral_add_boundary hR (hl _ le_rfl) (fun a ha => hh a ha.le) (algebraic_independent_of_adjoin_eq_top ⊤)
  simp only [bilinear_residual_eq_val_inf, inf_top_eq, residual_total_eq_val] at e
  rw [matrix_family_pairing_comm, residual_top, bilinear_form_const_left, one_mul] at e
  have hc : IntervalIntegrable (fun a : ℝ => if a < 0 then paired_integrals_eq_diagonal L else 0) volume (-R) R :=
    (show Antitone fun a : ℝ => if a < 0 then paired_integrals_eq_diagonal L else 0 from fun a b hab => by
      dsimp only
      split_ifs <;> linarith [CompleteValuedLattice.paired_integrals_nonneg (L := L)]).intervalIntegrable
  have hi : ∫ a in (-R)..R, (if a < 0 then paired_integrals_eq_diagonal L else 0) = R * paired_integrals_eq_diagonal L := by
    rw [intervalIntegral.integral_of_le (by linarith),
      show (fun a : ℝ => if a < 0 then paired_integrals_eq_diagonal L else 0) = (Iio 0).indicator fun _ => paired_integrals_eq_diagonal L from rfl,
      integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, setIntegral_const,
      show Iio 0 ∩ Ioc (-R) R = Ioo (-R) 0 by ext; simp; grind]
    simp [hR]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => filtration_weight_zero_outside_interval hR hl hh ha,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), e]
  unfold norm_kronecker_eq_mul
  rw [intervalIntegral.integral_sub (antitone_val x.anti).intervalIntegrable hc, hi, paired_integrals_eq_diagonal]
  ring

theorem integral_zero_step_eq_zero : ∫ a, norm_kronecker_eq_mul (0 : Mri_100 L).step a = 0 := by
  rw [← bounded_filtration_zero.concatenate_intervals.projection_coloring_eq, projection_eq_zero_of_galois]

theorem FiniteLeftStepFunction.integrable_on_positive_ray (hx : FiniteLeftStepFunction x.step) (hy : FiniteLeftStepFunction y.step) :
    IntegrableOn (exists_monic_annihilator_of_commute x y) (Ioi 0) := by
  obtain ⟨R, -, -, hh⟩ := hx.exists_common_small_range_bound
  obtain ⟨R', -, hl', -⟩ := hy.exists_common_small_range_bound
  have hint : ∀ r, Integrable fun a => rel (x.step a) (y.step (a - r)) :=
    fun r => hx.integrable_shifted_step_pairing (hy.fg_adjoin_and_is_transcendence_basis r)
  have anti : Antitone (exists_monic_annihilator_of_commute x y) := fun r r' hr => by
    unfold exists_monic_annihilator_of_commute
    exact integral_mono (hint r') (hint r) fun a => rel_antitone_right_1 _ (hy.anti (by linarith))
  have zero : ∀ r ∈ Ioi (R + R'), exists_monic_annihilator_of_commute x y r = 0 := fun r hr =>
    integral_eq_zero_of_ae (ae_of_all _ fun a => by
      by_cases ha : R ≤ a
      · simp [hh a ha, rel]
      · simp [hl' (a - r) (by linarith [mem_Ioi.1 hr]), rel])
  refine (((anti.antitoneOn (Icc 0 (R + R'))).integrableOn_isCompact isCompact_Icc).union
    (integrableOn_zero.congr_fun (fun r hr => (zero r hr).symm) measurableSet_Ioi)).mono_set
    fun r (hr : 0 < r) => (le_or_gt r (R + R')).imp (⟨hr.le, ·⟩) id

theorem step_ae_locally_constant (hx : (range x.step).Finite) :
    ∀ᵐ a, ∀ᶠ b in 𝓝 a, x.step b = x.step a := by
  obtain ⟨n, β, -, -, hβ⟩ := exists_strict_mono_step_representation hx
  filter_upwards [(finite_range β).countable.ae_notMem volume] with a ha
  have : ∀ᶠ b in 𝓝 a, ∀ i, (b ≤ β i ↔ a ≤ β i) := by
    refine eventually_all.2 fun i => ?_
    rcases lt_or_gt_of_ne (fun e => ha ⟨i, e.symm⟩ : a ≠ β i) with h | h
    · filter_upwards [Iio_mem_nhds h] with b hb
      exact iff_of_true hb.le h.le
    · filter_upwards [Ioi_mem_nhds h] with b hb
      exact iff_of_false (not_le.2 hb) (not_le.2 h)
  filter_upwards [this] with b hb
  rw [hβ b, hβ a]
  exact iSup_congr fun i => iSup_congr_Prop (hb i) fun _ => rfl

theorem dense_finite_range_steps : Dense {y : Mri_100 L | (range y.step).Finite} :=
  dense_finite_range_filtrations

theorem finite_range_scaled_steps (hx : (range x.step).Finite) (c : ℝ) : (range (x.represents_ultralimit_scalar_action c).step).Finite :=
  hx.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - c, (shift_step x c a).symm⟩)

theorem finite_valuation_ne_one : (range (0 : Mri_100 L).step).Finite :=
  (toFinite ({⊤, ⊥} : Set L)).subset (by rintro _ ⟨a, rfl⟩; rw [zero_step]; split_ifs <;> simp)

theorem finite_range_step_smul (hx : (range x.step).Finite) (t : ℝ≥0) : (range (t • x).step).Finite := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.zero_smul' x]
    exact finite_valuation_ne_one
  · exact hx.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a / t, (smul_step_bounds ht x a).symm⟩)

theorem isometry_scalar_action (c : ℝ) : Isometry fun x : Mri_100 L => x.represents_ultralimit_scalar_action c :=
  Isometry.of_dist_eq fun x y => dist_scalar_action_1 x y c

theorem continuous_projection_action : Continuous (mul_volume_ball_le_lintegral_of_circle_average : Mri_100 L → ℝ) :=
  (continuous_bilinear_form_1.comp ((continuous_const (y := (const 1 : Mri_100 L))).prodMk continuous_id)).congr
    fun x => by simp [bilinear_form_const_left]

theorem valuation_zero_2 : (0 : Mri_100 L).exists_maximal_ideal_of_valuation = 0 := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, projection_eq_zero_of_galois, neg_zero, scalar_action_zero]

theorem filtration_value_smul (t : ℝ≥0) (x : Mri_100 L) : (t • x).exists_maximal_ideal_of_valuation = t • x.exists_maximal_ideal_of_valuation := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.zero_smul', MetricCone.zero_smul', valuation_zero_2]
  · ext a
    simp only [Mri_100.exists_maximal_ideal_of_valuation, shift_step, residue_weight_eq_succ, smul_step_bounds ht]
    congr 1
    field_simp

end Mri_100
end Ari_102
