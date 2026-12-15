module

public import P.OneLtExponent_M88222
import P.TendstoCallDifferenceTailMeasure_M05623

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ContinuousMeasure_7
open galois_weight_type
private theorem aeval_mem_adjoin_of_coeff_mem {q : ℝ} {m : Measure ℝ} (h : m (Ico 1 q)ᶜ = 0) : ∀ᵐ a ∂m, a ∈ Ico 1 q :=
  ae_iff.2 h
private theorem integrable_of_continuous_on_support_interval {q : ℝ} {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 q)ᶜ = 0)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 1 q)) : Integrable f m := by
  rw [← Measure.restrict_eq_self_of_ae_mem ((aeval_mem_adjoin_of_coeff_mem h).mono fun _ ha => Ico_subset_Icc_self ha)]
  exact hf.integrableOn_compact isCompact_Icc
private theorem continuous_on_inv_one_to {q : ℝ} : ContinuousOn (fun a : ℝ => a⁻¹) (Icc 1 q) :=
  continuousOn_inv₀.mono fun _ hx => (zero_lt_one.trans_le hx.1).ne'

section local_chart_bound
variable {q : ℝ} {ν ν' : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
theorem tail_difference_of_quadratic_integral (hν : Integrable (fun a => a) ν) (hν' : Integrable (fun a => a) ν') {α β γ : ℝ}
    (e : ∀ l ∈ Icc 1 q, ∫ a, max (a - l) 0 ∂ν - ∫ a, max (a - l) 0 ∂ν' = α * l ^ 2 + β * l + γ)
    {b : ℝ} (hb : b ∈ Ioc 1 q) : ν.real (Ici b) - ν'.real (Ici b) = -(2 * α * b + β) := by
  have h1 := (ContinuousAverages.tendsto_call_difference_tail_measure hν b).sub (ContinuousAverages.tendsto_call_difference_tail_measure hν' b)
  have h2 : Tendsto (fun ξ : ℝ => α * (ξ⁻¹ - 2 * b) - β) atTop (𝓝 (α * (0 - 2 * b) - β)) :=
    ((tendsto_inv_atTop_zero.sub_const _).const_mul α).sub_const β
  have hb1 : 0 < b - 1 := by linarith [hb.1]
  rw [tendsto_nhds_unique (h1.congr' ?_) h2]; ring
  filter_upwards [eventually_gt_atTop (b - 1)⁻¹] with ξ hξ
  have h_ne_zero_246 : 0 < ξ := (inv_pos.2 hb1).trans hξ
  have hinv : ξ⁻¹ < b - 1 := (inv_lt_comm₀ h_ne_zero_246 hb1).2 hξ
  have e1 := e (b - ξ⁻¹) ⟨by linarith, by linarith [hb.2, inv_pos.2 h_ne_zero_246]⟩
  rw [← mul_sub, sub_sub_sub_comm, e1, e b ⟨hb.1.le, hb.2⟩]
  field_simp; ring
omit [IsFiniteMeasure ν] in
theorem measure_ici_eq_univ (h : ν (Ico 1 q)ᶜ = 0) {b : ℝ} (hb : b ≤ 1) : ν.real (Ici b) = ν.real univ :=
  measureReal_congr (ae_eq_univ.2
    (measure_mono_null (compl_subset_compl.2 fun _ hx => hb.trans hx.1) h))
omit [IsFiniteMeasure ν] in
theorem measure_upper_ray_eq_zero (h : ν (Ico 1 q)ᶜ = 0) {b : ℝ} (hb : q ≤ b) : ν.real (Ici b) = 0 := by
  rw [measureReal_def, measure_mono_null (fun x (hx : x ∈ Ici b) (h2 : x ∈ Ico 1 q) =>
    not_le.2 (h2.2.trans_le hb) hx) h, ENNReal.toReal_zero]
theorem measure_eq_add_volume_of_tail_eq (hq : 1 ≤ q) (h : ν (Ico 1 q)ᶜ = 0) (h' : ν' (Ico 1 q)ᶜ = 0) (c : ℝ≥0)
    (e : ∀ b ∈ Icc 1 q, ν.real (Ici b) = ν'.real (Ici b) + c * (q - b)) :
    ν = ν' + c • volume.restrict (Ico 1 q) := by
  refine Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 ?_
  rw [measureReal_add_apply, measureReal_nnreal_smul_apply,
    measureReal_restrict_apply₀ measurableSet_Ici.nullMeasurableSet]
  rcases le_total a 1 with ha | ha
  · rw [measure_ici_eq_univ h ha, measure_ici_eq_univ h' ha, ← measure_ici_eq_univ h le_rfl,
      ← measure_ici_eq_univ h' le_rfl, e 1 ⟨le_rfl, hq⟩,
      inter_eq_right.2 (show Ico 1 q ⊆ Ici a from fun _ hx => ha.trans hx.1),
      Real.volume_real_Ico, max_eq_left (sub_nonneg.2 hq)]
  have hs : Ici a ∩ Ico 1 q = Ico a q := by
    show Ici a ∩ (Ici 1 ∩ Iio q) = _
    rw [← inter_assoc, inter_eq_left.2 (Ici_subset_Ici.2 ha)]; rfl
  rw [hs, Real.volume_real_Ico]
  rcases le_total a q with ha' | ha'
  · rw [e a ⟨ha, ha'⟩, max_eq_left (sub_nonneg.2 ha')]
  · rw [measure_upper_ray_eq_zero h ha', measure_upper_ray_eq_zero h' ha', max_eq_right (sub_nonpos.2 ha')]; simp

end local_chart_bound

def wt (m : Measure ℝ) : Measure ℝ := m.withDensity fun a => ENNReal.ofReal a
variable {p : ℕ} {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
  (h : m (Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Ico 1 (p : ℝ))ᶜ = 0)
include h
omit [IsFiniteMeasure m] in
theorem weight_complement_eq_zero : wt m (Ico 1 (p : ℝ))ᶜ = 0 := withDensity_absolutelyContinuous m _ h
theorem integrable_id_1 : Integrable (fun a => a) m := integrable_of_continuous_on_support_interval h continuousOn_id
theorem finite_weight_measure : IsFiniteMeasure (wt m) := isFiniteMeasure_withDensity_ofReal (integrable_id_1 h).2
omit [IsFiniteMeasure m] in
theorem integral_weighted_measure (f : ℝ → ℝ) : ∫ a, f a ∂wt m = ∫ a, a * f a ∂m := by
  rw [wt, integral_withDensity_eq_integral_toReal_smul ENNReal.measurable_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((aeval_mem_adjoin_of_coeff_mem h).mono fun a ha => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (zero_le_one.trans ha.1)]
omit [IsFiniteMeasure m] in
theorem integral_inv_weighted : ∫ a, a⁻¹ ∂wt m = m.real univ := by
  rw [integral_weighted_measure h, integral_congr_ae ((aeval_mem_adjoin_of_coeff_mem h).mono fun a ha =>
    mul_inv_cancel₀ (zero_lt_one.trans_le ha.1).ne')]
  simp
omit [IsFiniteMeasure m] in
theorem weighted_density_inv : (wt m).withDensity (fun a => (ENNReal.ofReal a)⁻¹) = m :=
  withDensity_inv_same₀ ENNReal.measurable_ofReal.aemeasurable
    ((aeval_mem_adjoin_of_coeff_mem h).mono fun _ ha => (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le ha.1)).ne')
    (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
theorem integrable_inverse : Integrable (fun a => a⁻¹) m := integrable_of_continuous_on_support_interval h continuous_on_inv_one_to
variable [Fact p.Prime]
omit h in
theorem weighted_order_square_formula {l μ : ℝ} (hl : l ∈ Icc (1 : ℝ) p) (hμ : μ ∈ Ico (1 : ℝ) p) :
    weighted_order_difference p l μ ^ 2 = ((p + 1) * l / 2 - p * μ) ^ 2 - (p + 1) * (p - 1) * (μ * max (μ - l) 0) := by
  have hp : (1 : ℝ) < p := one_lt_exponent_1
  have hlo_200 : 0 < l := zero_lt_one.trans_le hl.1
  rw [weighted_order_difference_sq]
  rcases le_or_gt l μ with h_loc_14564 | h_loc_14564
  · rw [integral_kernel_eq_self hlo_200 h_loc_14564 (hμ.2.trans_le (le_mul_of_one_le_right (by linarith) hl.1)),
      max_eq_left (sub_nonneg.2 h_loc_14564)]; ring
  · rw [integral_kernel_eq_power (n := 1) hlo_200 (zero_lt_one.trans_le hμ.1)
      (by rw [zpow_one]; nlinarith [hl.2, hμ.1])
      (by rw [zpow_one, mul_comm]; exact mul_lt_mul_of_pos_left h_loc_14564 (by linarith)), zpow_one,
      max_eq_right (by linarith)]; ring
theorem constant_scale_interval {l : ℝ≥0} (hl : (l : ℝ) ∈ Icc (1 : ℝ) p) : (const (p := p) l).galois_weight_expression m =
    (p + 1) ^ 2 / 2 * m.real univ * l ^ 2 - 2 * (p + 1) * p * (wt m).real univ * l +
      2 * p ^ 2 * ∫ a, a ∂wt m - 2 * (p + 1) * (p - 1) * ∫ a, max (a - l) 0 ∂wt m := by
  have key : ∫ μ, 2 * weighted_order_difference p ((const (p := p) l).1 μ) μ ^ 2 ∂m =
      ∫ μ, ((p + 1) ^ 2 / 2 * (l : ℝ) ^ 2 - 2 * (p + 1) * p * l * μ + 2 * p ^ 2 * (μ * μ)
        - 2 * (p + 1) * (p - 1) * (μ * max (μ - l) 0)) ∂m := by
    refine integral_congr_ae ((aeval_mem_adjoin_of_coeff_mem h).mono fun μ hμ => ?_)
    change 2 * weighted_order_difference p (l : ℝ) μ ^ 2 = _
    rw [weighted_order_square_formula hl hμ]; ring
  have ite_102 : (wt m).real univ = ∫ a, a ∂m := by simpa using integral_weighted_measure h fun _ => (1 : ℝ)
  rw [galois_weight_estimate, key, integral_weighted_measure h, integral_weighted_measure h, ite_102, integral_sub, integral_add, integral_sub,
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul]
  · simp only [smul_eq_mul]; ring
  all_goals exact integrable_of_continuous_on_support_interval h (Continuous.continuousOn (by fun_prop))
include h'
variable (e : ∀ l : ℝ≥0, 0 < l → (const (p := p) l).galois_weight_expression m = (const (p := p) l).galois_weight_expression m')
include e
theorem tail_mass_difference_formula {b : ℝ} (hb : b ∈ Icc (1 : ℝ) p) : (wt m).real (Ici b) =
    (wt m').real (Ici b) + (p + 1) * (m.real univ - m'.real univ) / (2 * (p - 1)) * (p - b) := by
  have hp : (1 : ℝ) < p := one_lt_exponent_1
  have h1 : (p : ℝ) - 1 ≠ 0 := (sub_pos.2 hp).ne'
  have h2 : (p : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (p : ℝ) ≠ 0 := by positivity
  have := finite_weight_measure h; have := finite_weight_measure h'
  have d : ∀ l ∈ Icc 1 (p : ℝ), ∫ a, max (a - l) 0 ∂wt m - ∫ a, max (a - l) 0 ∂wt m' =
      (p + 1) * (m.real univ - m'.real univ) / (4 * (p - 1)) * l ^ 2 +
      -(p * ((wt m).real univ - (wt m').real univ) / (p - 1)) * l +
      p ^ 2 * (∫ a, a ∂wt m - ∫ a, a ∂wt m') / ((p + 1) * (p - 1)) := by
    intro l hl
    have hc := Real.coe_toNNReal l (zero_le_one.trans hl.1)
    have E := e l.toNNReal (Real.toNNReal_pos.2 (by linarith [hl.1]))
    rw [constant_scale_interval h (by rwa [hc]), constant_scale_interval h' (by rwa [hc]), hc] at E
    linear_combination (norm := skip) (-1 / (2 * ((p : ℝ) + 1) * (p - 1))) * E
    field_simp; ring
  have s := fun {b} hb => tail_difference_of_quadratic_integral (integrable_of_continuous_on_support_interval (weight_complement_eq_zero h) continuousOn_id)
    (integrable_of_continuous_on_support_interval (weight_complement_eq_zero h') continuousOn_id) d (b := b) hb
  have hP := s ⟨hp, le_rfl⟩
  rw [measure_upper_ray_eq_zero (weight_complement_eq_zero h) le_rfl, measure_upper_ray_eq_zero (weight_complement_eq_zero h') le_rfl] at hP
  rcases hb.1.eq_or_lt with rfl | hb1
  · rw [measure_ici_eq_univ (weight_complement_eq_zero h) le_rfl, measure_ici_eq_univ (weight_complement_eq_zero h') le_rfl]
    linear_combination (norm := skip) (-((p : ℝ) - 1) / p) * hP
    field_simp; ring
  · linear_combination (norm := skip) s ⟨hb1, hb.2⟩ - hP
    field_simp; ring
theorem measure_eq_of_real_mass_le (hle : m'.real univ ≤ m.real univ) : m = m' := by
  have hp : (1 : ℝ) < p := one_lt_exponent_1
  have h1 : (p : ℝ) - 1 ≠ 0 := (sub_pos.2 hp).ne'
  have := finite_weight_measure h; have := finite_weight_measure h'
  have c0 : 0 ≤ (p + 1) * (m.real univ - m'.real univ) / (2 * (p - 1)) :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hle)) (by linarith)
  have E := measure_eq_add_volume_of_tail_eq (by linarith) (weight_complement_eq_zero h) (weight_complement_eq_zero h') _ fun b hb => by
    rw [Real.coe_toNNReal _ c0]; exact tail_mass_difference_formula h h' e hb
  have M := congrArg (fun κ => ∫ a, a⁻¹ ∂κ) E
  rw [integral_inv_weighted h, integral_add_measure (integrable_of_continuous_on_support_interval (weight_complement_eq_zero h') continuous_on_inv_one_to)
    ((continuous_on_inv_one_to.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self).smul_measure_nnreal,
    integral_inv_weighted h', integral_smul_nnreal_measure, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hp.le, integral_inv_of_pos one_pos (by linarith), div_one,
    NNReal.smul_def, Real.coe_toNNReal _ c0, smul_eq_mul] at M
  have L := Real.lt_log_one_add_of_pos (sub_pos.2 hp)
  rw [add_sub_cancel, div_lt_iff₀ (by linarith)] at L
  have hD : (m.real univ - m'.real univ) * (Real.log p * (p - 1 + 2) - 2 * (p - 1)) = 0 := by
    linear_combination (norm := skip) (-2 * ((p : ℝ) - 1)) * M
    field_simp; ring
  have hD : m.real univ = m'.real univ := by rcases mul_eq_zero.1 hD with h0 | h0 <;> linarith
  rw [hD, sub_self, mul_zero, zero_div, Real.toNNReal_zero, zero_smul, add_zero] at E
  rw [← weighted_density_inv h, E, weighted_density_inv h']
theorem measure_eq_of_scale_tests : m = m' :=
  (le_total _ _).elim (measure_eq_of_real_mass_le h h' e) fun hle =>
    (measure_eq_of_real_mass_le h' h (fun l hl => (e l hl).symm) hle).symm

end Ari_102.PrimeLocalAnalysis.ContinuousMeasure_7
