module
public import P.InfStepLeSumStep_M77897
public import P.ExistsFiniteMeasureRepresentation_M48627
public import P.ExistsConstantStepBounds_M81629

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMatrixActions
open MetricCone Mri_100
variable {L : Type*} [CompleteValuedLattice L]

def mem_of_recursive_expansion (c : ℝ) : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac c + Measure.dirac (-c))

theorem symmetric_weight_eq_indicator_average (c : ℝ) (s : Set ℝ) : mem_of_recursive_expansion c s = (s.indicator 1 c + s.indicator 1 (-c)) / 2 := by
  rw [mem_of_recursive_expansion, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply, Measure.dirac_apply, smul_eq_mul,
    one_div, ENNReal.div_eq_inv_mul]

instance (c : ℝ) : IsProbabilityMeasure (mem_of_recursive_expansion c) :=
  ⟨by simp only [symmetric_weight_eq_indicator_average, indicator_univ, Pi.one_apply]
      rw [one_add_one_eq_two, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]⟩

theorem symmetric_measure_real_ici (c a : ℝ) :
    (mem_of_recursive_expansion c).real (Ici a) = ((if a ≤ c then 1 else 0) + if a ≤ -c then 1 else 0) / 2 := by
  simp only [measureReal_def, symmetric_weight_eq_indicator_average, indicator_apply, mem_Ici, Pi.one_apply]
  split_ifs <;> norm_num [ENNReal.toReal_div]

def mat_110 (S : L) : Mri_100 L := (algebraic_independent_of_adjoin_eq_top S).represents_ultralimit_scalar_action (-(1 / 2))

theorem filtration_step_eq_piecewise (S : L) (a : ℝ) : (mat_110 S).step a = if a ≤ -(1 / 2) then ⊤ else if a ≤ 1 / 2 then S else ⊥ := by
  rw [mat_110, shift_step, single_step_apply]
  split_ifs <;> first | rfl | (exfalso; linarith)

theorem absolute_value_filtration_bounded (S : L) : BoundedFiltration (mat_110 S) (1 / 2) :=
  ⟨fun a ha => by rw [filtration_step_eq_piecewise, ite_eq_left ha],
    fun a ha => by rw [filtration_step_eq_piecewise, ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 ha)]⟩

theorem bilinear_form_half_gap (z : Mri_100 L) (S : L) : matrix_family_bilinear_form z (mat_110 S) = matrix_family_bilinear_form z (algebraic_independent_of_adjoin_eq_top S) - z.mul_volume_ball_le_lintegral_of_circle_average / 2 := by
  rw [mat_110, pairing_translate_right]; ring

theorem matrix_estimates_compatible {S T U : L} (hS : val (U ⊓ S) = val U / 2) (hT : val (U ⊓ T) = val U / 2) :
    filtration_pair_compatible_1 (mat_110 S) (mat_110 T) U := by
  show matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top U) (mat_110 S) + matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top U) (mat_110 T) = 0
  rw [bilinear_form_half_gap, bilinear_form_half_gap, bilinear_residual_eq_val_inf, bilinear_residual_eq_val_inf, residual_total_eq_val, hS, hT]; ring

variable (hm : paired_integrals_eq_diagonal L = 1) {S T : L} (hS : val S = 1 / 2)
include hm hS

theorem absolute_value_matrix_degree_zero : (mat_110 S).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  rw [mat_110, first_moment_translate, residual_total_eq_val, hS, hm]; norm_num

theorem centered_pairing_eq_inf_sub_quarter (hT : val T = 1 / 2) : matrix_family_bilinear_form (mat_110 S) (mat_110 T) = val (S ⊓ T) - 1 / 4 := by
  rw [bilinear_form_half_gap, absolute_value_matrix_degree_zero hm hS, mat_110, pairing_translate_left, bilinear_residual_eq_val_inf, residual_total_eq_val, hT]; ring

theorem matrix_estimate_radius_eq_half : isi_100 (mat_110 S) = 1 / 2 := by
  have h := centered_pairing_eq_inf_sub_quarter hm hS hS
  have h0 : 0 ≤ isi_100 (mat_110 S) := dist_nonneg
  rw [pairing_self_eq_norm_sq, inf_idem, hS] at h
  rw [← Real.sqrt_sq h0, h,
    show (1 / 2 - 1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem matrix_estimates_form_compatible_pair (hT : val T = 1 / 2) (h : S ⊓ T = ⊥) : compatible_ring_filtrations (mat_110 S) (mat_110 T) := by
  show mat_110 S ⊞₂ mat_110 T = 0
  refine sum_eq_zero_of_pairing_le_neg_sq (by rw [matrix_estimate_radius_eq_half hm hT, matrix_estimate_radius_eq_half hm hS]) ?_
  rw [centered_pairing_eq_inf_sub_quarter hm hS hT, h, CompleteValuedLattice.val_bot, matrix_estimate_radius_eq_half hm hS]; norm_num

theorem step_sub_half_eq_of_integral : (mat_110 S).exists_computable_theta_level = mem_of_recursive_expansion (1 / 2) := by
  refine Measure.ext_of_Ici _ _ fun a => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, measure_ici_eq_step, symmetric_measure_real_ici, filtration_step_eq_piecewise]
  have htop : val (⊤ : L) = 1 := hm
  split_ifs <;> first | (exfalso; linarith) | norm_num [htop, hS, CompleteValuedLattice.val_bot]

omit hm hS

theorem scaled_measure_parameter {x : Mri_100 L} {r : ℝ} (hx : x.exists_computable_theta_level = mem_of_recursive_expansion r) {c : ℝ≥0} (hc : c ≠ 0) :
    (c • x).exists_computable_theta_level = mem_of_recursive_expansion (c * r) := by
  rw [distribution_smul, hx, mem_of_recursive_expansion, mem_of_recursive_expansion, Measure.map_smul, Measure.map_add, Measure.map_dirac, Measure.map_dirac]
  · simp only [mul_neg]
  all_goals fun_prop

theorem BoundedFiltration.box {x y : Mri_100 L} {R R' : ℝ} (hx : BoundedFiltration x R) (hy : BoundedFiltration y R') : BoundedFiltration (x ⊞₂ y) (R + R') := by
  rw [exists_constant_step_bounds] at hx hy ⊢
  have key (s t : ℝ) : (const s : Mri_100 L) ⊞₂ const t = const (s + t) := by
    rw [add_const_eq_scalar_action]; ext a; simp only [shift_step, const_step, sub_le_iff_le_add]
  have lo : const (-R) ⊞₂ const (-R') ≤ x ⊞₂ y := box_mono_2 hx.1 hy.1
  have hi : x ⊞₂ y ≤ const R ⊞₂ const R' := box_mono_2 hx.2 hy.2
  rw [key, ← neg_add] at lo; rw [key] at hi
  exact ⟨lo, hi⟩

theorem BoundedFiltration.ultraproduct_order_hom_transfer {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (wed_100) (ht) {x : Mri_100 L} {R : ℝ} (hx : BoundedFiltration x R) :
    BoundedFiltration (ultraproduct_order_hom_transfer f wed_100 ht x) R :=
  ⟨fun a ha => by rw [map_filtration_step, hx.low a ha, ht],
    fun a ha => by rw [map_filtration_step, hx.high a ha, map_bot_eq_bot f wed_100]⟩

theorem measure_ico_eq_sub (x : Mri_100 L) {a b : ℝ} (h : a ≤ b) : x.exists_computable_theta_level.real (Ico a b) = val (x.step a) - val (x.step b) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 h) measurableSet_Ici, measure_ici_eq_step, measure_ici_eq_step]
end Ari_102.PrimeLocalAnalysis.ModularMatrixActions
