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
  simp [mem_of_recursive_expansion, ENNReal.div_eq_inv_mul, mul_add]

instance (c : ℝ) : IsProbabilityMeasure (mem_of_recursive_expansion c) :=
  ⟨by rw [symmetric_weight_eq_indicator_average, indicator_univ, Pi.one_apply, Pi.one_apply, one_add_one_eq_two,
    ENNReal.div_self (by simp) (by simp)]⟩

theorem symmetric_measure_real_ici (c a : ℝ) :
    (mem_of_recursive_expansion c).real (Ici a) = ((if a ≤ c then 1 else 0) + if a ≤ -c then 1 else 0) / 2 := by
  rw [Measure.real, symmetric_weight_eq_indicator_average]
  by_cases h : a ≤ c <;> by_cases h' : a ≤ -c <;> simp [h, h', one_add_one_eq_two, ENNReal.div_self]

def mat_110 (S : L) : Mri_100 L := (algebraic_independent_of_adjoin_eq_top S).represents_ultralimit_scalar_action (-(1 / 2))

theorem filtration_step_eq_piecewise (S : L) (a : ℝ) : (mat_110 S).step a = if a ≤ -(1 / 2) then ⊤ else if a ≤ 1 / 2 then S else ⊥ := by
  rw [mat_110, shift_step, single_step_apply]
  congr 1
  · exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  · congr 1
    exact propext ⟨fun h => by linarith, fun h => by linarith⟩

theorem absolute_value_filtration_bounded (S : L) : BoundedFiltration (mat_110 S) (1 / 2) where
  low a ha := by rw [filtration_step_eq_piecewise, ite_eq_left ha]
  high a ha := by rw [filtration_step_eq_piecewise, ite_eq_right (by linarith), ite_eq_right ha.not_ge]

theorem bilinear_form_half_gap (z : Mri_100 L) (S : L) : matrix_family_bilinear_form z (mat_110 S) = matrix_family_bilinear_form z (algebraic_independent_of_adjoin_eq_top S) - z.mul_volume_ball_le_lintegral_of_circle_average / 2 := by
  rw [mat_110, pairing_translate_right]; ring

theorem matrix_estimates_compatible {S T U : L} (hS : val (U ⊓ S) = val U / 2) (hT : val (U ⊓ T) = val U / 2) :
    filtration_pair_compatible_1 (mat_110 S) (mat_110 T) U := by
  rw [filtration_pair_compatible_1, bilinear_form_half_gap, bilinear_form_half_gap, bilinear_residual_eq_val_inf, bilinear_residual_eq_val_inf, residual_total_eq_val, hS, hT]; ring

variable (hm : paired_integrals_eq_diagonal L = 1) {S T : L} (hS : val S = 1 / 2)
include hm hS

theorem absolute_value_matrix_degree_zero : (mat_110 S).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [mat_110, first_moment_translate, residual_total_eq_val, hm, hS]; ring

theorem centered_pairing_eq_inf_sub_quarter (hT : val T = 1 / 2) : matrix_family_bilinear_form (mat_110 S) (mat_110 T) = val (S ⊓ T) - 1 / 4 := by
  rw [bilinear_form_half_gap, absolute_value_matrix_degree_zero hm hS, matrix_family_pairing_comm, bilinear_form_half_gap, bilinear_residual_eq_val_inf, residual_total_eq_val, hT, inf_comm]; ring

theorem matrix_estimate_radius_eq_half : isi_100 (mat_110 S) = 1 / 2 := by
  refine (sq_eq_sq₀ (matrix_norm_nonneg _) (by norm_num)).1 ?_
  rw [← pairing_self_eq_norm_sq, centered_pairing_eq_inf_sub_quarter hm hS hS, inf_idem, hS]; norm_num

theorem matrix_estimates_form_compatible_pair (hT : val T = 1 / 2) (h : S ⊓ T = ⊥) : compatible_ring_filtrations (mat_110 S) (mat_110 T) :=
  sum_eq_zero_of_pairing_le_neg_sq (by rw [matrix_estimate_radius_eq_half hm hS, matrix_estimate_radius_eq_half hm hT])
    (by rw [centered_pairing_eq_inf_sub_quarter hm hS hT, h, CompleteValuedLattice.val_bot, matrix_estimate_radius_eq_half hm hS]; norm_num)

theorem step_sub_half_eq_of_integral : (mat_110 S).exists_computable_theta_level = mem_of_recursive_expansion (1 / 2) :=
  mee_100 _ fun a => by
    rw [symmetric_measure_real_ici, filtration_step_eq_piecewise]
    by_cases h : a ≤ -(1 / 2)
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by linarith), ← paired_integrals_eq_diagonal, hm]; norm_num
    · by_cases h' : a ≤ 1 / 2 <;> simp only [h, h', ite_true, ite_false, hS, CompleteValuedLattice.val_bot] <;> norm_num

omit hm hS

theorem scaled_measure_parameter {x : Mri_100 L} {r : ℝ} (hx : x.exists_computable_theta_level = mem_of_recursive_expansion r) {c : ℝ≥0} (hc : c ≠ 0) :
    (c • x).exists_computable_theta_level = mem_of_recursive_expansion (c * r) :=
  mee_100 _ fun a => by
    have pos : (0 : ℝ) < c := by positivity
    simp only [smul_step_bounds hc, ← measure_ici_eq_step, hx, symmetric_measure_real_ici, div_le_iff₀' pos, mul_neg]

theorem BoundedFiltration.box {x y : Mri_100 L} {R R' : ℝ} (hx : BoundedFiltration x R) (hy : BoundedFiltration y R') : BoundedFiltration (x ⊞₂ y) (R + R') where
  low a ha := top_unique <| by
    refine le_trans ?_ ((x ⊞₂ y).anti (ha.trans_eq (neg_add R R')))
    simpa [hx.low _ le_rfl, hy.low _ le_rfl] using inf_step_le_sum_step_1 x y (-R) (-R')
  high a ha := bot_unique <| by
    refine (convolution_step_le (z := const (R + R')) (fun b c => ?_) a).trans (const_step_eq_bot_of_lt ha).le
    by_cases hb : R < b
    · simp [hx.high b hb]
    by_cases hc : R' < c
    · simp [hy.high c hc]
    rw [const_step_eq_top (by linarith)]
    exact le_top

theorem BoundedFiltration.ultraproduct_order_hom_transfer {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (wed_100) (ht) {x : Mri_100 L} {R : ℝ} (hx : BoundedFiltration x R) :
    BoundedFiltration (ultraproduct_order_hom_transfer f wed_100 ht x) R where
  low a ha := by rw [map_filtration_step, hx.low a ha, ht]
  high a ha := by rw [map_filtration_step, hx.high a ha, map_bot_eq_bot f wed_100]

theorem measure_ico_eq_sub (x : Mri_100 L) {a b : ℝ} (h : a ≤ b) : x.exists_computable_theta_level.real (Ico a b) = val (x.step a) - val (x.step b) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 h) measurableSet_Ici, measure_ici_eq_step, measure_ici_eq_step]
end Ari_102.PrimeLocalAnalysis.ModularMatrixActions
