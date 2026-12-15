module
public import P.TwoCubic_M22568

public section

namespace Corollaries_1

open MeasureTheory

private lemma two_cubic_variable_change (W : WeierstrassCurve ℂ)
    (C : WeierstrassCurve.VariableChange ℂ) (x : ℂ) :
    twoCubic_1 (C • W) x = (↑C.u⁻¹ : ℂ) ^ 6 * twoCubic_1 W ((C.u : ℂ) ^ 2 * x + C.r) := by
  have hu : (C.u : ℂ) ≠ 0 := C.u.ne_zero
  simp only [twoCubic_1, WeierstrassCurve.variableChange_b₂, WeierstrassCurve.variableChange_b₄,
    WeierstrassCurve.variableChange_b₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma integral_complex_affine (f : ℂ → ℝ) {c : ℂ} (hc : c ≠ 0) (r : ℂ) :
    ∫ x, f (c * x + r) = (‖c‖ ^ 2)⁻¹ * ∫ y, f y := by
  have dif_105 : LinearMap.det (LinearMap.mulLeft ℝ c : ℂ →ₗ[ℝ] ℂ) = ‖c‖ ^ 2 := by
    rw [show (LinearMap.mulLeft ℝ c : ℂ →ₗ[ℝ] ℂ) = (LinearMap.mulLeft ℂ c).restrictScalars ℝ
      from rfl, LinearMap.det_restrictScalars, LinearMap.det_mulLeft,
      Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  have hpos : 0 < ‖c‖ ^ 2 := by positivity
  have is_unit_of_matrix_base_change : Measure.map (fun x : ℂ => c * x) volume =
      ENNReal.ofReal (‖c‖ ^ 2)⁻¹ • volume := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ)
      (f := LinearMap.mulLeft ℝ c) (by rw [dif_105]; exact hpos.ne')
    rw [dif_105, abs_of_pos (inv_pos.2 hpos)] at h
    exact h
  calc ∫ x, f (c * x + r) = ∫ x, (fun y => f (y + r)) (c * x) := rfl
    _ = ∫ y, f (y + r) ∂(Measure.map (fun x : ℂ => c * x) volume) :=
      (MeasurableEmbedding.integral_map (f := fun x : ℂ => c * x)
        (Homeomorph.mulLeft₀ c hc).measurableEmbedding (fun y => f (y + r))).symm
    _ = (‖c‖ ^ 2)⁻¹ * ∫ y, f y := by
      rw [is_unit_of_matrix_base_change, integral_smul_measure, integral_add_right_eq_self,
        ENNReal.toReal_ofReal (inv_pos.2 hpos).le, smul_eq_mul]

private lemma curve_area_variable_change (W : WeierstrassCurve ℂ)
    (C : WeierstrassCurve.VariableChange ℂ) :
    curveArea_1 (C • W) = ‖(C.u : ℂ)‖ ^ 2 * curveArea_1 W := by
  have hu : (C.u : ℂ) ≠ 0 := C.u.ne_zero
  have h_loc_24996 : (fun x => ‖twoCubic_1 (C • W) x‖⁻¹) =
      fun x => ‖(C.u : ℂ)‖ ^ 6 * (fun y => ‖twoCubic_1 W y‖⁻¹) ((C.u : ℂ) ^ 2 * x + C.r) := by
    funext x
    rw [two_cubic_variable_change, norm_mul, norm_pow, Units.val_inv_eq_inv_val, norm_inv,
      mul_inv, inv_pow, inv_inv]
  unfold curveArea_1
  rw [h_loc_24996, integral_const_mul,
    integral_complex_affine (fun y => ‖twoCubic_1 W y‖⁻¹) (pow_ne_zero 2 hu) C.r,
    norm_pow]
  field_simp

theorem weierstrass_measure_condition : sharp_szpiro_condition_10 := by
  intro W C
  rw [curve_area_variable_change, WeierstrassCurve.variableChange_Δ, norm_mul, norm_pow,
    Units.val_inv_eq_inv_val, norm_inv]
  field_simp

end Corollaries_1
