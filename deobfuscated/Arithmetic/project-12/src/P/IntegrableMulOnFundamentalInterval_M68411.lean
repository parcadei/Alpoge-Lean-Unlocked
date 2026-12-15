module

public import P.FrameDistSqEqIntegral_M53332
public import P.ExistsSeqLiftWithAlgebraicExtension_M03765

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace Mri_100.IntegralBounds_1
variable {L : Type*} [CompleteValuedLattice L]

theorem int_101 (x y : Mri_100 L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (theta_add_two_smul x y) :=
  (fst_mem_lp_two x y).integrable_mul (mem_lp_snd x y)

theorem filtration_pairing_self_1 (x : Mri_100 L) : filtration_pairing x x = ∫ a, a ^ 2 ∂x.exists_computable_theta_level := by
  rw [filtration_pairing, joint_measure_self_eq_diagonal, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem pairing_self_eq_fst_moment (x y : Mri_100 L) : filtration_pairing x x = ∫ p, p.1 ^ 2 ∂theta_add_two_smul x y := by
  rw [filtration_pairing_self_1, ← map_fst_joint_measure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem pairing_self_eq_snd_moment (x y : Mri_100 L) : filtration_pairing y y = ∫ p, p.2 ^ 2 ∂theta_add_two_smul x y := by
  rw [filtration_pairing_self_1, ← coupling_snd_marginal x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem pairing_linear_combination_1 (x y : Mri_100 L) (α β γ : ℝ) :
    ∫ p, (α * p.1 ^ 2 + β * p.2 ^ 2 + γ * (p.1 * p.2)) ∂theta_add_two_smul x y = α * filtration_pairing x x + β * filtration_pairing y y + γ * filtration_pairing x y := by
  have h₁ := (fst_mem_lp_two x y).integrable_sq.const_mul α
  have h₂ := (mem_lp_snd x y).integrable_sq.const_mul β
  have h₃ : Integrable (fun p : ℝ × ℝ => α * p.1 ^ 2 + β * p.2 ^ 2) (theta_add_two_smul x y) := h₁.add h₂
  rw [integral_add h₃ ((int_101 x y).const_mul γ), integral_add h₁ h₂, integral_const_mul,
    integral_const_mul, integral_const_mul, ← pairing_self_eq_fst_moment, ← pairing_self_eq_snd_moment, ← filtration_pairing]

theorem pairing_sub_self (x y : Mri_100 L) : dist x y ^ 2 = filtration_pairing x x + filtration_pairing y y - 2 * filtration_pairing x y := by
  calc dist x y ^ 2 = ∫ p, (1 * p.1 ^ 2 + 1 * p.2 ^ 2 + -2 * (p.1 * p.2)) ∂theta_add_two_smul x y := by
        rw [frame_dist_sq_eq_integral]; congr 1; ext p; ring
    _ = filtration_pairing x x + filtration_pairing y y - 2 * filtration_pairing x y := by rw [pairing_linear_combination_1]; ring

theorem pairing_scale_scale (s t : ℝ≥0) (x y : Mri_100 L) : filtration_pairing (eval_weighted_homogeneous_scale s x) (eval_weighted_homogeneous_scale t y) = s * t * filtration_pairing x y := by
  rw [filtration_pairing, paired_measure_smul, integral_map (by fun_prop) (by fun_prop), filtration_pairing, ← integral_const_mul]
  congr 1; ext p; ring

theorem weighted_scale_one (x : Mri_100 L) : eval_weighted_homogeneous_scale 1 x = x := by ext a; simp [unitriangular_reduction_step]

theorem weighted_scale_zero (x : Mri_100 L) : eval_weighted_homogeneous_scale 0 x = const 0 := by ext a; simp [unitriangular_reduction_step]

theorem filtration_pairing_scale_right (t : ℝ≥0) (x y : Mri_100 L) : filtration_pairing x (eval_weighted_homogeneous_scale t y) = t * filtration_pairing x y := by
  simpa [weighted_scale_one] using pairing_scale_scale 1 t x y

theorem filtration_pairing_zero_right (x : Mri_100 L) : filtration_pairing x (const 0) = 0 := by
  simpa [weighted_scale_zero] using filtration_pairing_scale_right 0 x x

theorem dist_zero_sq_eq_pairing (x : Mri_100 L) : dist x (const 0) ^ 2 = filtration_pairing x x := by
  rw [pairing_sub_self, filtration_pairing_zero_right, filtration_pairing_zero_right]; ring

theorem pairing_add_self_1 (x y : Mri_100 L) : filtration_pairing (pol_100 x y) (pol_100 x y) = filtration_pairing x x + filtration_pairing y y + 2 * filtration_pairing x y := by
  calc filtration_pairing (pol_100 x y) (pol_100 x y) = ∫ p, (1 * p.1 ^ 2 + 1 * p.2 ^ 2 + 2 * (p.1 * p.2)) ∂theta_add_two_smul x y := by
        rw [filtration_pairing_self_1, quadratic_error_bound_3, integral_map (by fun_prop) (by fun_prop)]; congr 1; ext p; ring
    _ = filtration_pairing x x + filtration_pairing y y + 2 * filtration_pairing x y := by rw [pairing_linear_combination_1]; ring

theorem pairing_self_add_1 (x y : Mri_100 L) : filtration_pairing x (pol_100 x y) = filtration_pairing x x + filtration_pairing x y := by
  calc filtration_pairing x (pol_100 x y) = ∫ p, (1 * p.1 ^ 2 + 0 * p.2 ^ 2 + 1 * (p.1 * p.2)) ∂theta_add_two_smul x y := by
        rw [filtration_pairing, filtration_measure_sum, integral_map (by fun_prop) (by fun_prop)]; congr 1; ext p; ring
    _ = filtration_pairing x x + filtration_pairing x y := by rw [pairing_linear_combination_1]; ring

theorem hadamard_space_projective_chain : Had_100 (Mri_100 L) := by
  have := exists_field_model_of_saturation (L := L)
  refine Had_100.hadamard_of_midpoint_inequality dense_finite_range_filtrations fun x hx y hy => ⟨eval_weighted_homogeneous_scale (1 / 2) (pol_100 x y), fun z _ => ?_⟩
  have h_loc_20559 := pairing_superadditive z hx hy
  rw [pairing_sub_self, pairing_sub_self, pairing_sub_self, pairing_sub_self, pairing_scale_scale, filtration_pairing_scale_right, pairing_add_self_1]
  push_cast
  linarith

theorem weighted_scale_mul (s t : ℝ≥0) (x : Mri_100 L) : eval_weighted_homogeneous_scale (s * t) x = eval_weighted_homogeneous_scale s (eval_weighted_homogeneous_scale t x) := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [zero_mul, weighted_scale_zero, weighted_scale_zero]
  ext a
  rcases eq_or_ne t 0 with rfl | ht
  · have pos : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
    rw [mul_zero, weighted_scale_zero, scaled_filtration_step_1 hs, const_step, const_step]
    simp only [div_le_iff₀ pos, zero_mul]
  · rw [scaled_filtration_step_1 (mul_ne_zero hs ht), scaled_filtration_step_1 hs, scaled_filtration_step_1 ht, NNReal.coe_mul, div_div]

theorem dist_scale (t : ℝ≥0) (x y : Mri_100 L) : dist (eval_weighted_homogeneous_scale t x) (eval_weighted_homogeneous_scale t y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, pairing_sub_self, pairing_sub_self, pairing_scale_scale, pairing_scale_scale, pairing_scale_scale]
  ring

theorem dist_scale_same (s t : ℝ≥0) (x : Mri_100 L) :
    dist (eval_weighted_homogeneous_scale s x) (eval_weighted_homogeneous_scale t x) = |(s:ℝ) - t| * dist x (const 0) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs, dist_zero_sq_eq_pairing, pairing_sub_self, pairing_scale_scale,
    pairing_scale_scale, pairing_scale_scale]
  ring

theorem dist_midpoint_left_1 (x y : Mri_100 L) : dist x (eval_weighted_homogeneous_scale (1 / 2) (pol_100 x y)) = 1 / 2 * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, pairing_sub_self, pairing_sub_self, pairing_scale_scale, filtration_pairing_scale_right,
    pairing_add_self_1, pairing_self_add_1]
  push_cast
  ring

end Mri_100.IntegralBounds_1
end Ari_102
