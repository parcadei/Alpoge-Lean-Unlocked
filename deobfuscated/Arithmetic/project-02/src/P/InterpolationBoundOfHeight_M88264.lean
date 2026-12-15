module

public import P.MultiplierEqMinorCriterion_M90576
public import P.BoundedAevalOfCommonDenominator_M52795

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 int_102 int_102.Sub
namespace weighted_atlas_transform.PolynomialDistribution_1
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem interpolation_bound_of_height (s : OnePoint K) : (projective_point_matrix s).det ≠ 0 := by rw [det_projective_point_matrix]; exact one_ne_zero

theorem smul_z (c : CoreHypotheses M) (n : ℕ) : (c.smul n).z = (n : ℝ≥0) • c.z := rfl
theorem scaled_core_coordinate (c : CoreHypotheses M) (n : ℕ) : (c.smul n).z' = (n : ℝ≥0) • c.z' := rfl

theorem scalar_action_rescale {n : ℕ} (hn : n ≠ 0) (x : M.F) (a : ℝ) :
    (n : ℝ≥0) • x.represents_ultralimit_scalar_action a = ((n : ℝ≥0) • x).represents_ultralimit_scalar_action (n * a) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hn'' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  ext b
  rw [Mri_100.smul_step_bounds hn', Mri_100.shift_step, Mri_100.shift_step, Mri_100.smul_step_bounds hn', NNReal.coe_natCast, sub_div,
    mul_div_cancel_left₀ a hn'']

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedSiegelFamilyData M) {c c' : CoreHypotheses M}
include hg

theorem matrix_action_congr_coordinates (hz : c'.z = c.z) (hz' : c'.z' = c.z') : 𝔟.matrix_action_value g c' = 𝔟.matrix_action_value g c :=
  𝔟.matrix_action_shift_invariant hg c hg (one_smul K _).symm c' 0 (by simpa using hz) (by simpa using hz')

omit hg in
theorem matrix_action_equivariant [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) (c : CoreHypotheses M) :
    (𝔟.exists_polynomial_mobius_transform γ).matrix_action_value (projective_point_matrix s) c = 𝔟.matrix_action_value (projective_point_matrix (γ • s)) c := by
  have det : (projective_point_matrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (interpolation_bound_of_height _) γ.det_ne_zero
  obtain ⟨u, -, hu⟩ := exists_smul_projective_repr γ s
  have zero := (projective_row_vanishes_iff (γ • s) (γ • s)).2 rfl
  have exists_computable_phase_bound : (projective_point_matrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 0 * (field_range_le_of_ratios_generate s).1 +
      (projective_point_matrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 1 * (field_range_le_of_ratios_generate s).2 = 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have h₁ := congrArg Prod.fst hu
    have h₂ := congrArg Prod.snd hu
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
    linear_combination projective_point_matrix (γ • s) 0 0 * h₁ + projective_point_matrix (γ • s) 0 1 * h₂ + u * zero
  obtain ⟨a, ha⟩ : ∃ a : K, (projective_point_matrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 = a • projective_point_matrix s 0 := by
    generalize projective_point_matrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K) = t at exists_computable_phase_bound
    cases s with
    | infty => exact ⟨t 0 1, funext (Fin.forall_fin_two.2 ⟨by simpa [field_range_le_of_ratios_generate, projective_point_matrix] using exists_computable_phase_bound, by simp [projective_point_matrix]⟩)⟩
    | coe b =>
      refine ⟨t 0 0, funext (Fin.forall_fin_two.2 ⟨by simp [projective_point_matrix], ?_⟩)⟩
      simpa [field_range_le_of_ratios_generate, projective_point_matrix] using eq_neg_of_add_eq_zero_right exists_computable_phase_bound
  rw [← 𝔟.matrix_action_equivariant (interpolation_bound_of_height _) c γ]
  exact ((𝔟.exists_polynomial_mobius_transform γ).matrix_action_shift_invariant (interpolation_bound_of_height s) c det ha c 0 (by simp) (by simp)).symm

end weighted_atlas_transform.PolynomialDistribution_1
end Ari_102
