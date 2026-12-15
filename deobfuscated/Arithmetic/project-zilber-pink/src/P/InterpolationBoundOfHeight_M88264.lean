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
  have h0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn
  have h1 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  ext b
  rw [Mri_100.smul_step_bounds h0, Mri_100.shift_step, Mri_100.shift_step, Mri_100.smul_step_bounds h0]
  push_cast
  field_simp

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedSiegelFamilyData M) {c c' : CoreHypotheses M}
include hg

theorem matrix_action_congr_coordinates (hz : c'.z = c.z) (hz' : c'.z' = c.z') : 𝔟.matrix_action_value g c' = 𝔟.matrix_action_value g c :=
  SaturatedSiegelFamilyData.matrix_action_shift_invariant hg 𝔟 c hg (a := 1) (one_smul _ _).symm c' 0 (by simp [hz]) (by simp [hz'])

omit hg in
theorem matrix_action_equivariant [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) (c : CoreHypotheses M) :
    (𝔟.exists_polynomial_mobius_transform γ).matrix_action_value (projective_point_matrix s) c = 𝔟.matrix_action_value (projective_point_matrix (γ • s)) c := by
  have h_ne_zero_669 := (γ.isUnit.map Matrix.detMonoidHom).ne_zero
  have hγ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by rwa [← Matrix.det_fin_two]
  have h1 : -(γ 1 0 * γ 0 1) + γ 0 0 * γ 1 1 ≠ 0 := by rwa [neg_add_eq_sub, mul_comm (γ 1 0)]
  have h2 : -(γ 1 0 * γ 0 1) + γ 1 1 * γ 0 0 ≠ 0 := by
    rwa [neg_add_eq_sub, mul_comm (γ 1 0), mul_comm (γ 1 1)]
  obtain ⟨a, ha⟩ : ∃ a : K,
      projective_point_matrix s 0 = a • (projective_point_matrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 := by
    cases s with
    | infty =>
      rw [OnePoint.smul_infty_eq_ite]
      by_cases h : γ 1 0 = 0
      · have : γ 1 1 ≠ 0 := fun h' => hγ (by simp [h, h'])
        refine ⟨(γ 1 1)⁻¹, ?_⟩
        ext j
        fin_cases j <;> simp [projective_point_matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h, this]
      · refine ⟨-γ 1 0 / (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0), ?_⟩
        ext j
        fin_cases j <;> simp [projective_point_matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h] <;>
          field_simp
        linear_combination -(mul_inv_cancel₀ h1)
    | coe k =>
      rw [OnePoint.smul_some_eq_ite]
      by_cases h : γ 1 0 * k + γ 1 1 = 0
      · have ht : γ 1 1 = -(γ 1 0 * k) := by linear_combination h
        have : γ 1 0 ≠ 0 := fun h' => hγ (by simp [ht, h'])
        refine ⟨(γ 1 0)⁻¹, ?_⟩
        ext j
        fin_cases j <;> simp [projective_point_matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two, ht, this]
      · have hk : k * γ 1 0 + γ 1 1 ≠ 0 := by rwa [mul_comm]
        refine ⟨(γ 1 0 * k + γ 1 1) / (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0), ?_⟩
        ext j
        fin_cases j <;> simp [projective_point_matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h] <;>
          field_simp
        exacts [by linear_combination -(mul_inv_cancel₀ h2), by linear_combination k * mul_inv_cancel₀ h2]
  rw [← SaturatedSiegelFamilyData.matrix_action_equivariant (interpolation_bound_of_height (γ • s)) 𝔟 c γ]
  exact SaturatedSiegelFamilyData.matrix_action_shift_invariant (by rw [Matrix.det_mul]; exact mul_ne_zero (interpolation_bound_of_height _) h_ne_zero_669) _ c (interpolation_bound_of_height s) ha c 0
    (by simp) (by simp)

end weighted_atlas_transform.PolynomialDistribution_1
end Ari_102
