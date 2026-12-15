module

public import P.BlockInclusionsTransposeRecover_M76324

@[expose] public section

open Finset Real
noncomputable section
namespace Ari_102.transcendental_curve_parameter_spec.finite_norm_estimate
open FiniteConfigurations FiniteConfigurations.FiniteIntegration_1

private theorem linear_functional_polar_form (f : double_block_equiv →L[ℝ] ℝ) : ∃ r θ : ℝ, 0 ≤ r ∧ ∀ p, f p = r * block_angle_weight θ p := by
  set z : ℂ := ⟨f (EuclideanSpace.single 0 1), f (EuclideanSpace.single 1 1)⟩
  refine ⟨‖z‖, z.arg, norm_nonneg _, fun p => ?_⟩
  have hp : p = p 0 • EuclideanSpace.single 0 1 + p 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  have h0 : ‖z‖ * cos z.arg = f (EuclideanSpace.single 0 1) := Complex.norm_mul_cos_arg z
  have h1 : ‖z‖ * sin z.arg = f (EuclideanSpace.single 1 1) := Complex.norm_mul_sin_arg z
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, block_angle_weight, ← h0, ← h1]
  ring

theorem mem_convex_hull_of_angle_domination {K : Set double_block_equiv} (hK : K.Finite) {p : double_block_equiv}
    (h : ∀ θ, ∃ q ∈ K, block_angle_weight θ p ≤ block_angle_weight θ q) : p ∈ convexHull ℝ K := by
  by_contra hp
  obtain ⟨f, u, hfu, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ K)
    (hK.isCompact_convexHull ℝ).isClosed hp
  obtain ⟨r, θ, hr, hf⟩ := linear_functional_polar_form f
  obtain ⟨q, hq, hpq⟩ := h θ
  have hq' := hfu q (subset_convexHull ℝ K hq)
  rw [hf] at hq' hu
  nlinarith [mul_le_mul_of_nonneg_left hpq hr]

theorem continuous_sum_abs_block_angle (n : ℕ) (e : ℕ → double_block_equiv) :
    Continuous fun θ => ∑ i ∈ range n, |block_angle_weight θ (e i)| :=
  continuous_finsetSum _ fun i _ => (continuous_block_parameter (e i)).abs

theorem integral_sum_abs_projection (n : ℕ) (e : ℕ → double_block_equiv) :
    ∫ θ in (0 : ℝ)..0 + π, ∑ i ∈ range n, |block_angle_weight θ (e i)| = 2 * ∑ i ∈ range n, ‖e i‖ := by
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (continuous_block_parameter (e i)).abs.intervalIntegrable _ _, mul_sum]
  exact sum_congr rfl fun i _ => integral_abs_block_angle (e i) 0

theorem continuous_width {K : Set double_block_equiv} (hK : Bornology.IsBounded K) :
    Continuous fun θ => ultrametric_theta_torsion_criterion K θ + ultrametric_theta_torsion_criterion K (θ + π) :=
  (continuous_of_bounded_set hK).add ((continuous_of_bounded_set hK).comp (continuous_id.add continuous_const))

theorem edge_norm_sum_le_twice_width {K : Set double_block_equiv} (hK : Bornology.IsBounded K) {n : ℕ}
    {e : ℕ → double_block_equiv} (h : ∀ φ, ∑ i ∈ range n, |block_angle_weight φ (e i)| ≤ 2 * (ultrametric_theta_torsion_criterion K φ + ultrametric_theta_torsion_criterion K (φ + π))) :
    ∑ i ∈ range n, ‖e i‖ ≤ 2 * witt_lift_binary_variable_weight K := by
  have hi := interval_integral_mono_on (by positivity : (0 : ℝ) ≤ 0 + π) (continuous_sum_abs_block_angle n e)
    (continuous_const.mul (continuous_width hK)) fun φ _ => h φ
  simp only [Pi.mul_apply] at hi
  rw [integral_sum_abs_projection, intervalIntegral.integral_const_mul, ← theta_weight_antipodal_bound hK] at hi
  linarith

theorem twice_width_le_edge_sum_add_error {K : Set double_block_equiv} (hK : Bornology.IsBounded K) {n : ℕ}
    {e : ℕ → double_block_equiv} {δ : ℝ}
    (h : ∀ φ, 2 * (ultrametric_theta_torsion_criterion K φ + ultrametric_theta_torsion_criterion K (φ + π)) ≤ ∑ i ∈ range n, |block_angle_weight φ (e i)| + δ) :
    2 * witt_lift_binary_variable_weight K ≤ ∑ i ∈ range n, ‖e i‖ + π * δ / 2 := by
  have hi := interval_integral_mono_on (by positivity : (0 : ℝ) ≤ 0 + π)
    (continuous_const.mul (continuous_width hK))
    ((continuous_sum_abs_block_angle n e).add continuous_const) fun φ _ => h φ
  simp only [Pi.mul_apply, Pi.add_apply] at hi
  rw [intervalIntegral.integral_const_mul, ← theta_weight_antipodal_bound hK, intervalIntegral.integral_add
    ((continuous_sum_abs_block_angle n e).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_sum_abs_projection, intervalIntegral.integral_const, smul_eq_mul] at hi
  linarith

end Ari_102.transcendental_curve_parameter_spec.finite_norm_estimate
